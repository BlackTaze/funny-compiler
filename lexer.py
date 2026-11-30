from collections import namedtuple

Token = namedtuple("Token", "kind text line col")


class LexError(Exception):
    pass


KEYWORDS = ["function", "returns", "requires", "ensures", "while", "if", "else",
            "assert", "assume", "invariant", "length",
            "int", "bool", "true", "false", "var"]

TOKEN_SPECS = [
    ("WS", r"[ \t\r\n]+", True),
    ("COMMENT", r"//[^\n]*", True),
]

TOKEN_SPECS += [(("TYPE_" if kw in ("int", "bool") else "") + kw.upper(), kw, False)
                for kw in KEYWORDS]

TOKEN_SPECS += [
    ("IDENT", r"[a-zA-Z_][a-zA-Z0-9_]*", False),
    ("INT", r"0|[1-9][0-9]*", False),

    ("LPAREN", r"\(", False),
    ("RPAREN", r"\)", False),
    ("LBRACKET", r"\[", False),
    ("RBRACKET", r"\]", False),
    ("LBRACE", r"\{", False),
    ("RBRACE", r"\}", False),
    ("COMMA", r"\,", False),

    ("EQEQ", r"==", False),
    ("NEQ", r"!=", False),
    ("LE", r"<=", False),
    ("GE", r">=", False),
    ("LT", r"<", False),
    ("GT", r">", False),
    ("ASSIGN", r"=", False),

    ("PLUS", r"\+", False),
    ("MINUS", r"\-", False),
    ("STAR", r"\*", False),
    ("SLASH", r"\/", False),
    ("PERCENT", r"%", False),

    ("AND", r"&&", False),
    ("OR", r"\|\|", False),
    ("NOT", r"!", False),
    ("SEMI", r";", False),
]


ESCAPES = {"n": "\n", "t": "\t", "r": "\r"}


class Node:
    def __init__(self, kind, a=None, b=None, chars=None):
        self.kind = kind
        self.a = a
        self.b = b
        self.chars = chars


class Parser:
    def __init__(self, text):
        self.s = text
        self.i = 0

    def peek(self):
        return self.s[self.i] if self.i < len(self.s) else None

    def advance(self):
        c = self.s[self.i]
        self.i += 1
        return c

    def parse(self):
        return self.parse_alt()

    def parse_alt(self):
        node = self.parse_concat()
        while self.peek() == "|":
            self.advance()
            node = Node("alt", node, self.parse_concat())
        return node

    def parse_concat(self):
        parts = []
        while self.peek() not in (None, "|", ")"):
            parts.append(self.parse_repeat())
        node = parts[0]
        for p in parts[1:]:
            node = Node("concat", node, p)
        return node

    def parse_repeat(self):
        node = self.parse_atom()
        kinds = {"*": "star", "+": "plus", "?": "opt"}
        while self.peek() in kinds:
            node = Node(kinds[self.advance()], node)
        return node

    def parse_atom(self):
        c = self.peek()
        if c == "(":
            self.advance()
            node = self.parse_alt()
            self.advance()  # ')'
            return node
        if c == "[":
            return self.parse_class()
        if c == "\\":
            self.advance()
            nc = self.advance()
            return Node("char", chars={ESCAPES.get(nc, nc)})
        self.advance()
        return Node("char", chars={c})

    def parse_class(self):
        self.advance()  # '['
        negate = self.peek() == "^"
        if negate:
            self.advance()
        chars = set()
        while self.peek() != "]":
            lo = self.class_char()
            if self.peek() == "-" and self.s[self.i + 1] != "]":
                self.advance()
                hi = self.class_char()
                chars |= {chr(cp) for cp in range(ord(lo), ord(hi) + 1)}
            else:
                chars.add(lo)
        self.advance()  # ']'
        if negate:
            chars = {chr(cp) for cp in range(128)} - chars
        return Node("char", chars=chars)

    def class_char(self):
        c = self.advance()
        if c == "\\":
            nc = self.advance()
            return ESCAPES.get(nc, nc)
        return c


def parse(pattern):
    return Parser(pattern).parse()


class NFA:
    def __init__(self):
        self.count = 0
        self.trans = {}

    def new_state(self):
        s = self.count
        self.count += 1
        self.trans[s] = []
        return s

    def add(self, s1, sym, s2):
        self.trans[s1].append((sym, s2))


def build(nfa, node):
    if node.kind == "char":
        s1 = nfa.new_state()
        s2 = nfa.new_state()
        for c in node.chars:
            nfa.add(s1, c, s2)
        return s1, s2

    if node.kind == "concat":
        s1, e1 = build(nfa, node.a)
        s2, e2 = build(nfa, node.b)
        nfa.add(e1, None, s2)
        return s1, e2

    if node.kind == "alt":
        s1, e1 = build(nfa, node.a)
        s2, e2 = build(nfa, node.b)
        s = nfa.new_state()
        e = nfa.new_state()
        nfa.add(s, None, s1)
        nfa.add(s, None, s2)
        nfa.add(e1, None, e)
        nfa.add(e2, None, e)
        return s, e

    if node.kind == "star":
        s1, e1 = build(nfa, node.a)
        s = nfa.new_state()
        e = nfa.new_state()
        nfa.add(s, None, s1)
        nfa.add(s, None, e)
        nfa.add(e1, None, s1)
        nfa.add(e1, None, e)
        return s, e

    if node.kind == "plus":
        s1, e1 = build(nfa, node.a)
        e = nfa.new_state()
        nfa.add(e1, None, s1)
        nfa.add(e1, None, e)
        return s1, e

    if node.kind == "opt":
        s1, e1 = build(nfa, node.a)
        s = nfa.new_state()
        e = nfa.new_state()
        nfa.add(s, None, s1)
        nfa.add(s, None, e)
        nfa.add(e1, None, e)
        return s, e


def build_combined(specs):
    nfa = NFA()
    start = nfa.new_state()
    accept = {}
    for i, (name, pattern, skip) in enumerate(specs):
        s, e = build(nfa, parse(pattern))
        nfa.add(start, None, s)
        accept[e] = (name, skip, i)
    return nfa, start, accept


def closure(nfa, states):
    stack = list(states)
    seen = set(states)
    while stack:
        s = stack.pop()
        for sym, t in nfa.trans[s]:
            if sym is None and t not in seen:
                seen.add(t)
                stack.append(t)
    return frozenset(seen)


def move(nfa, states, c):
    result = set()
    for s in states:
        for sym, t in nfa.trans[s]:
            if sym == c:
                result.add(t)
    return result


def label_of(states, accept):
    best = None
    for s in states:
        if s in accept:
            name, skip, pr = accept[s]
            if best is None or pr < best[2]:
                best = (name, skip, pr)
    return None if best is None else (best[0], best[1])


ALPHABET = [chr(c) for c in range(128)]
TRAP = -1


def to_dfa(nfa, start, accept):
    start_set = closure(nfa, {start})
    ids = {start_set: 0}
    order = [start_set]
    trans = {}
    labels = {0: label_of(start_set, accept)}
    i = 0
    while i < len(order):
        cur = order[i]
        cur_id = ids[cur]
        for c in ALPHABET:
            moved = move(nfa, cur, c)
            if not moved:
                trans[(cur_id, c)] = TRAP
                continue
            clo = closure(nfa, moved)
            if clo not in ids:
                ids[clo] = len(order)
                order.append(clo)
                labels[ids[clo]] = label_of(clo, accept)
            trans[(cur_id, c)] = ids[clo]
        i += 1
    labels[TRAP] = None
    for c in ALPHABET:
        trans[(TRAP, c)] = TRAP
    return trans, labels, 0


def minimize(trans, labels, start):
    states = list(labels.keys())
    groups = {}
    for s in states:
        groups.setdefault(labels[s], set()).add(s)
    P = [frozenset(g) for g in groups.values()]
    W = list(P)
    while W:
        A = W.pop()
        for c in ALPHABET:
            X = frozenset(s for s in states if trans[(s, c)] in A)
            if not X:
                continue
            newP = []
            for Y in P:
                inter = Y & X
                diff = Y - X
                if inter and diff:
                    newP.append(inter)
                    newP.append(diff)
                    if Y in W:
                        W.remove(Y)
                        W.append(inter)
                        W.append(diff)
                    else:
                        W.append(inter if len(inter) <= len(diff) else diff)
                else:
                    newP.append(Y)
            P = newP
    group_id = {}
    for i, g in enumerate(P):
        for s in g:
            group_id[s] = i
    new_trans = {}
    new_labels = {}
    for g in P:
        rep = next(iter(g))
        gid = group_id[rep]
        new_labels[gid] = labels[rep]
        for c in ALPHABET:
            new_trans[(gid, c)] = group_id[trans[(rep, c)]]
    return new_trans, new_labels, group_id[start]


def build_lexer(specs=None):
    nfa, start, accept = build_combined(specs or TOKEN_SPECS)
    dfa = to_dfa(nfa, start, accept)
    return nfa, dfa, minimize(*dfa)


_nfa, _dfa, (TRANS, LABELS, START) = build_lexer()

DEAD = {s for s, lab in LABELS.items()
        if lab is None and all(TRANS[(s, c)] == s for c in ALPHABET)}


def tokenize(text, trans=None, labels=None, start=None):
    trans = TRANS if trans is None else trans
    labels = LABELS if labels is None else labels
    start = START if start is None else start
    tokens = []
    i, line, col, n = 0, 1, 1, len(text)
    while i < n:
        state, last, j = start, None, i
        while j < n:
            c = text[j]
            if ord(c) > 127:
                break
            state = trans[(state, c)]
            if state in DEAD:
                break
            j += 1
            if labels[state] is not None:
                last = (j, labels[state])
        if last is None:
            raise LexError(f"{line}:{col}: unexpected character {text[i]!r}")
        end, (name, skip) = last
        lexeme = text[i:end]
        if not skip:
            tokens.append(Token(name, lexeme, line, col))
        for ch in lexeme:
            if ch == "\n":
                line, col = line + 1, 1
            else:
                col += 1
        i = end
    tokens.append(Token("EOF", "", line, col))
    return tokens


TESTS = [
    ("", []),
    ("   \t\t  ", []),
    ("\r\n\r\n", []),
    ("0", [("INT", "0")]),
    ("00", [("INT", "0"), ("INT", "0")]),
    ("01", [("INT", "0"), ("INT", "1")]),
    ("123", [("INT", "123")]),
    ("_foo", [("IDENT", "_foo")]),
    ("foo_bar_1", [("IDENT", "foo_bar_1")]),
    ("while", [("WHILE", "while")]),
    ("functionx", [("IDENT", "functionx")]),
    ("()[]{},;", [("LPAREN", "("), ("RPAREN", ")"), ("LBRACKET", "["),
                  ("RBRACKET", "]"), ("LBRACE", "{"), ("RBRACE", "}"),
                  ("COMMA", ","), ("SEMI", ";")]),
    ("+ - * / %", [("PLUS", "+"), ("MINUS", "-"), ("STAR", "*"), ("SLASH", "/"),
                   ("PERCENT", "%")]),
    ("== != <= >= < > =", [("EQEQ", "=="), ("NEQ", "!="), ("LE", "<="),
                            ("GE", ">="), ("LT", "<"), ("GT", ">"), ("ASSIGN", "=")]),
    ("<==", [("LE", "<="), ("ASSIGN", "=")]),
    ("&& || !", [("AND", "&&"), ("OR", "||"), ("NOT", "!")]),
    ("!x != y", [("NOT", "!"), ("IDENT", "x"), ("NEQ", "!="), ("IDENT", "y")]),
    ("int bool true requires", [("TYPE_INT", "int"), ("TYPE_BOOL", "bool"),
                                    ("TRUE", "true"), ("REQUIRES", "requires")]),
    ("// comment\nx", [("IDENT", "x")]),
    ("x // trailing", [("IDENT", "x")]),
]

ERROR_TESTS = [
    ("x = ф", "1:5"),
    ("™", "1:1"),
    ("a\n  $", "2:3"),
]

POSITION_TESTS = [
    ("a\n  bb", [("a", 1, 1), ("bb", 2, 3)]),
]

if __name__ == "__main__":
    print(f"NFA states: {_nfa.count}")
    print(f"DFA states: {len(_dfa[1])}")
    print(f"minimized:  {len(LABELS)}")
    print()

    passed = 0
    total = len(TESTS) + len(ERROR_TESTS) + len(POSITION_TESTS)

    for src, expected in TESTS:
        result = [(t.kind, t.text) for t in tokenize(src)[:-1]]
        ok = result == expected
        passed += ok
        print(("PASS" if ok else "FAIL"), repr(src), "->", result)

    for src, expected_pos in ERROR_TESTS:
        try:
            tokenize(src)
            print("FAIL", repr(src), "-> expected error, got none")
        except LexError as e:
            ok = str(e).startswith(expected_pos + ":")
            passed += ok
            print(("PASS" if ok else "FAIL"), repr(src), "->", e)

    for src, expected in POSITION_TESTS:
        result = [(t.text, t.line, t.col) for t in tokenize(src)[:-1]]
        ok = result == expected
        passed += ok
        print(("PASS" if ok else "FAIL"), repr(src), "->", result)

    print()
    print(f"{passed}/{total} passed")
