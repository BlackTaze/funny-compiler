import json
import sys

from lexer import LexError, tokenize


class Node:
    def __init__(self, kind, tok, **fields):
        self.kind = kind
        self.pos = (tok.line, tok.col)
        self.f = fields
        self.ty = None  # тип, проставляет checker.py (HW3)

    def to_dict(self):
        d = {"kind": self.kind, "pos": list(self.pos)}
        if self.ty is not None:
            d["ty"] = self.ty
        for k, v in self.f.items():
            d[k] = _conv(v)
        return d


def _conv(v):
    if isinstance(v, Node):
        return v.to_dict()
    if isinstance(v, list):
        return [_conv(x) for x in v]
    return v


def sexp(v):
    if isinstance(v, Node):
        return "(" + " ".join([v.kind] + [sexp(x) for x in v.f.values()]) + ")"
    if isinstance(v, list):
        return "[" + " ".join(sexp(x) for x in v) + "]"
    return "_" if v is None else str(v)


def dump(v, ind=0, label=""):
    pad = "  " * ind
    if isinstance(v, Node):
        scalars = " ".join(f"{k}={x}" for k, x in v.f.items()
                           if not isinstance(x, (Node, list)) and x is not None)
        head = f"{pad}{label}{v.kind}" + (f" {scalars}" if scalars else "")
        if v.ty is not None:
            head += f" : {v.ty}"
        lines = [f"{head}  @{v.pos[0]}:{v.pos[1]}"]
        for k, x in v.f.items():
            if isinstance(x, (Node, list)):
                lines += dump(x, ind + 1, f"{k}: ")
        return lines
    if isinstance(v, list):
        if not v:
            return [f"{pad}{label}[]"]
        lines = [f"{pad}{label}[{len(v)}]"]
        for x in v:
            lines += dump(x, ind + 1)
        return lines
    return [f"{pad}{label}{v}"]


NAMES = {"LPAREN": "'('", "RPAREN": "')'", "LBRACE": "'{'", "RBRACE": "'}'",
         "LBRACKET": "'['", "RBRACKET": "']'", "SEMI": "';'", "ASSIGN": "'='",
         "COMMA": "','", "IDENT": "identifier"}

RELOPS = {"EQEQ", "NEQ", "LT", "LE", "GT", "GE"}
STMT_START = {"IF", "WHILE", "LBRACE", "ASSERT", "ASSUME", "TYPE_INT", "TYPE_BOOL", "VAR", "IDENT"}


class ParseError(Exception):
    def __init__(self, tok, msg):
        self.tok = tok
        self.msg = msg


class Parser:
    def __init__(self, tokens):
        self.t = tokens
        self.i = 0
        self.errors = []

    @property
    def cur(self):
        return self.t[self.i]

    def at(self, *kinds):
        return self.cur.kind in kinds

    def next(self):
        tok = self.cur
        if tok.kind != "EOF":
            self.i += 1
        return tok

    def expect(self, kind, what=None):
        if self.cur.kind != kind:
            raise ParseError(self.cur, f"expected {what or NAMES.get(kind, repr(kind.lower()))}")
        return self.next()

    def report(self, e):
        got = "end of input" if e.tok.kind == "EOF" else repr(e.tok.text)
        self.errors.append(f"{e.tok.line}:{e.tok.col}: {e.msg}, got {got}")

    def program(self):
        first = self.cur
        funcs = []
        if self.at("EOF"):
            self.errors.append("1:1: empty program, expected 'function'")
        while not self.at("EOF"):
            start = self.i
            try:
                funcs.append(self.function())
            except ParseError as e:
                self.report(e)
                if self.i == start:
                    self.next()
                while not self.at("FUNCTION", "EOF"):
                    self.next()
        return Node("Program", first, funcs=funcs)

    def function(self):
        t = self.expect("FUNCTION")
        name = self.expect("IDENT", "function name").text
        self.expect("LPAREN")
        params = []
        if not self.at("RPAREN"):
            params.append(self.param())
            while self.at("COMMA"):
                self.next()
                params.append(self.param())
        self.expect("RPAREN")
        self.expect("RETURNS")
        ret = self.param()
        requires, ensures = [], []
        while self.at("REQUIRES", "ENSURES"):
            (requires if self.next().kind == "REQUIRES" else ensures).append(self.expr())
        body = self.block()
        return Node("Function", t, name=name, params=params, ret=ret,
                    requires=requires, ensures=ensures, body=body)

    def param(self):
        ty = self.type()
        name = self.expect("IDENT", "parameter name")
        return Node("Param", name, type=ty, name=name.text)

    def type(self):
        if not self.at("TYPE_INT", "TYPE_BOOL"):
            raise ParseError(self.cur, "expected type ('int' or 'bool')")
        t = self.next()
        dims = 0
        while self.at("LBRACKET"):
            self.next()
            self.expect("RBRACKET")
            dims += 1
        return Node("Type", t, name=t.text, dims=dims)

    def block(self):
        t = self.expect("LBRACE")
        stmts = []
        while not self.at("RBRACE", "EOF"):
            start = self.i
            try:
                stmts.append(self.stmt())
            except ParseError as e:
                self.report(e)
                self.sync_stmt(start)
        if not self.at("RBRACE"):
            raise ParseError(self.cur, f"expected '}}' to close block opened at {t.line}:{t.col}")
        self.next()
        return Node("Block", t, stmts=stmts)

    def sync_stmt(self, start):
        while not self.at("EOF", "RBRACE"):
            if self.at("SEMI"):
                self.next()
                return
            if self.i > start and self.cur.kind in STMT_START:
                return
            self.next()

    def stmt(self):
        t = self.cur
        k = t.kind
        if k == "LBRACE":
            return self.block()
        if k == "IF":
            self.next()
            self.expect("LPAREN")
            cond = self.expr()
            self.expect("RPAREN")
            then = self.stmt()
            els = None
            if self.at("ELSE"):
                self.next()
                els = self.stmt()
            return Node("If", t, cond=cond, then=then, **{"else": els})
        if k == "WHILE":
            self.next()
            self.expect("LPAREN")
            cond = self.expr()
            self.expect("RPAREN")
            invs = []
            while self.at("INVARIANT"):
                self.next()
                invs.append(self.expr())
            return Node("While", t, cond=cond, invariants=invs, body=self.stmt())
        if k in ("ASSERT", "ASSUME"):
            self.next()
            cond = self.expr()
            self.expect("SEMI")
            return Node(k.capitalize(), t, cond=cond)
        if k in ("TYPE_INT", "TYPE_BOOL", "VAR"):
            if k == "VAR":  # var x [= e];  тип выведет checker (бонус HW3)
                self.next()
                ty = None
            else:
                ty = self.type()
            name = self.expect("IDENT", "variable name").text
            init = None
            if self.at("ASSIGN"):
                self.next()
                init = self.expr()
            self.expect("SEMI")
            return Node("VarDecl", t, type=ty, name=name, init=init)
        if k == "IDENT":
            self.next()
            idxs = []
            while self.at("LBRACKET"):
                self.next()
                idxs.append(self.expr())
                self.expect("RBRACKET")
            self.expect("ASSIGN")
            val = self.expr()
            self.expect("SEMI")
            return Node("Assign", t, target=t.text,
                        value=self.desugar(t, Node("Var", t, name=t.text), idxs, val))
        raise ParseError(t, "expected statement")

    def desugar(self, t, base, idxs, val):
        if not idxs:
            return val
        i = idxs[0]
        inner = val
        if len(idxs) > 1:
            inner = self.desugar(t, Node("Index", t, arr=base, idx=i), idxs[1:], val)
        return Node("Store", t, arr=base, idx=i, val=inner)

    def expr(self):
        return self.or_()

    def binary_left(self, sub, kinds):
        left = sub()
        while self.cur.kind in kinds:
            op = self.next()
            left = Node("Binary", op, op=op.text, left=left, right=sub())
        return left

    def or_(self):
        return self.binary_left(self.and_, {"OR"})

    def and_(self):
        return self.binary_left(self.cmp, {"AND"})

    def cmp(self):
        left = self.add()
        if self.cur.kind in RELOPS:
            op = self.next()
            left = Node("Binary", op, op=op.text, left=left, right=self.add())
            if self.cur.kind in RELOPS:
                raise ParseError(self.cur, "comparison operators are non-associative, add parentheses")
        return left

    def add(self):
        return self.binary_left(self.mul, {"PLUS", "MINUS"})

    def mul(self):
        return self.binary_left(self.unary, {"STAR", "SLASH", "PERCENT"})

    def unary(self):
        if self.at("MINUS", "NOT"):
            op = self.next()
            return Node("Unary", op, op=op.text, operand=self.unary())
        return self.postfix()

    def postfix(self):
        node = self.primary()
        while self.at("LBRACKET"):
            t = self.next()
            idx = self.expr()
            self.expect("RBRACKET")
            node = Node("Index", t, arr=node, idx=idx)
        return node

    def primary(self):
        t = self.cur
        k = t.kind
        if k == "INT":
            self.next()
            return Node("Int", t, value=int(t.text))
        if k in ("TRUE", "FALSE"):
            self.next()
            return Node("Bool", t, value=t.text)
        if k == "IDENT":
            self.next()
            if self.at("LPAREN"):
                self.next()
                args = []
                if not self.at("RPAREN"):
                    args.append(self.expr())
                    while self.at("COMMA"):
                        self.next()
                        args.append(self.expr())
                self.expect("RPAREN")
                return Node("Call", t, name=t.text, args=args)
            return Node("Var", t, name=t.text)
        if k == "LENGTH":
            self.next()
            self.expect("LPAREN")
            arg = self.expr()
            self.expect("RPAREN")
            return Node("Length", t, arg=arg)
        if k == "LPAREN":
            self.next()
            e = self.expr()
            self.expect("RPAREN")
            return e
        raise ParseError(t, "expected expression")


def parse_source(text):
    try:
        tokens = tokenize(text)
    except LexError as e:
        return None, [str(e)]
    p = Parser(tokens)
    ast = p.program()
    return ast, p.errors


def main(argv):
    args = [a for a in argv[1:] if not a.startswith("--")]
    src = open(args[0], encoding="utf-8").read() if args else sys.stdin.read()
    ast, errors = parse_source(src)
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    if "--json" in argv:
        print(json.dumps(ast.to_dict(), indent=2, ensure_ascii=False))
    else:
        print("\n".join(dump(ast)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
