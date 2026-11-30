import json
import sys

from parser import dump, parse_source


# ---------- типы ----------

class Prim:
    def __init__(self, name):
        self.name = name

    def __str__(self):
        return self.name


INT = Prim("int")
BOOL = Prim("bool")
ERR = Prim("<error>")  # тип выражения с ошибкой, совместим со всем (чтобы не было лавины ошибок)


class Arr:
    def __init__(self, elem):
        self.elem = elem

    def __str__(self):
        return f"{prune(self.elem)}[]"


class Func:
    def __init__(self, params, ret):
        self.params = params
        self.ret = ret

    def __str__(self):
        return "(" + ", ".join(map(str, self.params)) + f") -> {self.ret}"


class TVar:
    """Переменная типа: тип локальной `var x`, пока он не выведен."""
    count = 0

    def __init__(self):
        TVar.count += 1
        self.id = TVar.count
        self.inst = None

    def __str__(self):
        return f"?{self.id}" if self.inst is None else str(prune(self))


def prune(t):
    while isinstance(t, TVar) and t.inst is not None:
        t = t.inst
    return t


def unify(a, b):
    a, b = prune(a), prune(b)
    if a is ERR or b is ERR:
        return True
    if isinstance(a, TVar):
        if a is not b:
            a.inst = b
        return True
    if isinstance(b, TVar):
        b.inst = a
        return True
    if isinstance(a, Arr) and isinstance(b, Arr):
        return unify(a.elem, b.elem)
    return a is b


def from_ast(node):
    t = INT if node.f["name"] == "int" else BOOL
    for _ in range(node.f["dims"]):
        t = Arr(t)
    return t


# ---------- таблица символов ----------

class Sym:
    def __init__(self, name, ty, pos, decl=None):
        self.name = name
        self.ty = ty
        self.pos = pos
        self.decl = decl            # узел VarDecl для `var x`, иначе None
        self.inferred_at = None     # где тип был выведен
        self.tainted = False        # первое присваивание было с ошибкой


ARITH = {"+", "-", "*", "/", "%"}
REL = {"<", "<=", ">", ">="}
EQ = {"==", "!="}
LOGIC = {"&&", "||"}


def at(pos):
    return f"{pos[0]}:{pos[1]}"


class Checker:
    def __init__(self):
        self.errors = []
        self.invalid_exprs = 0
        self.funcs = {}       # имя -> (Func, pos)
        self.scopes = []      # стек областей видимости текущей функции
        self.annotated = []   # (узел, тип) — типы окончательно проставляются в конце
        self.inferred = []    # символы `var` текущей функции

    def error(self, pos, msg):
        self.errors.append((pos, f"{at(pos)}: {msg}"))

    def note(self, node, t):
        self.annotated.append((node, t))
        return t

    def expect(self, node, t, want, what):
        if not unify(t, want):
            self.error(node.pos, f"{what} must be {want}, got {prune(t)}")

    # --- области видимости ---

    def declare(self, name, sym):
        prev = self.lookup(name)
        if prev:
            self.error(sym.pos, f"'{name}' is already declared at {at(prev.pos)}")
            return
        self.scopes[-1][name] = sym

    def lookup(self, name):
        for scope in reversed(self.scopes):
            if name in scope:
                return scope[name]
        return None

    def in_scope(self, fn, *args):
        self.scopes.append({})
        fn(*args)
        self.scopes.pop()

    # --- программа и функции ---

    def program(self, prog):
        funcs = prog.f["funcs"]
        for fn in funcs:  # проход 1: сигнатуры, чтобы работали рекурсия и вызов ниже объявленных
            name = fn.f["name"]
            sig = Func([from_ast(p.f["type"]) for p in fn.f["params"]], from_ast(fn.f["ret"].f["type"]))
            if name in self.funcs:
                self.error(fn.pos, f"function '{name}' is already declared at {at(self.funcs[name][1])}")
            else:
                self.funcs[name] = (sig, fn.pos)
        for fn in funcs:  # проход 2: тела
            self.function(fn)
        for node, t in self.annotated:
            node.ty = str(prune(t))
        self.errors.sort(key=lambda e: e[0])
        return [msg for _, msg in self.errors]

    def function(self, fn):
        self.scopes = [{}]
        self.inferred = []
        for p in fn.f["params"]:
            self.declare(p.f["name"], Sym(p.f["name"], from_ast(p.f["type"]), p.pos))
        for e in fn.f["requires"]:
            self.expect(e, self.expr(e), BOOL, "'requires' condition")
        ret = fn.f["ret"]
        self.declare(ret.f["name"], Sym(ret.f["name"], from_ast(ret.f["type"]), ret.pos))
        for e in fn.f["ensures"]:
            self.expect(e, self.expr(e), BOOL, "'ensures' condition")
        self.stmt(fn.f["body"])
        for sym in self.inferred:
            if isinstance(prune(sym.ty), TVar) and not sym.tainted:
                self.error(sym.pos, f"cannot infer type of '{sym.name}': it is never assigned")

    # --- операторы ---

    def stmt(self, s):
        k = s.kind
        if k == "Block":
            self.scopes.append({})
            for x in s.f["stmts"]:
                self.stmt(x)
            self.scopes.pop()
        elif k == "If":
            self.expect(s.f["cond"], self.expr(s.f["cond"]), BOOL, "condition of 'if'")
            self.in_scope(self.stmt, s.f["then"])
            if s.f["else"] is not None:
                self.in_scope(self.stmt, s.f["else"])
        elif k == "While":
            self.expect(s.f["cond"], self.expr(s.f["cond"]), BOOL, "condition of 'while'")
            for inv in s.f["invariants"]:
                self.expect(inv, self.expr(inv), BOOL, "invariant")
            self.in_scope(self.stmt, s.f["body"])
        elif k in ("Assert", "Assume"):
            self.expect(s.f["cond"], self.expr(s.f["cond"]), BOOL, f"condition of '{k.lower()}'")
        elif k == "VarDecl":
            self.var_decl(s)
        elif k == "Assign":
            sym = self.lookup(s.f["target"])
            t = self.expr(s.f["value"])
            if sym is None:
                self.error(s.pos, f"unknown variable '{s.f['target']}'")
            else:
                self.assign(sym, t, s.pos)

    def var_decl(self, s):
        name = s.f["name"]
        init = s.f["init"]
        t = self.expr(init) if init is not None else None  # до объявления: `int x = x;` — ошибка
        if s.f["type"] is not None:
            sym = Sym(name, from_ast(s.f["type"]), s.pos)
        else:
            sym = Sym(name, TVar(), s.pos, decl=s)
            self.inferred.append(sym)
        self.declare(name, sym)
        self.note(s, sym.ty)
        if init is not None:
            self.assign(sym, t, s.pos, init=True)

    def assign(self, sym, t, pos, init=False):
        cur = prune(sym.ty)
        if isinstance(cur, TVar):  # первое присваивание `var`-переменной задаёт её тип
            if prune(t) is ERR:
                sym.tainted = True
            else:
                unify(cur, t)
                sym.inferred_at = pos
            return
        if not unify(cur, t):
            if sym.inferred_at:
                self.error(pos, f"cannot assign {prune(t)} to '{sym.name}': "
                                f"its type was inferred as {cur} at {at(sym.inferred_at)}")
            elif init:
                self.error(pos, f"cannot initialize '{sym.name}' of type {cur} with {prune(t)}")
            else:
                self.error(pos, f"cannot assign {prune(t)} to '{sym.name}' of type {cur}")

    # --- выражения ---

    def expr(self, e):
        error_count = len(self.errors)
        invalid_before = self.invalid_exprs
        t = self.expr_type(e)
        # Ошибка в самом выражении или в любом операнде делает результат непригодным для вывода.
        if t is ERR or len(self.errors) != error_count or self.invalid_exprs != invalid_before:
            t = ERR
            self.invalid_exprs += 1
        return self.note(e, t)

    def expr_type(self, e):
        k = e.kind
        if k == "Int":
            return INT
        if k == "Bool":
            return BOOL
        if k == "Var":
            sym = self.lookup(e.f["name"])
            if sym is None:
                self.error(e.pos, f"unknown variable '{e.f['name']}'")
                return ERR
            t = prune(sym.ty)
            if isinstance(t, TVar):
                if not sym.tainted:
                    self.error(e.pos, f"type of '{sym.name}' is not known yet: assign it before use")
                return ERR
            return t
        if k == "Unary":
            op, t = e.f["op"], self.expr(e.f["operand"])
            want = INT if op == "-" else BOOL
            self.expect(e.f["operand"], t, want, f"operand of '{op}'")
            return want
        if k == "Binary":
            return self.binary(e)
        if k == "Index":
            at_ = self.array(e.f["arr"], "indexed value")
            self.expect(e.f["idx"], self.expr(e.f["idx"]), INT, "array index")
            return at_.elem if isinstance(at_, Arr) else ERR
        if k == "Store":
            at_ = self.array(e.f["arr"], "assigned value")
            self.expect(e.f["idx"], self.expr(e.f["idx"]), INT, "array index")
            val = self.expr(e.f["val"])
            if isinstance(at_, Arr) and not unify(at_.elem, val):
                self.error(e.pos, f"cannot store {prune(val)} into an element of {at_}")
            return at_
        if k == "Length":
            self.array(e.f["arg"], "argument of 'length'")
            return INT
        if k == "Call":
            return self.call(e)
        raise AssertionError(k)

    def array(self, node, what):
        t = prune(self.expr(node))
        if t is ERR or isinstance(t, Arr):
            return t
        self.error(node.pos, f"{what} must be an array, got {t}")
        return ERR

    def binary(self, e):
        op = e.f["op"]
        lt, rt = self.expr(e.f["left"]), self.expr(e.f["right"])
        if op in EQ:
            if not unify(lt, rt):
                self.error(e.pos, f"operands of '{op}' must have the same type, got {prune(lt)} and {prune(rt)}")
            return BOOL
        want = BOOL if op in LOGIC else INT
        self.expect(e.f["left"], lt, want, f"left operand of '{op}'")
        self.expect(e.f["right"], rt, want, f"right operand of '{op}'")
        return INT if op in ARITH else BOOL

    def call(self, e):
        name, args = e.f["name"], e.f["args"]
        types = [self.expr(a) for a in args]
        if name not in self.funcs:
            self.error(e.pos, f"unknown function '{name}'")
            return ERR
        sig = self.funcs[name][0]
        if len(args) != len(sig.params):
            self.error(e.pos, f"function '{name}' expects {len(sig.params)} argument(s), got {len(args)}")
            return sig.ret
        for i, (a, t, want) in enumerate(zip(args, types, sig.params), 1):
            self.expect(a, t, want, f"argument {i} of '{name}'")
        return sig.ret


def check_source(text):
    """Возвращает (аннотированный AST или None, список ошибок)."""
    ast, errors = parse_source(text)
    if errors:
        return None, errors
    return ast, Checker().program(ast)


def main(argv):
    args = [a for a in argv[1:] if not a.startswith("--")]
    src = open(args[0], encoding="utf-8").read() if args else sys.stdin.read()
    ast, errors = check_source(src)
    if ast is not None:
        if "--json" in argv:
            print(json.dumps(ast.to_dict(), indent=2, ensure_ascii=False))
        else:
            print("\n".join(dump(ast)))
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
