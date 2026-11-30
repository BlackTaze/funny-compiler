import re

from checker import check_source
from parser import Node

H = "function f(int x, int[] a, bool b) returns int r "


def types_of(ast):
    """Все узлы с типом в порядке обхода: [(kind, ty), ...]."""
    out = []

    def walk(v):
        if isinstance(v, Node):
            if v.ty is not None:
                out.append((v.kind, v.ty))
            for x in v.f.values():
                walk(x)
        elif isinstance(v, list):
            for x in v:
                walk(x)

    walk(ast)
    return out


# (программа, фрагменты [(kind, ty)], которые должны встретиться в аннотированном AST)
POSITIVE = [
    (H + "{ r = x + 1; }", [("Binary", "int"), ("Var", "int"), ("Int", "int")]),
    (H + "{ b = x < 2 && !b || x == r; }", [("Binary", "bool")]),
    (H + "{ r = a[0] + length(a); a[x] = r; }", [("Index", "int"), ("Length", "int"), ("Store", "int[]")]),
    ("function g(int[][] m) returns int r { r = m[0][1]; m[1][2] = 3; }",
     [("Index", "int[]"), ("Index", "int"), ("Store", "int[][]")]),
    (H + "{ int y = 5; bool c = y > 0; if (c) { y = y - 1; } else y = 0; }",
     [("VarDecl", "int"), ("VarDecl", "bool")]),
    (H + "{ while (x > 0) invariant x >= 0 { x = x - 1; } assert x == 0; assume b; }", []),
    ("function f(int n) returns int r requires n >= 0 ensures r >= 0 { r = n; }", []),
    # рекурсия и вызов функции, объявленной ниже
    ("function f(int n) returns int r { r = f(n - 1) + g(true); }\n"
     "function g(bool c) returns int r { r = 1; }", [("Call", "int")]),
    # одинаковые имена в разных функциях и в соседних блоках
    ("function f(int x) returns int r { { int t = 1; } { int t = 2; } }\n"
     "function g(int x) returns int r { r = x; }", []),
    # бонус: вывод типов локальных
    (H + "{ var y = 5; var z; z = y > 0; var w = a; w[0] = y; r = w[1]; }",
     [("VarDecl", "int"), ("VarDecl", "bool"), ("VarDecl", "int[]")]),
    (H + "{ var c; if (b) { c = 1; } else { c = 2; } r = c; }", [("VarDecl", "int")]),
]

# (программа, ожидаемые ошибки — каждая строка должна встретиться в выводе)
NEGATIVE = [
    # имена
    (H + "{ r = y; }", ["1:56: unknown variable 'y'"]),
    (H + "{ y = 1; }", ["1:52: unknown variable 'y'"]),
    (H + "{ r = h(1); }", ["1:56: unknown function 'h'"]),
    (H + "{ int c = 1; int c = 2; }", ["1:63: 'c' is already declared at 1:52"]),
    (H + "{ int x = 1; }", ["1:52: 'x' is already declared at 1:16"]),
    ("function f(int x, bool x) returns int r { }", ["1:24: 'x' is already declared at 1:16"]),
    ("function f(int x) returns int x { }", ["1:31: 'x' is already declared at 1:16"]),
    ("function f() returns int r { }\nfunction f() returns int r { }",
     ["2:1: function 'f' is already declared at 1:1"]),
    (H + "{ r = z; int z = 1; }", ["1:56: unknown variable 'z'"]),       # использование до объявления
    (H + "{ int z = z + 1; }", ["1:60: unknown variable 'z'"]),
    (H + "{ { int t = 1; } r = t; }", ["1:71: unknown variable 't'"]),   # вне своей области
    (H + "{ if (b) int t = 1; r = t; }", ["unknown variable 't'"]),
    ("function f(int n) returns int r requires r > 0 { }", ["1:42: unknown variable 'r'"]),
    # типы
    (H + "{ r = b; }", ["1:52: cannot assign bool to 'r' of type int"]),
    (H + "{ int y = true; }", ["1:52: cannot initialize 'y' of type int with bool"]),
    (H + "{ r = x + b; }", ["1:60: right operand of '+' must be int, got bool"]),
    (H + "{ b = !x; }", ["1:57: operand of '!' must be bool, got int"]),
    (H + "{ b = x && b; }", ["left operand of '&&' must be bool, got int"]),
    (H + "{ b = x == b; }", ["1:58: operands of '==' must have the same type, got int and bool"]),
    (H + "{ if (x) { } }", ["1:56: condition of 'if' must be bool, got int"]),
    (H + "{ while (x) { } }", ["condition of 'while' must be bool, got int"]),
    (H + "{ while (b) invariant x { } }", ["invariant must be bool, got int"]),
    (H + "{ assert x; }", ["condition of 'assert' must be bool, got int"]),
    ("function f(int n) returns int r ensures r { }", ["'ensures' condition must be bool, got int"]),
    (H + "{ r = x[0]; }", ["1:56: indexed value must be an array, got int"]),
    (H + "{ r = a[b]; }", ["1:58: array index must be int, got bool"]),
    (H + "{ a[0] = b; }", ["1:52: cannot store bool into an element of int[]"]),
    (H + "{ r = length(x); }", ["argument of 'length' must be an array, got int"]),
    (H + "{ a = 5; }", ["cannot assign int to 'a' of type int[]"]),
    # вызовы
    ("function g(int p, bool q) returns int r { r = g(1); }",
     ["1:47: function 'g' expects 2 argument(s), got 1"]),
    ("function g(int p, bool q) returns int r { r = g(1, 2); }",
     ["1:52: argument 2 of 'g' must be bool, got int"]),
    ("function g(int p) returns bool r { r = g(1) + 1; }", ["left operand of '+' must be int, got bool"]),
    # бонус: вывод типов
    (H + "{ var y = 1; y = true; }", ["1:63: cannot assign bool to 'y': its type was inferred as int at 1:52"]),
    (H + "{ var y; y = b; y = 2; }", ["cannot assign int to 'y': its type was inferred as bool at 1:59"]),
    (H + "{ var y; }", ["1:52: cannot infer type of 'y': it is never assigned"]),
    (H + "{ var y; r = y; y = 1; }", ["1:63: type of 'y' is not known yet: assign it before use"]),
    (H + "{ var y; if (b) { y = 1; } else { y = true; } }", ["its type was inferred as int"]),
]


def test_positive():
    for src, frags in POSITIVE:
        ast, errors = check_source(src)
        assert not errors, (src, errors)
        got = types_of(ast)
        for frag in frags:
            assert frag in got, (src, frag, got)


def test_every_expression_typed():
    ast, _ = check_source(H + "{ var y = a[x] * 2; b = f(y, a, !b) > -1 && length(a) != 0; }")
    exprs = {"Int", "Bool", "Var", "Binary", "Unary", "Index", "Store", "Length", "Call"}

    def walk(v):
        if isinstance(v, Node):
            if v.kind in exprs:
                assert v.ty in ("int", "bool", "int[]"), (v.kind, v.ty)
            for x in v.f.values():
                walk(x)
        elif isinstance(v, list):
            for x in v:
                walk(x)

    walk(ast)


def test_first_valid_assignment():
    for declaration in ("var y; y = true + 1;", "var y = (true + 1) * 2;"):
        ast, errors = check_source(H + "{ " + declaration + " y = false; b = y; }")
        assert len(errors) == 1 and "left operand of '+' must be int" in errors[0], errors
        assert ("VarDecl", "bool") in types_of(ast)


def test_negative():
    for src, frags in NEGATIVE:
        _, errors = check_source(src)
        assert errors, src
        for e in errors:
            assert re.match(r"\d+:\d+: ", e), e
        text = "\n".join(errors)
        for frag in frags:
            assert frag in text, (src, frag, errors)


def test_many_errors_reported():
    src = (H + "{\n"
           "  r = y;\n"            # неизвестное имя
           "  int c = true;\n"     # несовместимый тип
           "  int c = 1;\n"        # повтор
           "  r = f(1);\n"         # число аргументов
           "  if (x) { }\n"        # условие
           "}")
    _, errors = check_source(src)
    assert [e.split(":")[0] for e in errors] == ["2", "3", "4", "5", "6"], errors


def test_no_cascade():
    # одна ошибка — одно сообщение, тип <error> гасит последствия
    _, errors = check_source(H + "{ r = (y + 1) * 2 + a[y]; b = y; var z = y; r = z; }")
    assert len(errors) == 4 and all("unknown variable 'y'" in e for e in errors), errors


def test_parse_errors_stop_checking():
    ast, errors = check_source(H + "{ r = ; }")
    assert ast is None and errors == [errors[0]] and "expected expression" in errors[0]


if __name__ == "__main__":
    for name, fn in list(globals().items()):
        if name.startswith("test_"):
            fn()
            print("ok", name)
