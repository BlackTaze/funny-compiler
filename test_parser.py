import re

from parser import parse_source, sexp

H = "function f(int x, int[] a) returns int r "

POSITIVE = [
    (
        "function f(int x) returns int r { r = x + 1; }",
        "(Program [(Function f [(Param (Type int 0) x)] (Param (Type int 0) r) [] [] "
        "(Block [(Assign r (Binary + (Var x) (Int 1)))]))])",
    ),
    (
        H + "{ r = 1 + 2 * 3 - 4; }",
        "(Binary - (Binary + (Int 1) (Binary * (Int 2) (Int 3))) (Int 4))",
    ),
    (H + "{ a[x] = 5; }", "(Assign a (Store (Var a) (Var x) (Int 5)))"),
    (
        H + "{ a[0][1] = 5; }",
        "(Assign a (Store (Var a) (Int 0) (Store (Index (Var a) (Int 0)) (Int 1) (Int 5))))",
    ),
    (
        H + "{ if (x > 0) if (x > 1) r = 1; else r = 2; }",
        "(If (Binary > (Var x) (Int 0)) (If (Binary > (Var x) (Int 1)) "
        "(Assign r (Int 1)) (Assign r (Int 2))) _)",
    ),
    (
        H + "{ while (x > 0) invariant x >= 0 invariant true x = x - 1; }",
        "(While (Binary > (Var x) (Int 0)) [(Binary >= (Var x) (Int 0)) (Bool true)] "
        "(Assign x (Binary - (Var x) (Int 1))))",
    ),
    (H + "{ assert !(x == 1) && true || false; assume length(a) > 0; }",
     "(Assert (Binary || (Binary && (Unary ! (Binary == (Var x) (Int 1))) (Bool true)) (Bool false)))"),
    (H + "{ }", "(Block [])"),
    (H + "{ int y = g(1, a[0]); bool b; { b = true; } }", "(VarDecl (Type int 0) y (Call g [(Int 1) (Index (Var a) (Int 0))]))"),
    (
        "function f() returns int r requires r > 0 ensures r > 1 ensures r > 2 { }",
        "[(Binary > (Var r) (Int 0))] [(Binary > (Var r) (Int 1)) (Binary > (Var r) (Int 2))]",
    ),
    ("function f() returns int r { } function g() returns int r { }", "(Function g"),
    (H + "{ r = -x - -1; // note\n }", "(Binary - (Unary - (Var x)) (Unary - (Int 1)))"),
]

NEGATIVE = [
    ("", ["1:1: empty program"]),
    ("   \n// just a comment\n", ["empty program"]),
    (H + "{ r = (1 + 2; }", ["1:" + str(len(H) + 13) + ": expected ')', got ';'"]),
    (H + "{ if (x > 0 r = 1; }", ["expected ')'"]),
    (H + "{ r = 1;", ["expected '}' to close block opened at 1:" + str(len(H) + 1), "got end of input"]),
    (H + "{ r = 1; } }", ["expected 'function', got '}'"]),
    (H + "{ r = 1 +* 2; }", ["expected expression, got '*'"]),
    (H + "{ r == 1; }", ["expected '=', got '=='"]),
    (H + "{ r = 1 }", ["expected ';', got '}'"]),
    (H + "{ r = 1 < 2 < 3; }", ["non-associative"]),
    (H + "{ r = 1 $ 2; }", ["unexpected character '$'"]),
    (H + "{ r = ; x = ; }", ["expected expression, got ';'"] * 2),
    ("function f( returns int r { }", ["expected type"]),
    ("function f() int r { }", ["expected 'returns', got 'int'"]),
    ("function f() returns int r {\n  x = 1\n  y = 2;\n}", ["3:3: expected ';', got 'y'"]),
    ("}}}}", ["1:1"]),
    (H + "{ r = int; }", ["expected expression, got 'int'"]),
    (H + "{ 5 = 1; }", ["expected statement, got '5'"]),
    ("function f(5 x) returns int r { }", ["expected type"]),
    ("function function function", ["expected function name"]),
    ("{{{{{{{", ["1:1: expected 'function'"]),
]


def test_positive():
    for src, frag in POSITIVE:
        ast, errors = parse_source(src)
        assert not errors, (src, errors)
        assert frag in sexp(ast), (src, sexp(ast))


def test_negative():
    for src, frags in NEGATIVE:
        ast, errors = parse_source(src)
        assert errors, src
        text = "\n".join(errors)
        for e in errors:
            assert re.match(r"\d+:\d+: ", e), e
        for frag in frags:
            assert frag in text, (src, frag, errors)


def test_recovery_continues():
    src = H + "{ r = ; x = 1; r = (; a[0] = 2; }"
    ast, errors = parse_source(src)
    assert len(errors) == 2
    stmts = ast.f["funcs"][0].f["body"].f["stmts"]
    assert [sexp(s) for s in stmts] == [
        "(Assign x (Int 1))",
        "(Assign a (Store (Var a) (Int 0) (Int 2)))",
    ]


def test_no_hang_on_garbage():
    for src in ["(" * 50, "function f(" * 20, H + "{ " + "if " * 30, "] ) } ; , = + function",
                H + "{ a[ a[ a[ }", ")" * 100]:
        parse_source(src)


if __name__ == "__main__":
    for name, fn in list(globals().items()):
        if name.startswith("test_"):
            fn()
            print("ok", name)
