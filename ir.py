"""Lower an annotated Funny AST to typed three-address instructions."""
from checker import from_ast


class Builder:
    def __init__(self):
        self.blocks = {}
        self.types = {}
        self.names = {}
        self.current = self.block()

    def block(self):
        label = f"B{len(self.blocks)}"
        self.blocks[label] = []
        return label

    def emit(self, op, *args, dst=None, **fields):
        ins = dict(op=op, args=list(args), **fields)
        if dst is not None:
            ins["dst"] = dst
        self.blocks[self.current].append(ins)

    def register(self, prefix, ty):
        name = f"{prefix}{len(self.types)}"
        self.types[name] = ty
        return name

    def local(self, name, ty):
        reg = self.register("v", ty)
        self.names[name] = reg
        return reg

    def expr(self, node):
        k, f = node.kind, node.f
        if k == "Var":
            return self.names[f["name"]]
        if k == "Int":
            return (f["value"] + 2**31) % 2**32 - 2**31
        if k == "Bool":
            return f["value"] == "true"
        dst = self.register("t", node.ty)
        if k == "Binary" and f["op"] in ("&&", "||"):
            left = self.expr(f["left"])
            rhs, end = self.block(), self.block()
            self.emit("mov", left, dst=dst)
            targets = [rhs, end] if f["op"] == "&&" else [end, rhs]
            self.emit("br", left, targets=targets)
            self.current = rhs
            self.emit("mov", self.expr(f["right"]), dst=dst)
            self.emit("jmp", targets=[end])
            self.current = end
        elif k == "Call":
            self.emit("call", *(self.expr(a) for a in f["args"]), dst=dst, callee=f["name"])
        else:
            operands = {"Unary": ("operand",), "Binary": ("left", "right"),
                        "Index": ("arr", "idx"), "Store": ("arr", "idx", "val"),
                        "Length": ("arg",)}
            op = f.get("op", k.lower())
            if k == "Unary" and op == "-":
                op = "neg"
            self.emit(op, *(self.expr(f[key]) for key in operands[k]), dst=dst)
        return dst

    def checks(self, op, nodes):
        for node in nodes:
            self.emit(op, self.expr(node))

    def stmt(self, node):
        k, f = node.kind, node.f
        if k == "Block":
            for child in f["stmts"]:
                self.stmt(child)
        elif k == "VarDecl":
            value = self.expr(f["init"]) if f["init"] else default(node.ty)
            self.emit("mov", value, dst=self.local(f["name"], node.ty))
        elif k == "Assign":
            self.emit("mov", self.expr(f["value"]), dst=self.names[f["target"]])
        elif k in ("Assert", "Assume"):
            self.checks(k.lower(), [f["cond"]])
        elif k == "If":
            yes, no, end = self.block(), self.block(), self.block()
            self.emit("br", self.expr(f["cond"]), targets=[yes, no])
            for label, branch in [(yes, f["then"]), (no, f["else"])]:
                self.current = label
                if branch:
                    self.stmt(branch)
                self.emit("jmp", targets=[end])
            self.current = end
        elif k == "While":
            head, body, end = self.block(), self.block(), self.block()
            self.emit("jmp", targets=[head])
            self.current = head
            self.checks("invariant", f["invariants"])
            self.emit("br", self.expr(f["cond"]), targets=[body, end])
            self.current = body
            self.stmt(f["body"])
            self.emit("jmp", targets=[head])
            self.current = end
        else:
            raise ValueError(k)

    def function(self, fn):
        f = fn.f
        params = [self.local(p.f["name"], str(from_ast(p.f["type"]))) for p in f["params"]]
        self.checks("requires", f["requires"])
        ret = f["ret"].f
        ty = str(from_ast(ret["type"]))
        result = self.local(ret["name"], ty)
        self.emit("mov", default(ty), dst=result)
        self.stmt(f["body"])
        self.checks("ensures", f["ensures"])
        self.emit("ret", result)
        return dict(params=params, result_type=ty, types=self.types, entry="B0", blocks=self.blocks)


def default(ty):
    if ty.endswith("[]"):
        return None
    return False if ty == "bool" else 0


def lower(ast):
    return {fn.f["name"]: Builder().function(fn) for fn in ast.f["funcs"]}
