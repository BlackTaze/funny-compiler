"""Reference semantics for the HW4 IR."""
import operator

OPS = {"+": operator.add, "-": operator.sub, "*": operator.mul, "neg": operator.neg,
       "!": operator.not_, "<": operator.lt, ">": operator.gt, "<=": operator.le,
       ">=": operator.ge, "==": operator.eq, "!=": operator.ne}


def i32(x):
    return (x + 2**31) % 2**32 - 2**31


def calc(op, args):
    if op in ("/", "%"):
        a, b = args
        q = abs(a) // abs(b)
        if (a < 0) != (b < 0):
            q = -q
        return i32(q if op == "/" else a - q * b)
    if op in ("==", "!=") and any(isinstance(a, list) for a in args):
        equal = args[0] is args[1]
        return equal if op == "==" else not equal
    result = OPS[op](*args)
    return i32(result) if type(result) is int else result


def run(program, name, args):
    fn = program[name]
    if len(args) != len(fn["params"]):
        raise ValueError("wrong argument count")
    env = dict(zip(fn["params"], args))
    label = fn["entry"]
    while True:
        for ins in fn["blocks"][label]:
            op = ins["op"]
            a = [env[x] if isinstance(x, str) else i32(x) if type(x) is int else x
                 for x in ins["args"]]
            if op == "ret":
                return a[0]
            if op in ("jmp", "br"):
                label = ins["targets"][1 if a and not a[0] else 0]
                break
            if op in ("requires", "ensures", "assert", "assume", "invariant"):
                if not a[0]:
                    raise AssertionError(op)
                continue
            if op == "mov":
                value = a[0]
            elif op == "call":
                value = run(program, ins["callee"], a)
            elif op == "length":
                value = len(a[0])
            elif op in ("index", "store"):
                if not 0 <= a[1] < len(a[0]):
                    raise IndexError(a[1])
                if op == "store":
                    a[0][a[1]] = a[2]
                    value = a[0]
                else:
                    value = a[0][a[1]]
            else:
                value = calc(op, a)
            env[ins["dst"]] = value
