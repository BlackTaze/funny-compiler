"""Block-local optimization and backward CFG dataflow analysis."""
from copy import deepcopy
from runtime import OPS, calc

PASSES = ("const", "algebra", "dce")


def uses(ins):
    return {x for x in ins["args"] if isinstance(x, str)}


def transfer(ins, live):
    return (live - {ins.get("dst")}) | uses(ins)


def liveness(fn):
    blocks = fn["blocks"]
    cfg = {b: code[-1].get("targets", []) for b, code in blocks.items()}
    incoming = {b: set() for b in blocks}
    outgoing = {b: set() for b in blocks}
    while True:
        changed = False
        for b in reversed(blocks):
            live = set().union(*(incoming[s] for s in cfg[b]))
            outgoing[b] = live
            for ins in reversed(blocks[b]):
                live = transfer(ins, live)
            if live != incoming[b]:
                incoming[b] = live
                changed = True
        if not changed:
            return cfg, outgoing


def simplify(op, a):
    if op in ("+", "-") and a[1] == 0:
        return a[0]
    if op == "+" and a[0] == 0:
        return a[1]
    if op in ("*", "/") and a[1] == 1:
        return a[0]
    if op == "*" and a[0] == 1:
        return a[1]
    if op == "*" and 0 in a:
        return 0
    return None


def optimize(program, passes=PASSES):
    result = deepcopy(program)
    for fn in result.values():
        for block in fn["blocks"].values():
            constants = {}
            for ins in block:
                op, a = ins["op"], ins["args"]
                if "const" in passes:
                    a[:] = [constants.get(x, x) for x in a]
                    if (op in OPS or op in ("/", "%")) and not uses(ins):
                        if op not in ("/", "%") or a[1] != 0:
                            ins.update(op="mov", args=[calc(op, a)])
                if "algebra" in passes and ins["op"] == op:
                    value = simplify(op, a)
                    if value is not None:
                        ins.update(op="mov", args=[value])
                if "dst" in ins:
                    dst = ins["dst"]
                    constants.pop(dst, None)
                    if ins["op"] == "mov" and not uses(ins):
                        constants[dst] = ins["args"][0]
        if "dce" in passes:
            _, outgoing = liveness(fn)
            for b, code in fn["blocks"].items():
                live = outgoing[b]
                kept = []
                for ins in reversed(code):
                    if (ins["op"] in OPS or ins["op"] == "mov") and ins["dst"] not in live:
                        continue
                    kept.append(ins)
                    live = transfer(ins, live)
                code[:] = reversed(kept)
    return result


def analyze(fn):
    cfg, outgoing = liveness(fn)
    graph = {}
    for b, code in fn["blocks"].items():
        live = outgoing[b]
        for ins in reversed(code):
            dst = ins.get("dst", "")
            for temp in uses(ins) | {dst}:
                if temp.startswith("t"):
                    graph.setdefault(temp, set())
            if dst.startswith("t"):
                for other in live - {dst}:
                    if other.startswith("t"):
                        graph[dst].add(other)
                        graph.setdefault(other, set()).add(dst)
            live = transfer(ins, live)
    colors = {}
    for temp in sorted(graph, key=lambda t: (-len(graph[t]), int(t[1:]))):
        occupied = {colors[n] for n in graph[temp] if n in colors}
        colors[temp] = next(i for i in range(len(occupied) + 1) if i not in occupied)
    return dict(cfg=cfg, conflicts={k: sorted(v) for k, v in graph.items()}, colors=colors,
                metrics=dict(instructions=sum(map(len, fn["blocks"].values())),
                             temporaries=len(graph), colors=len(set(colors.values()))))
