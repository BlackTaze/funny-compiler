import argparse
import json
import sys

from checker import check_source
from ir import lower
from optimize import PASSES, analyze, optimize


def compile_source(text, passes=PASSES):
    ast, errors = check_source(text)
    if errors:
        raise ValueError("\n".join(errors))
    before = lower(ast)
    after = optimize(before, passes)
    return {key: dict(functions=program, analysis={n: analyze(f) for n, f in program.items()})
            for key, program in [("before", before), ("after", after)]}


def main():
    cli = argparse.ArgumentParser(description="Funny HW4 compiler")
    cli.add_argument("source", nargs="?", type=argparse.FileType("r"), default=sys.stdin)
    cli.add_argument("--passes", nargs="*", choices=PASSES, default=PASSES)
    args = cli.parse_args()
    try:
        report = compile_source(args.source.read(), args.passes)
    except ValueError as error:
        cli.exit(1, f"{error}\n")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
