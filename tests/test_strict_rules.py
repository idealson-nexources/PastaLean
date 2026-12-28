"""Admission by rules: new functions and renamed ones pass; captures, invented facts and hidden writes do not.

Needs a backend. Every admission here comes with a theorem that the kernel accepted on the emitted definition."""
import copy
import re

from pastalean import Session
from pastalean.strict import candidate, propose, Outside
import ast

ADMITTED = {
    # name: (mode, facts, reads, writes)
    "def read_count(xs: list[int]) -> int:\n    return len(xs)\n":
        ("value", [["live-int-list", 0], ["builtin-len"]], [[0]], []),
    "def poly(n: int, m: int) -> int:\n    return n * n - (m - 3) * -m\n":
        ("value", [["exact-int", 0], ["exact-int", 1]], [], []),
    "def seven() -> int:\n    return 7\n": ("value", [], [], []),
    "def spread(r: list[list[int]], xs: list[int]) -> int:\n    return len(r[1]) - len(r) + len(xs)\n":
        ("value", [["live-list-of-int-lists", 0], ["at-least-edges", 0, 2], ["live-int-list", 1], ["builtin-len"]],
         [[0, 1], [0], [1]], []),
    "def push(a: list[int], x: int) -> None:\n    a.append(x)\n":
        ("heap", [["live-int-list", 0], ["exact-int", 1], ["append-succeeds"]], [], [[0]]),
    "def two(a: list[int], b: list[int], x: int) -> int:\n    a.append(x)\n    b.append(x + 1)\n    return len(a) + len(b)\n":
        ("heap", [["live-int-list", 0], ["live-int-list", 1], ["exact-int", 2], ["builtin-len"],
                  ["append-succeeds"]], [[0], [1]], [[0], [1]]),
    "def deep(r: list[list[int]], a: list[int]) -> int:\n    a.append(len(a))\n    r[3].append(len(a) - len(r[0]))\n    return len(a) * len(r)\n":
        ("heap", [["live-list-of-int-lists", 0], ["at-least-edges", 0, 4], ["live-int-list", 1], ["builtin-len"],
                  ["append-succeeds"]], [[1], [1], [0, 0], [1], [0]], [[1], [0, 3]]),
    "def log(a: list[int], x: int) -> None:\n    a.append(len(a) * x)\n    raise ValueError('full: \"é\"')\n":
        ("heap", [["live-int-list", 0], ["exact-int", 1], ["builtin-len"], ["builtin-ValueError"],
                  ["append-succeeds"]], [[0]], [[0]]),
}

OUTSIDE = [
    # A name of the fragment captured by the function or by a parameter, or used twice.
    "def len(xs: list[int]) -> int:\n    return len(xs)\n",
    "def f(xs: list[int], len: int) -> int:\n    return len(xs)\n",
    "def ValueError(x: int) -> None:\n    raise ValueError('x')\n",
    "def f(f: int) -> int:\n    return f\n",
    "def f(x: int) -> int:\n    return y\n",
    # Observable things that the fragment does not know.
    "def f(x: int) -> int:\n    print(x)\n    return x\n",
    "def f(x: int) -> int:\n    global y\n    return x\n",
    "def f(a: list[int]) -> list[int]:\n    return a\n",
    "def f(a: list[int], b: list[list[int]]) -> None:\n    b.append(a)\n",
    "def f(a: list[int], x: int) -> int:\n    a.append(x)\n    return x\n    a.append(x)\n",
    "def f(x: int) -> int:\n    return True\n",
    "def f(x: int) -> int:\n    return 1.0\n",
    "def f(x: int) -> int:\n    return x // 2\n",
    "def f(x: int) -> bool:\n    return x\n",
    "def f(x: int, y: int = 2) -> int:\n    return x + y\n",
    "def f(x) -> int:\n    return x\n",
    "def f(x: int) -> None:\n    raise ValueError('\\ud800')\n",
    "x: int = 1\ndef f(x: int) -> int:\n    return x\n",
]


def refused(session, ir, certificate, code, stage, why=""):
    v = session.certify(ir, certificate, code)
    assert v["result"] and not v["accepted"] and v["stage"] == stage and why in v["why"], v


def main():
    checks = 0
    with Session(mode="run", best_effort=False) as s:
        for source, (mode, facts, reads, writes) in ADMITTED.items():
            info, result = s.strict_candidate(source.encode())
            assert result is not None, info
            assert info["rule"] == "structural"
            assert {k: v for k, v in info["certificate"].items() if k != "body"} == dict(
                mode=mode, facts=facts, reads=reads, writes=writes), info["certificate"]
            assert set(info["proved"]["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
            # Every name replaced, coherently: the same function without its names, hence the same rule.
            names = {info["name"], *(a.arg for a in ast.parse(source).body[0].args.args)}
            renamed = re.sub(r"\b(" + "|".join(names) + r")\b(?!:\s\"|: \")", lambda m: "new_" + m[1], source)
            other, again = s.strict_candidate(renamed.encode())
            assert again is not None and other["source"] != info["source"], other
            assert other["proved"]["function"] == info["proved"]["function"]
            assert other["certificate"] == info["certificate"]

            ir, cert, code = info["trace"]["frontend"], info["certificate"], result.lean_code
            def changed(**kw):
                return {**copy.deepcopy(cert), **kw}
            # A hypothesis that the function does not need, and each of its own hypotheses withdrawn.
            refused(s, ir, changed(facts=facts + [["at-least-edges", 0, 9]]), code, "certificate", "facts")
            refused(s, ir, changed(facts=facts + [["positive", 0]]), code, "certificate", "unknown fact")
            for i in range(len(facts)):
                refused(s, ir, changed(facts=facts[:i] + facts[i + 1:]), code, "certificate", "facts")
            if writes:
                refused(s, ir, changed(mode="value"), code, "certificate", "observable-state-requires-heap")
                refused(s, ir, changed(mode="value", writes=[]), code, "certificate", "writes")
                refused(s, ir, changed(writes=writes[1:]), code, "certificate", "writes")
            if reads:
                refused(s, ir, changed(reads=reads[1:]), code, "certificate", "reads")
            # Another reading of the source than the one of the IR.
            refused(s, ir, changed(body=cert["body"].replace("v0", "v1").replace("7", "8")), code, "certificate", "body")
            # The right certificate with the Lean of another function, or Lean that does not elaborate.
            broken = code.replace("+ₚ", "-ₚ", 1) if "+ₚ" in code else code.replace("*ₚ", "+ₚ", 1)
            if broken != code:
                refused(s, ir, cert, broken, "emitted", "not the function of the source")
            refused(s, ir, cert, code.replace(f"def {info['name']} ", "def another ", 1), "emitted")
            refused(s, ir, cert, code + "\nexample : 1 = 2 := rfl\n", "emitted")
            checks += 1

        # An operator changed in the IR and in the Lean: only the reading of CPython's tree tells.
        source = next(k for k in ADMITTED if k.startswith("def poly"))
        info, result = s.strict_candidate(source.encode())
        ir = copy.deepcopy(info["trace"]["frontend"])
        ir["body"][0]["body"][0]["value"]["op"] = "add"
        code = result.lean_code.replace("n *ₚ n -ₚ", "n *ₚ n +ₚ")
        assert code != result.lean_code
        refused(s, ir, info["certificate"], code, "certificate", "body")

        # The value translation of a function that writes: the theorem fails even with a heap certificate.
        source = next(k for k in ADMITTED if k.startswith("def two"))
        info, result = s.strict_candidate(source.encode())
        value = s.translate(source, target="command", mode="run", best_effort=False, heap=False)
        if value.ok:
            refused(s, info["trace"]["frontend"], info["certificate"], value.lean_code, "emitted")
        # One of the two appends removed, then their order changed.
        lines = result.lean_code.split("\n")
        at = [i for i, line in enumerate(lines) if "modifyRefM" in line]
        assert len(at) == 2
        dropped = lines[:at[0]] + lines[at[0] + 1:]
        swapped = list(lines)
        swapped[at[0]], swapped[at[1]] = lines[at[1]], lines[at[0]]
        for bad in (dropped, swapped):
            refused(s, info["trace"]["frontend"], info["certificate"], "\n".join(bad), "emitted", "not the function")
        # `sorry` and an axiom do not count as a proof of the emitted definition.
        refused(s, info["trace"]["frontend"], info["certificate"],
                re.sub(r"def two := .*?\n\nend ", "axiom two : PastaLean.Ref (List Int) → PastaLean.Ref (List Int) → "
                       "Int → PastaLean.HeapM Val Int\n\nend ", result.lean_code, flags=re.S), "emitted")

        # The proposer is not trusted: the backend reads the IR and refuses by itself.
        pure = dict(mode="value", facts=[["exact-int", 0]], reads=[], writes=[])
        for source in OUTSIDE:
            info, result = candidate(s, source.encode("utf-8"))
            assert result is None and info["status"] == "refused", (source, info)
            if "ud800" in source:  # a lone surrogate does not survive in JSON: only the proposer sees it
                continue
            refused(s, s.to_json_ir(source), pure, "", "function")
    try:
        propose(ast.parse("def f(x: int) -> int:\n    return 2 ** x").body[0])
        raise AssertionError("power accepted")
    except Outside:
        pass
    print(f"strict rules passed: {checks} functions and their renamed variants, {len(OUTSIDE)} refusals")


if __name__ == "__main__":
    main()
