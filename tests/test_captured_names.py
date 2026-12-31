"""A variable of the program that has the name of a constant of Lean, `true` or `List`: the emitted text means the constant where the generator does
(`guardNames`). What is translated does as Python, or Lean refuses it."""
import collections
import re

from pastalean import Session
from pastalean.backend.lean import run_program

NAMES = ["true", "false", "pure", "throw", "default", "some", "none", "id", "decide", "List", "Int", "Prod", "Id", "PastaLean", "ToString", "result", "err", "x", "self", "row"]
#: `V` is the name; what is called, and with what.
PROGRAMS = [
    ("def f(V: bool, xs: list[int]) -> int:\n    for z in xs:\n        if z > 2:\n            break\n    else:\n        return 100\n    return 0\n", ["False, [1, 5]", "True, [1]", "True, [5]"]),
    ("def f(n: int) -> int:\n    V = n > 3\n    while n > 0:\n        n -= 1\n        if n == 2:\n            break\n    else:\n        return 100 if V else 50\n    return 7 if V else 1\n",
     ["5", "2", "3"]),
    ("def f(V: int, xs: list[int]) -> list[int]:\n    ys = [y * V for y in xs if y > V and y < 9]\n    ys.append(len(xs) + V)\n    return ys\n", ["2, [1, 3, 5, 12]", "0, []"]),
    ("def f(xs: list[int]) -> int:\n    t = 0\n    for i, V in enumerate(xs):\n        if V < 0 or i > 3:\n            continue\n        t += V * i\n    return t\n", ["[4, -1, 5, 6, 9]", "[]"]),
    ("def f(V: int) -> str:\n    try:\n        if V == 0:\n            raise ValueError(\"zero\")\n        return str(V)\n    except ValueError as e:\n        return \"no\"\n", ["0", "4"]),
]


def main():
    done = collections.Counter()
    with Session(mode="run", best_effort=False) as s:
        for heap in (False, True):
            for program, calls in PROGRAMS:
                plain = None
                for name in ["a_name", *(NAMES[:2] if heap else NAMES)]:
                    source = re.sub(r"\bV\b", name, program)
                    env = {}
                    exec(source, env)
                    text = source + '\n\nif __name__ == "__main__":\n' + "".join(f"    print(f({c}))\n" for c in calls)
                    result = s.translate(text, heap=heap)
                    run = run_program(result.lean_code, timeout=120) if result.ok else None
                    if run is None or not run.ok:
                        assert name != "a_name", (source, result.error, run)
                        done["refused"] += 1
                        done[f"  {name}"] += 1
                        continue
                    wanted = [str(env["f"](*eval(f"({c},)"))) for c in calls]
                    assert run.stdout.split("\n")[:len(calls)] == wanted, (heap, source, wanted, run.stdout, result.lean_code)
                    done["as Python"] += 1
    assert not any(done[f"  {n}"] for n in ("true", "false")) and done["as Python"] > 80, done
    print(f"names of Lean in programs: {done['as Python']} programs as in Python, {done['refused']} refused by Lean: "
          + ", ".join(f"{k.strip()} {v}" for k, v in done.items() if k.startswith("  ")))


if __name__ == "__main__":
    main()
