"""Where a float decides, the provable twin is not Python's (docs/trust.md): the mark that says so, a program that shows
it, and the strict rules, which admit no float."""
from pastalean.api import Session
from pastalean.backend.lean import run_program

#: A known difference: Python and the runnable twin give 100000001, in the provable one the root is below 10 ** 8.
ROOT = "def f(n: int) -> int:\n    return int(n ** 0.5) + 1\n"
N = 10 ** 16 - 1
MARKED = {
    ROOT: "f: int",
    "def f(x: float) -> bool:\n    return x == 0.3\n": "f: a comparison",
    "def f(x: float) -> int:\n    return x // 2\n": "f: //",
    "def f(xs: list[float]) -> int:\n    n = 0\n    for x in xs:\n        n += round(x)\n    return n\n":
        "f: round",
    "def f(n: int) -> str:\n    m = n / 3\n    return str(m)\n": "f: a text",
    "import math\ndef f(n: int) -> int:\n    r = math.sqrt(n)\n    if r > 2:\n        return 1\n    return 0\n":
        "f: a comparison",
    "def g(n: int) -> float:\n    return n / 2\n\ndef f(n: int) -> int:\n    if g(n):\n        n = 0\n    return n\n":
        "f: a branch",
}
UNMARKED = [
    "def f(x: float, n: int) -> float:\n    return x * n + 0.5\n",
    "def f(n: int, xs: list[float]) -> int:\n    if n > len(xs):\n        return n // 2\n    return int('3')\n",
]
STRICT = [ROOT, "def f(x: float) -> float:\n    return x\n", "def f(n: int) -> int:\n    x = 1.5\n    return n\n",
          "def f(n: int) -> bool:\n    return n == 2.0\n", "def f(n: int) -> float:\n    return n / 2\n",
          "def f(n: int) -> int:\n    return round(n * 0.5)\n", "def f(xs: list[float]) -> int:\n    return len(xs)\n"]


def main():
    scope = {}
    exec(ROOT, scope)
    assert scope["f"](N) == 100000001
    with Session(mode="both", best_effort=False) as session:
        for source, mark in MARKED.items():
            result = session.translate(source)
            assert result.ok and result.float_decides == [mark], (source, result.error, result.float_decides)
        for source in UNMARKED:
            result = session.translate(source)
            assert result.ok and result.float_decides == [], (source, result.error, result.float_decides)
        text = session.translate(ROOT).lean_code
        for source in STRICT:
            info, result = session.strict_candidate(source.encode())
            assert result is None and info["status"] == "refused", (source, info)
    # the runnable twin runs; that the provable one is different is a theorem
    end = text.rindex("end PastaLean.User.Root")
    proof = f"""theorem f_exact : f {N} = 100000000 := by
  have root : ((({N} : Int) : ℝ) ^ (((0.5 : Rat) : ℝ))) = Real.sqrt {N} := by
    rw [Real.sqrt_eq_rpow]; norm_num
  have low : (99999999 : ℝ) ≤ Real.sqrt {N} := Real.le_sqrt_of_sq_le (by norm_num)
  have high : Real.sqrt {N} < 100000000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have value : ⌊Real.sqrt {N}⌋ = 99999999 := by
    rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
  have positive : ¬ Real.sqrt {N} < 0 := not_lt.mpr (Real.sqrt_nonneg _)
  show PastaLean.pyInt (Real.rpow ((({N} : Int)) : ℝ) ((0.5 : Rat) : ℝ)) + 1 = 100000000
  rw [show Real.rpow ((({N} : Int)) : ℝ) ((0.5 : Rat) : ℝ) = Real.sqrt {N} from root]
  show (if Real.sqrt {N} < 0 then ⌈Real.sqrt {N}⌉ else ⌊Real.sqrt {N}⌋) + 1 = 100000000
  rw [ite_eq_right positive, value]
  norm_num
#print axioms f_exact
def main : IO Unit := IO.println (f'rn {N})

"""
    run = run_program(text[:end] + proof + text[end:], timeout=300)
    assert run.ok and "100000001" in run.stdout and "sorryAx" not in run.stdout + run.stderr, run
    print(f"{len(MARKED)} marks, {len(UNMARKED)} functions without one, {len(STRICT)} refused by the strict rules")


if __name__ == "__main__":
    main()
