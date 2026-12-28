"""Opt-in checked IR and executable cyclic list regressions."""
from pathlib import Path
from pastalean.api import Session
from pastalean.backend.lean import run_program

source = Path(__file__).with_name("cyclic_example.py").read_text()
with Session(mode="run", heap=True, best_effort=False) as session:
    def translate(text):
        trace = {}
        result = session.translate(text, cyclic=True, trace=trace)
        assert result.ok and not result.degraded, result.error
        assert trace["cyclic"]["schema"] == 1
        return result.lean_code

    for opts in ({"heap": False}, {"best_effort": True}, {"mode": "both"}):
        assert not session.translate(source, cyclic=True, **opts).ok
    for invalid in ["x = dict()", "a = []\nfor i in a:\n    a.append(i)",
                    "def f(x):\n    x = []\n    return x", "a = []\nb = a[:]",
                    "a = []\na.extend([])", "a = []\na.insert(0, a)", "a = []\nprint(a)",
                    "a = []\nwhile a:\n    a.clear()", "x = [u for u in []]"]:
        failure = session.translate(invalid, cyclic=True)
        assert not failure.ok and failure.error.startswith("cyclic:"), invalid

    code = translate(source + """
a = [11]
b = [a, a]
b[-1].append(33)
print(json.dumps([b, b[0] is b[-1]]))
a.clear()
print(json.dumps(b))
""")
    res = run_program(code)
    assert res.ok and res.stdout == "3\n[[[11, 33], [11, 33]], true]\n[[], []]\n", res
    for bad, err in [("a.append(a)\nprint(json.dumps(a))", "Circular reference detected"),
                     ("a[-1].append(a)", "list index out of range")]:
        res = run_program(translate("import json\na = []\n" + bad))
        assert not res.ok and err in res.stderr + res.stdout, res
    # `*` takes the list on either side, and is a product between integers; a repetition shares its items.
    times = """import json
a = [1]
b = 2 * [a]
b[0].append(5)
print(json.dumps([2 * [1], [1] * 2, [1][0] * 2, 2 * 3, 0 * [1], -1 * [1], [1] * 0, [1] * -3]))
print(json.dumps([b, b[0] is b[1], b is a, a is 1, 3 * (a is a), [7, 8][a is a], [4] * (a is a)]))
print(json.dumps([10 if (a is a) == 1 else 20, 10 if a == 1 else 20]))
"""
    import contextlib
    import io
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        exec(times, {})
    res = run_program(translate(times))
    assert res.ok and res.stdout == out.getvalue(), (res, out.getvalue())
    # what Python answers but this backend does not: refused as such, and not with an exception of Python
    for bad, err in [("a = [[1]]\nb = [[1]] * [[1]]", "TypeError"),
                     ("a = [1]\nb = 1 if a == a else 2", "Unsupported"), ("b = 1 is 1", "Unsupported")]:
        res = run_program(translate(bad))
        assert not res.ok and err in res.stderr + res.stdout, (bad, res)
print("cyclic list backend passed")
