"""Exercise the opt-in policy without booting a backend."""
from types import SimpleNamespace
from pastalean.strict import candidate


class Probe:
    degraded = False
    accepted = True
    by_value = False

    def certify(self, ir, certificate, code):
        return dict(accepted=self.accepted, function="", theorem="", axioms=[], premises=[])

    def translate(self, text, **options):
        assert not options["best_effort"] and options["mode"] == "run"
        # `blocks`, tried when the certificate of a rule by value is refused, writes for a heap.
        assert options["heap"] == ("append" in text) or not self.accepted and not self.by_value
        options["trace"].update(frontend={})
        return SimpleNamespace(ok=True, degraded=self.degraded, error=None,
                               lean_code="probe", counterexamples=[])


p = Probe()
pure = b"def f(n: int) -> int:\n    return n * n"
effect = b"def g(u: list[int], v: list[int], n: int) -> int:\n    u.append(n)\n    return len(v)"
assert candidate(p, pure)[0]["mode"] == "value"
assert candidate(p, effect)[0]["mode"] == "heap"
assert candidate(p, effect, "value")[0]["reason"] == "observable-state-requires-heap"
for bad in [pure.replace(b"*", b"/"), pure.replace(b"n * n", b"m * n"), b"@other\n" + pure, effect.replace(b"g(", b"len("),
            effect.replace(b"u.append", b"w.append"), effect.replace(b"append", b"extend"), effect + b"\nprint(0)"]:
    assert candidate(p, bad)[1] is None
nested = b"def h(z: list[list[int]], n: int) -> int:\n    z[0].append(n)\n    return len(z[1])"
assert candidate(p, nested)[0]["rule"] == "nested-append-length"
assert candidate(p, nested, "value")[0]["reason"] == "observable-state-requires-heap"
# An index from the end: not of this rule, but `calls` reads it.
assert candidate(p, nested.replace(b"[0]", b"[-1]"))[0]["rule"] == "calls"
for other in [nested.replace(b"[1]", b"[:]"),
              nested.replace(b"list[list[int]]", b"list[int]")]:
    assert candidate(p, other)[1] is None
p.accepted = False
assert candidate(p, pure)[1] is None and candidate(p, pure)[0]["reason"] == "certificate-refused"
p.by_value = True
assert candidate(p, pure, "value")[0]["reason"] == "certificate-refused"
p.by_value, p.degraded = False, True
assert candidate(p, pure)[0]["reason"] == "failed-or-degraded"
print("strict candidate selection passed")
