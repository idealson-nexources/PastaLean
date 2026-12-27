"""Opt-in, fail-closed candidate selection for single-function modules.

The caller must discharge the listed facts and check the generated declaration.
Annotations alone do not establish the types of values at a call site.
"""
import ast
import hashlib


def span(node):
    return [node.lineno, node.col_offset, node.end_lineno, node.end_col_offset]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def classify(fn):
    """Recognize complete statement sequences, allowing parameter renaming."""
    args = fn.args.args
    names = [a.arg for a in args]
    if len(set(names)) != len(names) or set([fn.name, *names]) & {"len", "int", "list", "ValueError"}:
        return None
    if fn.decorator_list or fn.type_params or fn.args.defaults or fn.args.kwonlyargs or (
        fn.args.vararg or fn.args.kwarg or fn.args.posonlyargs
    ):
        return None
    types = [ast.unparse(a.annotation) if a.annotation else "" for a in args]
    ret = ast.unparse(fn.returns) if fn.returns else ""
    body = [ast.unparse(stmt) for stmt in fn.body]
    if types == ["int"] and ret == "int" and body == [f"return {names[0]} * {names[0]}"]:
        return "int-square", "value", ["exact-int"]
    if types == ["list[int]", "list[int]", "int"] and ret == "int":
        a, b, x = names
        if body == [f"{a}.append({x})", f"return len({b})"]:
            return "append-length", "heap", ["exact-int", "live-int-lists", "builtin-len", "append-succeeds"]
    if types == ["list[list[int]]", "int"] and ret == "int":
        rows, x = names
        if body == [f"{rows}[0].append({x})", f"return len({rows}[1])"]:
            return "nested-append-length", "heap", [
                "exact-int", "live-list-of-int-lists", "at-least-two-edges", "builtin-len", "append-succeeds"]
    if types == ["list[int]", "int"] and ret == "None" and len(body) in (1, 2):
        a, x = names
        last = fn.body[-1]
        if isinstance(last, ast.Raise) and last.cause is None and isinstance(last.exc, ast.Call):
            call = last.exc
            if (isinstance(call.func, ast.Name) and call.func.id == "ValueError" and not call.keywords
                    and len(call.args) == 1 and isinstance(call.args[0], ast.Constant)
                    and type(call.args[0].value) is str):
                facts = ["exact-int", "live-int-lists", "builtin-ValueError"]
                if len(body) == 1:
                    return "raise", "heap", facts
                if body[0] == f"{a}.append({x})":
                    return "append-raise", "heap", facts + ["append-succeeds"]
    return None


def candidate(session, source: bytes, requested="auto"):
    """Return a versioned decision and, only for supported shapes, a strict translation."""
    info = dict(schema=1, source=digest(source), requested=requested, mode=None, rule=None,
                facts=[], span=None, status="refused", reason=None)

    def reject(reason):
        info["reason"] = reason
        return info, None

    try:
        text = source.decode("utf-8")
        tree = ast.parse(text, feature_version=(3, 12))
    except (UnicodeError, SyntaxError):
        return reject("invalid-source")
    if len(tree.body) != 1 or not isinstance(tree.body[0], ast.FunctionDef):
        return reject("single-function-required")
    fn = tree.body[0]
    info.update(name=fn.name, span=span(fn), nodes=[
        [type(n).__name__, span(n)] for n in ast.walk(fn) if hasattr(n, "lineno")
    ])
    choice = classify(fn)
    if choice is None:
        return reject("unsupported-effects-or-types")
    rule, mode, facts = choice
    info.update(rule=rule, mode=mode, facts=facts)
    if requested not in ("auto", mode):
        return reject("observable-state-requires-heap" if mode == "heap" else "mode-outside-rule")
    trace = {}
    result = session.translate(text, target="command", mode="run", best_effort=False, heap=mode == "heap",
                               generic_element=None, library_namespace=None, imports_add=True,
                               prove_asserts=False, trace=trace)
    if not result.ok or result.degraded or result.counterexamples:
        info["error"] = result.error
        return reject("failed-or-degraded")
    info.update(status="candidate", emitted=digest(result.lean_code.encode()), trace=trace)
    return info, result
