"""Names that a program reads where it has taken them away: after `del x`, or with a bare `x: int` and no value.

Lean has no such state, so `del x` is translated to nothing, which is right only when no later read can see it. This
goes through each scope in the order of execution, from above: a branch, a loop or a handler may have run or not. What
it returns is, for each statement that would have to raise `NameError` later, the reason of a refusal."""
from __future__ import annotations

import ast

_SCOPES = (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda, ast.ClassDef)


def _own(node):
    """The nodes of the scope of `node`, without what is inside nested scopes; these are given themselves."""
    todo = list(ast.iter_child_nodes(node))
    while todo:
        child = todo.pop()
        yield child
        if not isinstance(child, _SCOPES):
            todo.extend(ast.iter_child_nodes(child))


def _reads(node, hidden=frozenset()):
    """The names that `node` reads around it: not the parameters and locals of a function inside, nor the variables of
    a comprehension."""
    if isinstance(node, ast.Name):
        return {node.id} - hidden if isinstance(node.ctx, ast.Load) else set()
    if isinstance(node, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
        first = node.generators[0].iter
        own = {n.id for g in node.generators for n in ast.walk(g.target) if isinstance(n, ast.Name)}
        rest = [n for n in ast.walk(node) if isinstance(n, ast.comprehension) and n in node.generators]
        parts = [getattr(node, f) for f in ("elt", "key", "value") if hasattr(node, f)]
        parts += [c for g in rest for c in g.ifs] + [g.iter for g in node.generators[1:]]
        return _reads(first, hidden) | {n for part in parts for n in _reads(part, hidden | own)}
    out = set()
    if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
        body = node.body if isinstance(node.body, list) else [node.body]
        outer = [*getattr(node, "decorator_list", []), *node.args.defaults, *filter(None, node.args.kw_defaults)]
        out = {n for part in outer for n in _reads(part, hidden)}
        own = _bound(node)
        return out | {n for part in body for n in _reads(part, hidden | own)}
    for child in ast.iter_child_nodes(node):
        out |= _reads(child, hidden)
    return out


def _bound(node):
    """The names of the scope of `node` that have a value at some point in it."""
    own = list(_own(node))
    bare = {n.target for n in own if isinstance(n, ast.AnnAssign) and n.value is None}
    bound = {n.id for n in own if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store) and n not in bare}
    bound |= {getattr(n, field, None) for n in own for field in ("name", "rest")}
    bound |= {(a.asname or a.name).split(".")[0] for n in own if isinstance(n, (ast.Import, ast.ImportFrom))
              for a in n.names}
    if hasattr(node, "args"):
        bound |= {a.arg for a in ast.walk(node.args) if isinstance(a, ast.arg)}
    return bound - {name for n in own if isinstance(n, (ast.Global, ast.Nonlocal)) for name in n.names}


class _Scope:
    """`gone` is, for each name that may have no value, the statements that took it away; None: not reached."""

    def __init__(self, reasons):
        self.reasons, self.breaks, self.continues = reasons, [], []

    def refuse(self, statements, line, name):
        for statement in statements:
            self.reasons.setdefault(
                statement, f"line {statement.lineno}: `{ast.unparse(statement)}` leaves `{name}` without a value, "
                           f"and line {line} may read it")

    @staticmethod
    def join(*states):
        out = None
        for state in states:
            if state is not None:
                out = {} if out is None else out
                for name, statements in state.items():
                    out[name] = out.get(name, frozenset()) | statements
        return out

    def expression(self, node, gone):
        """Reads first, then what `:=` and the targets bind."""
        if node is None:
            return gone
        for name in sorted(_reads(node) & set(gone)):
            self.refuse(gone[name], getattr(node, "lineno", 0), name)
        bound = {n.id for n in ast.walk(node) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
        return {name: s for name, s in gone.items() if name not in bound}

    def block(self, body, gone):
        for statement in body:
            if gone is None:
                return None
            gone = self.statement(statement, gone)
        return gone

    def loop(self, head, node, gone):
        breaks, continues, self.breaks, self.continues = self.breaks, self.continues, [], []
        start, end = gone, gone
        for _ in range(2):  # what one turn took away, the next one may read
            entered = self.expression(node.target, self.expression(head, start)) if hasattr(node, "target") \
                else self.expression(head, start)
            end = self.join(gone, self.block(node.body, entered), *self.continues)
            start = end
        exits, self.breaks, self.continues = self.breaks, breaks, continues
        return self.join(self.block(node.orelse, self.expression(head, end)), *exits)

    def statement(self, node, gone):
        if isinstance(node, ast.Delete):
            for target in node.targets:
                gone = self.delete(node, target, gone)
            return gone
        if isinstance(node, (ast.Return, ast.Raise)):
            self.expression(node, gone)
            return None
        if isinstance(node, ast.Break):
            self.breaks.append(gone)
            return None
        if isinstance(node, ast.Continue):
            self.continues.append(gone)
            return None
        if isinstance(node, ast.If):
            gone = self.expression(node.test, gone)
            return self.join(self.block(node.body, gone), self.block(node.orelse, gone))
        if isinstance(node, (ast.For, ast.AsyncFor)):
            return self.loop(node.iter, node, gone)
        if isinstance(node, ast.While):
            return self.loop(node.test, node, gone)
        if isinstance(node, (ast.With, ast.AsyncWith)):
            for item in node.items:
                gone = self.expression(item, gone)
            return self.block(node.body, gone)
        if isinstance(node, ast.Match):
            gone = self.expression(node.subject, gone)
            return self.join(gone, *(self.block(case.body, self.expression(case.guard, gone)) for case in node.cases))
        if isinstance(node, (ast.Try, getattr(ast, "TryStar", ast.Try))):
            # an exception may come after any statement of the body
            state, reached = gone, [gone]
            for statement in node.body:
                state = self.statement(statement, state) if state is not None else None
                reached.append(state)
            failed = self.join(*reached)
            ends = [self.block(node.orelse, state) if state is not None else None]
            for handler in node.handlers:
                # `except E as e` takes `e` away at its end
                ends.append(self.block(handler.body, self.expression(handler.type, failed)))
            last = self.join(*ends)
            if node.finalbody:
                self.block(node.finalbody, self.join(failed, *ends))
                return self.block(node.finalbody, last) if last is not None else None
            return last
        if isinstance(node, _SCOPES):
            return {name: s for name, s in gone.items() if name != getattr(node, "name", None)}
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            names = {(a.asname or a.name).split(".")[0] for a in node.names}
            return {name: s for name, s in gone.items() if name not in names}
        if isinstance(node, ast.AugAssign):
            self.expression(node.value, gone)
            for name in _reads(node.target) | {n.id for n in [node.target] if isinstance(n, ast.Name)}:
                if name in gone:
                    self.refuse(gone[name], node.lineno, name)
            return gone
        if isinstance(node, ast.AnnAssign) and node.value is None:
            return gone
        return self.expression(node, gone)

    def delete(self, node, target, gone):
        if isinstance(target, (ast.Tuple, ast.List)):
            for item in target.elts:
                gone = self.delete(node, item, gone)
            return gone
        if isinstance(target, ast.Name):
            if target.id in gone:
                self.refuse(gone[target.id], node.lineno, target.id)
            return {**gone, target.id: frozenset([node])}
        return self.expression(target, gone)


def _scope(node, reasons, module):
    own = list(_own(node))
    bare = {n.target for n in own if isinstance(n, ast.AnnAssign) and n.value is None}
    names = [n for n in own if isinstance(n, ast.Name) and n not in bare]
    outside = {name for n in own if isinstance(n, (ast.Global, ast.Nonlocal)) for name in n.names}
    bound = _bound(node)
    inner = set().union(*(_reads(n) for n in own if isinstance(n, _SCOPES)), set())
    for statement in own:
        if isinstance(statement, ast.Delete):
            deleted = {n.id for n in ast.walk(statement) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Del)}
            for name in sorted(deleted):
                where = f"line {statement.lineno}: `{ast.unparse(statement)}`"
                if name in outside:
                    reasons.setdefault(statement, f"{where} takes away `{name}` of another scope")
                elif name not in bound:
                    reasons.setdefault(statement, f"{where}: `{name}` has no value in this scope")
                elif name in inner:
                    reasons.setdefault(statement, f"{where}: a function inside reads `{name}`")
        elif not module and isinstance(statement, ast.AnnAssign) and statement.value is None \
                and isinstance(statement.target, ast.Name):
            name = statement.target.id
            if name not in bound and (name in inner or any(m.id == name for m in names)):
                reasons.setdefault(statement, f"line {statement.lineno}: `{name}` has an annotation and no value in "
                                              "this function, which reads it")
    walk = _Scope(reasons)
    walk.block(node.body, {})


def unbound(tree: ast.Module) -> dict[ast.stmt, str]:
    """For each `del` or bare annotation that a translation to nothing would get wrong, the reason, with the line."""
    reasons: dict[ast.stmt, str] = {}
    todo = [(tree, True)]
    while todo:
        node, module = todo.pop()
        if not isinstance(node, (ast.Lambda, ast.ClassDef)):
            _scope(node, reasons, module)
        todo.extend((n, False) for n in _own(node) if isinstance(n, _SCOPES))
    return reasons
