"""Strict source fragment for the cyclic list backend. No source execution."""
import ast
import hashlib


def reject(node, why):
    raise ValueError(f"cyclic:{node.lineno}:{node.col_offset + 1}: {why}")


def ir(node, op, *args, **fields):
    return dict(op=op, span=[node.lineno, node.col_offset, node.end_lineno, node.end_col_offset],
                args=list(args), **fields)


def binder(node, name, functions):
    if not name.isascii() or name in {"len", "print", "json", "list", "int"} or name in functions:
        reject(node, "unsupported or shadowed binding")
    return name


def lower(source):
    tree = ast.parse(source, feature_version=(3, 12))
    functions = {}
    declarations = []
    imported = False

    def expr(node, scope):
        def sub(n):
            return expr(n, scope)

        match node:
            case ast.Constant(value=x) if type(x) is int:
                return ir(node, "int", value=x)
            case ast.UnaryOp(ast.USub(), ast.Constant(value=x)) if type(x) is int:
                return ir(node, "int", value=-x)
            case ast.List(elts=xs):
                return ir(node, "list", *map(sub, xs))
            case ast.Name(id=x) if x in scope:
                return ir(node, "var", name=x)
            case ast.Subscript(value=a, slice=i) if not isinstance(i, (ast.Slice, ast.Tuple)):
                return ir(node, "index", sub(a), sub(i))
            case ast.BinOp(a, ast.Mult(), n):
                return ir(node, "times", sub(a), sub(n))
            case ast.Compare(a, [ast.Is()], [b]):
                return ir(node, "is", sub(a), sub(b))
            case ast.IfExp(ast.Compare(a, [ast.Eq()], [b]) as test, yes, no):
                return ir(node, "pick", ir(test, "eq", sub(a), sub(b)), sub(yes), sub(no))
            case ast.Call(ast.Name("len"), [arg], []):
                return ir(node, "len", sub(arg))
            case ast.Call(ast.Name(f), args, []) if functions.get(f) == len(args):
                return ir(node, "call", *map(sub, args), name=f)
            case _:
                reject(node, f"unsupported expression or unbound name ({type(node).__name__})")

    def block(stmts, scope, main, fixed=frozenset()):
        result = []
        for node in stmts:
            def sub(n):
                return expr(n, scope)

            match node:
                case ast.Assign([ast.Name(x)], value):
                    binder(node, x, functions)
                    if x in fixed:
                        reject(node, "rebinding a parameter or loop target")
                    result.append(ir(node, "set" if x in scope else "let", sub(value), name=x))
                    scope.add(x)
                case ast.Expr(ast.Call(ast.Attribute(a, "append"), [v], [])):
                    result.append(ir(node, "push", sub(a), sub(v)))
                case ast.Expr(ast.Call(ast.Attribute(a, "clear"), [], [])):
                    result.append(ir(node, "clear", sub(a)))
                case ast.For(ast.Name(x), seq, body, []):
                    # A newly allocated iterable cannot be mutated through an existing alias.
                    if x in scope or not isinstance(seq, (ast.List, ast.BinOp)):
                        reject(node, "loop needs a fresh target and a fresh list or repetition")
                    binder(node, x, functions)
                    result.append(ir(node, "loop", sub(seq), name=x,
                                     body=block(body, scope | {x}, main, fixed | {x})))
                case ast.Expr(ast.Call(ast.Name("print"), [
                        ast.Call(ast.Attribute(ast.Name("json"), "dumps"), [v], [])], [])) if main and imported:
                    result.append(ir(node, "emit", sub(v)))
                case _:
                    reject(node, f"unsupported statement ({type(node).__name__})")
        return result

    body = []
    for node in tree.body:
        if not body and isinstance(node, ast.Import) and ast.unparse(node) == "import json":
            imported = True
        elif not body and isinstance(node, ast.FunctionDef):
            f = binder(node, node.name, functions)
            a = node.args
            if (a.posonlyargs or a.vararg or a.kwarg or a.kwonlyargs or a.defaults or node.type_params
                    or node.decorator_list or not isinstance(node.body[-1], ast.Return)
                    or node.body[-1].value is None):
                reject(node, "expected a first-order function with final return")
            names = [binder(arg, arg.arg, functions) for arg in a.args]
            if len(set(names)) != len(names):
                reject(node, "duplicate parameter")
            for ann in [node.returns, *(arg.annotation for arg in a.args)]:
                if ann is not None and ast.unparse(ann) not in {"int", "list[int]", "list[list[int]]"}:
                    reject(ann, "unsupported annotation")
            scope = set(names)
            code = block(node.body[:-1], scope, False, frozenset(names))
            ret = node.body[-1]
            code.append(ir(ret, "return", expr(ret.value, scope)))
            declarations.append(ir(node, "function", name=f, params=names, body=code))
            functions[f] = len(names)
        else:
            body.append(node)
    if not body and not declarations:
        raise ValueError("cyclic: empty program")
    return dict(schema=1, functions=declarations, body=block(body, set(), True),
                source=hashlib.sha256(source.encode()).hexdigest(), json=imported)
