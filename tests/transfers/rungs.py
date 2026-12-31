# `range` from a number, in a loop that calls a function.
def climb(marks: list[int], rung: int) -> int:
    marks.append(rung * rung)
    return rung % 3


def rungs(marks: list[int], top: int) -> int:
    total = 0
    for r in range(2, top):
        if r == 7:
            break
        total += climb(marks, r)
    return total * 10 + len(marks)
