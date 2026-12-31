"""A property that reaches a list by a variable of the function around its class: nothing that `score` is given says so."""


def points(marks: list[int]) -> int:
    i, total = 0, 1
    while i < len(marks):
        total += marks[i]
        i += 1
    return total


def judge(notes, strict):
    class Judge:
        @property
        def verdict(self):
            notes.append(strict)
            return len(notes)

    return Judge()


def score(marks, taster, log):
    total = points(marks)
    log.append(total)
    return total * taster.verdict


def evening(marks, notes, log):
    return score(marks, judge(notes, 1), log)
