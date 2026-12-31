import math
from itertools import chain


def level(marks: list[int], gauge: int) -> int:
    marks.append(gauge)
    if marks[0] < gauge:
        marks[0] = gauge
    return marks[0] - marks[-1]


def tide(marks: list[int], rise: int, turns: int) -> int:
    high = 0
    for i in range(turns):
        high += level(marks, rise * i - 3)
    return high
