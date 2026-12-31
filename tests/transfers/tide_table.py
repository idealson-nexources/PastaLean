# Names given to types above the functions.
from typing import List

Metres = int
Heights = List[Metres]


def surge(heights: Heights, limit: Metres) -> Metres:
    over = 0
    for h in heights:
        if h > limit:
            over += h - limit
    heights.append(over)
    return over


def warned(heights: Heights, limit: Metres) -> bool:
    return surge(heights, limit) > limit
