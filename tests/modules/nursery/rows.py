import water
from water import dry


def rounds(pots: list[int], cans: int) -> int:
    used = 0
    for i in range(cans):
        spot = dry(pots)
        if spot < 0:
            return used
        used += water.pour(pots, spot, water.share(cans - i))
    return used
