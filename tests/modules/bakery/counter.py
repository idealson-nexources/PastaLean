from oven import batch


def morning(trays: list[int], orders: list[int]) -> int:
    made = 0
    for o in orders:
        made += batch(trays, o)
    return made
