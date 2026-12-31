from oven import batch


def morning(trays: list[int], orders: list[int]) -> int:
    made = 0
    for i in range(len(orders)):
        made += batch(trays, orders[i])
    return made
