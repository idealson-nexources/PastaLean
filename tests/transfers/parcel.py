def load(van: list[int], weight: int, limit: int) -> bool:
    if van[0] + weight > limit:
        return False
    van[0] += weight
    van[1] = van[1] + 1
    return True


def dispatch(van: list[int], parcels: list[int], limit: int) -> int:
    load(van, parcels[0], limit)
    load(van, parcels[-1], limit)
    return van[1]
