from fares import charge


def crossings(wallet: list[int], loads: list[int], limit: int) -> int:
    total = 0
    for i in range(len(loads)):
        total += charge(wallet, loads[i], limit)
        if len(wallet) > 2:
            break
    else:
        total += charge(wallet, 0, limit)
    return total * 10 + len(wallet)
