# Nothing is annotated in `charge`: its types come from its callers.
def rebate(units: int, limit: int) -> int:
    if units > limit:
        return (units - limit) // 2
    return 0


def charge(wallet, units, limit):
    due = units * 3 - rebate(units, limit)
    wallet[0] -= due
    if wallet[0] < 0:
        wallet.append(wallet[0])
        wallet[0] = 0
    return due
