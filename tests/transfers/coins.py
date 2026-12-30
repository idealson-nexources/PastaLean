def take(purse: list[int], slot: int, amount: int, coin: int) -> int:
    purse[slot] = amount // coin
    return amount % coin


def change(purse: list[int], amount: int, big: int, small: int) -> int:
    return take(purse, 1, take(purse, 0, amount, big), small)
