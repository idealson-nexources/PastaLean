import ledger


def lift(ship: list[int], book: list[int], most: int) -> int:
    crate = ship.pop()
    if crate > most:
        ship.append(crate)
        return 0
    ledger.note(book, crate)
    return crate
