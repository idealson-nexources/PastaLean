import crane
from ledger import note


def unload(ship: list[int], book: list[int], most: int) -> int:
    lifted = crane.lift(ship, book, most)
    return note(book, lifted)
