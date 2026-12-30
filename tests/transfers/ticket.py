class Ticket:
    def __init__(self, seats: int, price: int) -> None:
        self.seats = seats
        self.price = price

    def cheaper(self, rebate: int) -> "Ticket":
        self.price -= rebate
        return self


def settle(seats: int, price: int, rebate: int, log: list[int]) -> int:
    ticket = Ticket(seats, price).cheaper(rebate)
    due = ticket.seats * ticket.price - rebate
    log.append(due)
    return due
