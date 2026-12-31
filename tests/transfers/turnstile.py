"""A class made inside a function, whose property reads its instance only."""


def weekly(rides: list[int]) -> int:
    i, total = 0, 0
    while i < len(rides):
        total += rides[i] * 3
        i += 1
    return total


def passes(start):
    class Pass:
        def __init__(self, left):
            self.left = left

        @property
        def balance(self):
            self.left -= 1
            return self.left

    return Pass(start)


def ride(rides, card, log):
    due = weekly(rides)
    log.append(due)
    return due - card.balance


def trip(rides, start, log):
    return ride(rides, passes(start), log)
