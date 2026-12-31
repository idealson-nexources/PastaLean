import queue_book
import doses as d


def arrive(waiting: list[int], person: int, limit: int) -> int:
    if queue_book.room(waiting, limit):
        return queue_book.enter(waiting, person)
    return -1


def treat(waiting: list[int], given: list[int], weight: int) -> int:
    who = queue_book.leave(waiting)
    given.append(d.dose(weight, len(waiting)))
    return who
