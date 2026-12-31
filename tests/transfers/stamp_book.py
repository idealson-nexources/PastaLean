# A type written with `type`, one made of another, and a local that has it.
type Page = list[int]
type Book = list[Page]


def stick(book: Book, stamp: int) -> int:
    book[1].append(stamp)
    return len(book[1]) * stamp + len(book[0])
