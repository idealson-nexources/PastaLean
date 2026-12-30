def pack(flags: list[int], word: int) -> int:
    for i in range(len(flags)):
        word = word << 1 | flags[i] & 1
        flags[i] = word ^ 5
    return ~word
