# Two loops, one in the other, and a `return` in each; a list that the loop goes over while it grows.
def inspect(bags: list[int], banned: list[int], log: list[int]) -> bool:
    for bag in bags:
        if bag < 0:
            log.append(-1)
            return False
        for b in banned:
            if bag == b:
                log.append(bag)
                return False
        log.append(bag * 2)
    return True
