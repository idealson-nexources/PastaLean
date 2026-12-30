def hand_over(early: list[int], late: list[int], worker: int) -> int:
    early.remove(worker)
    late.append(worker)
    late.remove(late[0])
    return early[0] - late[-1]
