def last_move(moves: list[int], kept: int) -> int:
    if len(moves) <= kept:
        return 0
    return moves.pop()


def undo(position: list[int], moves: list[int], redo: list[int]) -> int:
    move = last_move(moves, 1)
    redo.append(move)
    position[0] -= move
    return position[0]
