def keep(notes: list[int], note: int, urgent: bool) -> bool:
    if urgent or note > 9:
        notes.append(note)
        return True
    return False


def draft(notes: list[int], note: int, sealed: bool) -> int:
    done = keep(notes, note, not sealed)
    sealed = sealed and not done
    if sealed:
        return -1
    return len(notes)
