"A text on one line, and an import under it."
import math


def wage(hours: int, rate: int) -> int:
    """No list here."""
    late = hours - 8
    if late > 0:
        return hours * rate + late * rate
    return hours * rate
