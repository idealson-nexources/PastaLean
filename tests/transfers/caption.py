def caption(widths: dict[str, int], name: str, text: str, gap: int) -> str:
    room = widths[name] - len(text) * 2 - gap
    return text.center(room)
