def draw(jars, place):
    jar = jars.pop(place)
    return jar % 7


def tidy(jars, wanted):
    jars.remove(wanted)
    jars.append(-wanted)


def spare(jars):
    return jars[0]
