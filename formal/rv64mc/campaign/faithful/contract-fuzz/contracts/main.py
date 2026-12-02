# `main` (`MainStopC`): the stop's positive control, and `MainNoStopProbe`, the review's negative control (a
# `Stop := False` contract on a function that halts on a truncated input).
from contracts.common import Contract, BOT, TOP, MIN_SIZE, INPUT, stop_exact


def decodes(words):
    """`decodeInput` (`EndStatement.lean`): the input's counts consume exactly its words."""
    i = 0

    def take(n):
        nonlocal i
        if n > len(words) - i:
            raise ValueError
        i += n
        return words[i - n:i]
    try:
        n, = take(1)
        take(n)
        take(4)
        n, = take(1)
        take(2 * n)
        phases, = take(1)
        for _ in range(phases):
            paths, = take(1)
            for _ in range(paths):
                take(1)
                n, = take(1)
                take(n)
                h, = take(1)
                take(4 * h)
    except ValueError:
        return False
    return i == len(words)


class MainStopC(Contract):
    """`main(len)`: scoped (every block freed on return); the stop exact, `a0 = 2 ∧ (¬ Room τ P ∨ Fail)` with
    `Fail` the input not decoding and `P` the whole heap, so `Room` holds at entry and only `Fail` justifies a stop."""
    name = 'MainStopC'
    modules = ('Main',)
    shape = 'scoped'
    stops = True

    def P(self, c):
        return TOP - BOT - MIN_SIZE

    def stop(self, c, x, mem):
        n = c.regs[10]
        words = [mem.peek(INPUT + 8 * k) for k in range(n)]
        return stop_exact(c, x, self.P(c), not decodes(words))


class MainNoStopProbe(MainStopC):
    """The negative control: as `MainStopC` but `Stop := False`; must fail on a truncated input."""
    name = 'MainNoStopProbe'
    stops = False
