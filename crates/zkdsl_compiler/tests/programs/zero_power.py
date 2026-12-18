# `b ** 0` is 1, and its base still runs: `one()` pops the first entry of
# stream "x" and asserts it, so the second pop reads the second entry, 5.
# Published: (5, 1).
# public_input: 5, 1
# witness x: 1
# witness x: 5
from snark_lib import *


def one():
    x = hint_witness("x")
    assert x == 1
    return x


def main():
    y = one() ** 0
    z = hint_witness("x")
    p = GEN ** 0
    p[1] = z
    p[GEN] = y
    return
