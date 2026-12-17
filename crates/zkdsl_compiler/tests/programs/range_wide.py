# A range check whose bound passes `2^16`: `assert log x < 65537` holds for
# the witness x = GEN ** 32768, and its complement GEN ** (65536 - 32768) is
# an address too, so the memory stays at `2^16` words.
# Published: (GEN ** 32768, GEN ** 32768).
# public_input: GEN ** 32768, GEN ** 32768
# witness x: GEN ** 32768
from snark_lib import *


def main():
    x = hint_witness("x")
    assert log x < 65537
    p = GEN ** 0
    p[1] = x
    p[GEN] = x
    return
