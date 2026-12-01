# A named `Const` argument past `u32` is passed at full width (main's #924): `echo(wide)` is 2^64 + 1, the word whose
# limbs are both 1.
def echo(k: Const):
    return k


def main():
    wide = 18446744073709551617
    p = 1
    p[1] = echo(wide)
    return
