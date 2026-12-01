# #847, copy removal across branches and arms: `v` is written before a branch that returns and asserted after it, `a + b == v` false: the assert must stay.
def main():
    r = f(GEN ** 2, GEN ** 3)
    return


def f(a, b):
    v = a * b
    if a == GEN:
        return 0
    assert a + b == v
    return v
