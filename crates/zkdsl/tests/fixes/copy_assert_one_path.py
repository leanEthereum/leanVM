# #847, copy removal across branches and arms: The assert on `v`, an argument, runs on one path only: retargeting `t` into `v` must not move it.
def main():
    r = f(GEN, GEN ** 5, GEN)
    return


def f(a, v, c):
    t = a * a
    if c == 0:
        assert t == v
    return 0
