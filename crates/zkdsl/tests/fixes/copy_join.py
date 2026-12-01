# #847, copy removal across branches and arms: Each arm jumps through the same cells to its own join, where `t` is still read.
def main():
    r = f(GEN ** 0, GEN ** 3, GEN ** 4, GEN)
    assert r == GEN ** 14
    return


def f(c, a, b, p):
    r = match(log(c), range(0, 2), lambda i: g(a, b, p, i))
    return r


@inline
def g(a, b, p, i: Const):
    if const(i == 0):
        t = a * b
        s = StackBuf(1)
        s[0] = t
        if p == 0:
            print(a)
        else:
            print(b)
        y = t * s[0]
    else:
        t2 = a + b
        s2 = StackBuf(1)
        s2[0] = t2
        if p == 0:
            print(b)
        else:
            print(a)
        y = p * b
    return y
