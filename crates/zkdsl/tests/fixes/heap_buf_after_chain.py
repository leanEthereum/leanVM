# 29483d69b2: a `HeapBuf` after a chain of two `match`es, the first's arms entering the second.
def main():
    x = hint_witness("x")
    s = StackBuf(1)
    s[0] = 3
    for k in unroll(0, 2):
        s[0] = match(log(x), range(0, 2), lambda j: arm(s[0], k))
    b = HeapBuf(2)
    b[1] = 5
    return


@inline
def arm(v, k: Const):
    if const(k == 1):
        y = v * v
    return v
