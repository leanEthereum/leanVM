# 29483d69b2: a `HeapBuf` after a `match` one of whose arms emits nothing is reserved on every path.
def main():
    x = hint_witness("x")
    s = StackBuf(1)
    s[0] = 3
    s[0] = match(log(x), range(0, 2), lambda k: arm(s[0], k))
    b = HeapBuf(2)
    b[1] = 5
    return


@inline
def arm(v, k: Const):
    if const(k == 1):
        y = v * v
    return v
