# Rejected: `late` is not sized before the function's first call, or lies in a branch a run reaches after one.
def main():
    public = 1
    n = public[1]
    if n != 1:
        m = sq(n)
    if n != 3:
        late = HeapBuf(2)
        late[1] = 1
    return


def sq(x):
    return x * x


def setbuf(b):
    b[1] = GEN * GEN
    return
