# Rejected: `late` is not sized before the function's first call, or lies in a branch a run reaches after one.
def main():
    buf = HeapBuf(2)
    n = buf[1]
    setbuf(buf)
    late = HeapBuf(n)
    late[1] = 1
    return


def sq(x):
    return x * x


def setbuf(b):
    b[1] = GEN * GEN
    return
