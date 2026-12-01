# A `HeapBuf` allocated after a call is reserved right after the caller's frame, before the callee's.
def main():
    public = 1
    y = sq(public[1])
    buf = HeapBuf(2)
    buf[1] = y
    assert buf[1] == public[GEN]
    return


def sq(x):
    return x * x
