# 29483d69b2: `late`, allocated after a statement holding a call in a branch, moves before the
# branch, after `early`.
def main():
    a = hint_witness("a")
    early = HeapBuf(2)
    if a == GEN:
        y = sq(a)
    late = HeapBuf(2)
    late[1] = 5
    early[1] = 5
    return


def sq(x):
    return x * x
