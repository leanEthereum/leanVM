# 29483d69b2: a `HeapBuf` after a branch whose first block emits nothing is reserved on every path.
def main():
    x = hint_witness("x")
    if x != GEN:
        y = x * x
    b = HeapBuf(2)
    b[1] = 5
    return
