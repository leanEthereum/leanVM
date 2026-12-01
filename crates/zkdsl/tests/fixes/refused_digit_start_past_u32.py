# Refused (main's #931): an integer digit start past `u32` was read as a runtime field value, `2^32` as `GEN ** 32`,
# so the digits of `n >> 32`.
def main():
    d = StackBuf(2)
    hint_decompose_digits_exponent(d, GEN ** 5, 8, 2, 4, 4294967296)
    return
