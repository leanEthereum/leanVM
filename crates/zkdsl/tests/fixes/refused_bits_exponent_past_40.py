# Refused (main's #932): `hint_decompose_bits_exponent` writes at most 40 bits.
def main():
    bits = StackBuf(41)
    hint_decompose_bits_exponent(bits, GEN ** 5, 41)
    return
