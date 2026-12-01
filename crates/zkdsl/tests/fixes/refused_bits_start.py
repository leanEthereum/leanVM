# Refused (main's #932): `hint_decompose_bits` takes no start argument.
def main():
    bits = StackBuf(8)
    hint_decompose_bits(bits, 5, 8, 4)
    return
