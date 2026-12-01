# Refused (main's #932): `hint_log2_ceil` reads at most 128 bits.
def main():
    bits = HeapBuf(GEN ** 129)
    g_mu = hint_log2_ceil(bits, 129, 0)
    p = 1
    p[1] = g_mu
    return
