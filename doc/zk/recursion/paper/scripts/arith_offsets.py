"""Section 37: the small-product offsets of memory.rs against wide.py (GAP 37.1).

memory.rs places, in every even group i >= 2, the four words X_c at offset 84c of P_i and A_i, and for each stride
s/4 in (1, 4, 16) and delta in (1, 2) a word at u = t - c*stride + ((c+delta) % 4)*stride. wide.py (and the argument of
Proposition 10.2) wants u in X_c's interval of size s = 4*stride, outside X_c's child of size stride, which is the
digit replacement p + (((p//b + j) % 4) - (p//b) % 4)*b. The two agree except at stride 1 for c = 2, 3, where the
digit of 84c at weight 1 is 0, not c.
Run: python3 -I arith_offsets.py
"""

bad = []
for c in range(4):
    t = 84 * c
    for stride in (1, 4, 16):
        for delta in (1, 2):
            proto = t - c * stride + ((c + delta) % 4) * stride
            wide = t + (((t // stride + delta) % 4) - (t // stride) % 4) * stride
            s = 4 * stride
            same = proto // s == t // s and proto // stride != t // stride
            assert wide // s == t // s and wide // stride != t // stride
            if not same:
                bad.append((c, s, delta, proto, wide))
for c, s, delta, proto, wide in bad:
    print(f"c={c} s={s} delta={delta}: memory.rs offset {proto} leaves the size-{s} interval of {84 * c}; wide.py {wide}")
assert bad == [(2, 4, 2, 166, 170), (3, 4, 1, 249, 253), (3, 4, 2, 250, 254)]
print("deviation confirmed: (s=4, c=2) has one partner word, (s=4, c=3) none")
