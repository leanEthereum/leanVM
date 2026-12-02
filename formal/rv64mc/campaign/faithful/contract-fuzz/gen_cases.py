# Random non-canonical hole lists (HolesOk only) with a free or an allocation; prints the case and the Python
# model's answer.
import sys, random
sys.path.insert(0, sys.argv[1])
import llff
rng = random.Random(int(sys.argv[3])); N = int(sys.argv[2])
BOT, TOP = 0x20000000, 0x78000000
cin = open(sys.argv[4], 'w'); cout = open(sys.argv[5], 'w')
def fmt(hs): return ' '.join('%d %d' % h for h in hs)
for _ in range(N):
    hs = []
    for _ in range(rng.randrange(0, 7)):
        a = rng.choice([BOT, BOT, TOP - 512, 0x40000000]) + 8 * rng.randrange(0, 64); s = 8 * rng.randrange(2, 9)
        if a + s <= TOP and all(a + s <= b or b + t <= a for b, t in hs): hs.append((a, s))
    if rng.random() < 0.7: hs.sort()
    else: rng.shuffle(hs)
    if rng.random() < 0.6:
        if rng.random() < 0.8: p = rng.choice([BOT, BOT, TOP - 512, 0x40000000]) + 8 * rng.randrange(0, 64)
        else: p = BOT + 8 * rng.randrange(0, 4)
        s = llff.align_size(rng.choice([0, 1, 8, 16, 17, 24, 32, 40, 64]))
        # every free, the one at bottom + 8 and overlapping ones included: the two models must agree everywhere
        cin.write('d %d %d %s\n' % (p, s, fmt(hs)))
        r = llff.deallocate(hs, BOT, TOP, p, s)
        cout.write('none\n' if r is None else fmt(r) + '\n')
    else:
        s = llff.align_size(rng.choice([0, 8, 16, 17, 24, 32, 40, 48, 64, 2 ** 31]))
        al = rng.choice([1, 2, 4, 8, 16, 64])
        cin.write('a %d %d %s\n' % (s, al, fmt(hs)))
        r = llff.first_fit(hs, s, al)
        cout.write('none\n' if r is None else '%d %s\n' % (r[0], fmt(r[1])))
