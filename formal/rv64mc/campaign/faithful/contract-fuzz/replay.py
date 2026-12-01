import sys
sys.path.insert(0, sys.argv[2])
import llff
n = 0; bad = 0
h = None; top = 0
for line in open(sys.argv[1]):
    t = line.split()
    if t[0] == 'i':
        s = int(t[1]) // 8 * 8; h = ([(0, s)], 0); top = s
    elif t[0] == 'a':
        r = llff.galloc(h, int(t[1]), int(t[2]))
        if t[3] == 'F':
            ok = r is None and h[1] == int(t[4])
        else:
            ok = r is not None and r[0] == int(t[3]) and r[1][1] == int(t[4])
            if r is not None: h = r[1]
        bad += not ok
    else:
        r = llff.gdealloc(h, 0, top, int(t[1]), int(t[2]))
        ok = r is not None and r[1] == int(t[3])
        if r is not None: h = r
        bad += not ok
    n += 1
print(n, 'lines', bad, 'mismatches')
