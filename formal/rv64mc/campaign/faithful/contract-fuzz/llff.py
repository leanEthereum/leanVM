# Port of formal/rv64mc/Rv64mc/Heap/Llff.lean, definition by definition. Holes are (addr, size) tuples.
MIN = 16
def align_up(x, a): return (x + a - 1) // a * a
def align_size(s): return align_up(max(s, MIN), 8)
def split_hole(h, size, align):
    addr, hs = h
    if hs < size: return None
    if addr % align == 0:
        front = []; aligned = addr
    else:
        aligned = align_up(addr + MIN, align); front = [(addr, aligned - addr)]
    stop = addr + hs
    if stop < aligned + size: return None
    if stop - (aligned + size) == 0: return (aligned, front)
    if align_up(aligned + size, 8) + MIN <= stop:
        return (aligned, front + [(align_up(aligned + size, 8), stop - (aligned + size))])
    return None
def first_fit(hs, size, align):
    for i, h in enumerate(hs):
        r = split_hole(h, size, align)
        if r is not None:
            return (r[0], hs[:i] + r[1] + hs[i + 1:])
    return None
def allocate(holes, size, align):
    r = first_fit(holes, align_size(size), align)
    return None if r is None else (r[0], align_size(size), r[1])
def cm_bottom(h, bottom):
    return (bottom, h[1] + (h[0] - bottom)) if h[0] < bottom + MIN else h
def cm_top(h, top):
    stop = h[0] + h[1]
    return (h[0], h[1] + (top - stop)) if stop < top and top < align_up(stop, 8) + MIN else h
def merge_next(top, n, h, rest):
    if n == 0: return [h] + rest
    if not rest: return [cm_top(h, top)]
    nx = rest[0]
    if h[0] + h[1] == nx[0]: return merge_next(top, n - 1, (h[0], h[1] + nx[1]), rest[1:])
    return [h] + merge_next(top, n - 1, nx, rest[1:])
def insert_walk(top, node, c, rest):
    if not rest:
        return merge_next(top, 2, c, [node]) if c[0] + c[1] <= node[0] else None
    nx = rest[0]
    if node[0] < nx[0]:
        if node[0] + node[1] <= nx[0] and c[0] + c[1] <= node[0]:
            return merge_next(top, 2, c, [node] + rest)
        return None
    r = insert_walk(top, node, nx, rest[1:])
    return None if r is None else [c] + r
def deallocate(holes, bottom, top, addr, size):
    node = (addr, size)
    if not holes: return [cm_top(cm_bottom(node, bottom), top)]
    f = holes[0]
    if addr < f[0]:
        if addr + size <= f[0]: return merge_next(top, 1, cm_bottom(node, bottom), holes)
        return None
    return insert_walk(top, node, f, holes[1:])
# LHeap = (holes, used); bottom and top fixed by the caller
def galloc(h, size, align):
    r = allocate(h[0], size, align)
    return None if r is None else (r[0], (r[2], h[1] + r[1]))
def gdealloc(h, bottom, top, addr, size):
    l = deallocate(h[0], bottom, top, addr, align_size(size))
    return None if l is None else (l, h[1] - align_size(size))
def grealloc(h, bottom, top, addr, old, align, new):
    r = galloc(h, new, align)
    if r is None: return None
    h2 = gdealloc(r[1], bottom, top, addr, old)
    return None if h2 is None else (r[0], h2)
def grow_step(h, bottom, top, cap, ptr, newcap, align, sz):
    return galloc(h, sz * newcap, align) if cap == 0 else grealloc(h, bottom, top, ptr, sz * cap, align, sz * newcap)
