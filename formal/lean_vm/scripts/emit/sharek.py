"""The sharing companion (`Emit/ShareK.lean`'s `ShareK.hooks`) of a function's walk, for its windows (`win.py`).

`companions` follows `ShareK.hooks` on the core IR, the cells and the emitter's site forms, and gives the companion
`(vn, pend, lk)` after each top-level statement: the windows' equations name it (`Emit.WinEqCS`). Its verdict is not
followed: a window whose checks fail fails the kernel's check of its equation, as a wrong companion does. Nothing here
is trusted."""

M64 = (1 << 64) - 1


def bit_t(s, i):
    """`ShareW.bitT`."""
    return (s >> (i + 64)) & 1


def set_t(s, i):
    """`ShareW.setT`."""
    return ((s >> 64) << 64) | (1 << (i + 64)) | (i & M64)


def hint_vals(h):
    """`Core.Hint.vals`."""
    d = lambda x: list(x[1]) if x[0] == 'stack' else [x[1]]
    k = h[0]
    if k == 'witness':
        return d(h[2])
    if k in ('bits', 'bitsExp', 'windowsExp'):
        return [h[1]] + d(h[-1])
    if k == 'digitsExp':
        return [h[1]] + ([h[6]] if h[6] is not None else []) + d(h[7])
    if k == 'limbs':
        return [h[1]] + list(h[2])
    if k == 'log2Ceil':
        return d(h[1]) + [h[4]]
    if k == 'inverse':
        return [h[1], h[2]]
    if k == 'alloc':
        return [h[1]]
    if k == 'allocDyn':
        return [h[1], h[2]]
    if k == 'keccakFree':
        return []
    raise ValueError(k)


def atom_vals(a):
    """The values `ShareK.atomS` names, in its order."""
    k = a[0]
    if k == 'const':
        return [a[1]]
    if k in ('add', 'mul', 'assertNe'):
        return [a[1], a[2], a[3]]
    if k in ('copy', 'load', 'assertEq', 'assertInK'):
        return [a[1], a[2]]
    if k == 'rangeCheck':
        return [a[1], a[2], a[5]]
    if k == 'keccak':
        return list(a[1]) + [a[2]] + list(a[3])
    if k == 'frameAddr':
        return [a[1]] + list(a[2])
    if k == 'hint':
        return hint_vals(a[1])
    if k == 'touch':
        return [a[2]]
    raise ValueError(k)


def stmt_vals(t):
    """The values `ShareK.stmtS` names, or a branch's selector."""
    k = t[0]
    if k == 'a':
        return atom_vals(t[1])
    if k == 'call':
        return list(t[2]) + list(t[3])
    if k == 'callIf':
        return [t[1]] + list(t[3])
    if k == 'dispatch':
        return [t[1]] + list(t[3]) + list(t[4])
    if k == 'ret':
        return list(t[1])
    raise ValueError(k)


def companions(body, params, locs, sites, stat, lkc):
    """The sharing companion `(vn, pend, lk)` at the entry and after each top-level statement of `body`, `sites` the
    emitter's in pre-order, `stat` the plumbing's fixed cells, `lkc` the loads' cells to file (`ShareK.SQ.lkc`)."""
    cl = lambda v: locs[v] if 0 <= v < len(locs) else 0
    it = iter(sites)

    def nm(u, c):
        vn, pend, lk = c
        if bit_t(vn, u):
            return c
        cu = cl(u)
        if cu < 2 or bit_t(pend, cu):
            return (set_t(vn, u), pend, lk)
        return (set_t(vn, u), set_t(pend, cu), lk)

    def nml(us, c):
        for u in us:
            c = nm(u, c)
        return c

    def stmt(t, c):
        s = next(it)
        k = t[0]
        if k == 'ite':
            c2 = nm(t[1], c)
            ca = block(t[2], c2)
            if not t[3]:
                return (c2[0] & ca[0], c2[1] | ca[1], c2[2])
            cb = block(t[3], c2)
            return (ca[0] & cb[0], ca[1] | cb[1], c2[2])
        if k == 'match':
            c0 = nm(t[1], c)
            r, top = c0, True
            for a in t[2]:
                ca = block(a, c0)
                r = (ca[0] if top else r[0] & ca[0], r[1] | ca[1], c0[2])
                top = False
            return (r[0], r[1], c[2])
        c = nml(stmt_vals(t), c)
        if k == 'a' and t[1][0] == 'load':
            _, d, p, off = t[1]
            cd, cp = cl(d), cl(p)
            if (lkc >> cd) & 1 and s['form'] != 1 and cd >= 2 and cp >= 2 and cd + 1 < 1048576:
                lk = dict(c[2])
                lk[cd] = [(cp, off)] + lk.get(cd, [])
                c = (c[0], c[1], lk)
        return c

    def block(ss, c):
        for t in ss:
            c = stmt(t, c)
        return c

    stat_k = 0
    for cell, pc in stat:
        if pc[0] == 'k':
            stat_k |= 1 << cell
    c = nml(params, (0, stat_k << 64, {}))
    out = [c]
    for t in body:
        c = stmt(t, c)
        out.append(c)
    return out
