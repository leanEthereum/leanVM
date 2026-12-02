# `emu.Emu` with paged memory (bytearrays of 4 KiB) and hooks on program counters, for runs of millions of
# instructions over megabytes (`bytecode_new.py`). The instruction semantics are `emu.Emu.run`'s, copied; a hook
# `hooks[pc](emu)` runs before the instruction at `pc`. With `windows` set (default off, so that `bytecode_new.py` and
# `fuzz.py` reproduce), a load or store not wholly inside one of the end statement's windows (`inWindow`:
# `0x10000000..0x78000000`, `0xa0000000..0xc0000000`) faults, as `EndStatement.lean`'s `memOk` stops the machine; a
# load from code is outside both. `code_lo`, `code_hi` bound the code (default the legacy `0x80000000..0x80030000`).
# Standard library only.
import emu
from emu import M64, sx, Halt, Fault

PG = 12
PS = 1 << PG


class FastEmu(emu.Emu):
    def __init__(self, elf):
        super().__init__(elf)
        self.basepages = {}
        for a, v in self.base.items():
            pg = self.basepages.get(a >> PG)
            if pg is None:
                pg = self.basepages[a >> PG] = bytearray(PS)
            pg[a & (PS - 1)] = v
        self.hooks = {}
        self.windows = False
        self.code_lo, self.code_hi = 0x80000000, 0x80030000

    def reset(self):
        self.pages = {}
        self.x = [0] * 32
        self.written = set()
        self.read = set()
        self.steps = 0

    def page(self, p):
        pg = self.pages.get(p)
        if pg is None:
            b = self.basepages.get(p)
            pg = self.pages[p] = bytearray(b) if b is not None else bytearray(PS)
        return pg

    def rb(self, a):
        a &= M64
        return self.page(a >> PG)[a & (PS - 1)]

    def load(self, a, n):
        a &= M64
        o = a & (PS - 1)
        if o + n <= PS:
            return int.from_bytes(self.page(a >> PG)[o:o + n], 'little')
        return sum(self.rb(a + k) << (8 * k) for k in range(n))

    def store(self, a, n, v, track=True):
        a &= M64
        if track:
            self.written.add(a & ~7)
            if self.code_lo <= a < self.code_hi:
                raise Fault('store into code %x' % a)
        o = a & (PS - 1)
        v &= (1 << (8 * n)) - 1
        if o + n <= PS:
            self.page(a >> PG)[o:o + n] = v.to_bytes(n, 'little')
        else:
            for k in range(n):
                self.page((a + k) >> PG)[(a + k) & (PS - 1)] = (v >> (8 * k)) & 0xff

    def poke(self, a, v):
        self.store(a, 8, v, track=False)

    def peek(self, a):
        return self.load(a, 8)

    def put_bytes(self, a, bs):
        for k in range(0, len(bs)):
            self.page((a + k) >> PG)[(a + k) & (PS - 1)] = bs[k]

    def get_bytes(self, a, n):
        return bytes(self.rb(a + k) for k in range(n))

    def run(self, pc, ret, limit=2000000):
        x = self.x
        x[1] = ret
        hooks = self.hooks
        dec = self.dec
        windows, clo, chi = self.windows, self.code_lo, self.code_hi
        load = self.load
        store = self.store
        while True:
            if pc == ret:
                return 'ret'
            if pc in hooks:
                hooks[pc](self)
            self.steps += 1
            if self.steps > limit:
                raise Fault('step limit')
            i = dec.get(pc)
            if i is None:
                if not (clo <= pc < chi):
                    raise Fault('pc %x' % pc)
                w = 0
                for k in range(4):
                    w |= self.base.get(pc + k, 0) << (8 * k)
                i = (w & 0x7f, (w >> 7) & 31, (w >> 12) & 7, (w >> 15) & 31, (w >> 20) & 31, w >> 25, w)
                dec[pc] = i
            op, rd, f3, rs1, rs2, f7, w = i
            npc = pc + 4
            a = x[rs1]; b = x[rs2]
            if op == 0x13:
                imm = sx(w >> 20, 12)
                if f3 == 0: r = a + imm
                elif f3 == 1: r = a << ((w >> 20) & 63)
                elif f3 == 2: r = int(sx(a, 64) < imm)
                elif f3 == 3: r = int(a < (imm & M64))
                elif f3 == 4: r = a ^ imm
                elif f3 == 5:
                    sh = (w >> 20) & 63
                    r = (sx(a, 64) >> sh) if (w >> 30) & 1 else (a >> sh)
                elif f3 == 6: r = a | imm
                else: r = a & imm
            elif op == 0x33:
                if f7 == 1:
                    sa, sb = sx(a, 64), sx(b, 64)
                    if f3 == 0: r = a * b
                    elif f3 == 1: r = (sa * sb) >> 64
                    elif f3 == 2: r = (sa * b) >> 64
                    elif f3 == 3: r = (a * b) >> 64
                    elif f3 == 4:
                        q = abs(sa) // abs(sb) if b else 0
                        r = -1 if b == 0 else (-q if (sa < 0) != (sb < 0) else q)
                    elif f3 == 5: r = M64 if b == 0 else a // b
                    elif f3 == 6: r = sa if b == 0 else (abs(sa) % abs(sb)) * (-1 if sa < 0 else 1)
                    else: r = a if b == 0 else a % b
                else:
                    if f3 == 0: r = a - b if f7 == 0x20 else a + b
                    elif f3 == 1: r = a << (b & 63)
                    elif f3 == 2: r = int(sx(a, 64) < sx(b, 64))
                    elif f3 == 3: r = int(a < b)
                    elif f3 == 4: r = a ^ b
                    elif f3 == 5: r = (sx(a, 64) >> (b & 63)) if f7 == 0x20 else (a >> (b & 63))
                    elif f3 == 6: r = a | b
                    else: r = a & b
            elif op == 0x03:
                ad = (a + sx(w >> 20, 12)) & M64
                n = 1 << (f3 & 3)
                if ad % n: raise Fault('unaligned load %x at %x' % (ad, pc))
                if windows and not ((0x10000000 <= ad and ad + n <= 0x78000000) or
                                    (0xa0000000 <= ad and ad + n <= 0xc0000000)):
                    raise Fault('load outside the windows %x at %x' % (ad, pc))
                r = load(ad, n)
                if f3 < 4: r = sx(r, 8 * n)
            elif op == 0x23:
                imm = sx(((w >> 25) << 5) | ((w >> 7) & 31), 12)
                ad = (a + imm) & M64
                n = 1 << f3
                if ad % n: raise Fault('unaligned store %x at %x' % (ad, pc))
                if windows and not ((0x10000000 <= ad and ad + n <= 0x78000000) or
                                    (0xa0000000 <= ad and ad + n <= 0xc0000000)):
                    raise Fault('store outside the windows %x at %x' % (ad, pc))
                store(ad, n, b)
                pc = npc; continue
            elif op == 0x63:
                imm = sx(((w >> 31) << 12) | (((w >> 7) & 1) << 11) | (((w >> 25) & 63) << 5)
                         | (((w >> 8) & 15) << 1), 13)
                if f3 == 0: t = a == b
                elif f3 == 1: t = a != b
                elif f3 == 4: t = sx(a, 64) < sx(b, 64)
                elif f3 == 5: t = sx(a, 64) >= sx(b, 64)
                elif f3 == 6: t = a < b
                else: t = a >= b
                pc = (pc + imm) if t else npc; continue
            elif op == 0x6f:
                imm = sx(((w >> 31) << 20) | (((w >> 12) & 255) << 12) | (((w >> 20) & 1) << 11)
                         | (((w >> 21) & 1023) << 1), 21)
                r = npc; npc = pc + imm
            elif op == 0x67:
                r = npc; npc = (a + sx(w >> 20, 12)) & ~1 & M64
            elif op == 0x37:
                r = sx(w & 0xfffff000, 32)
            elif op == 0x17:
                r = pc + sx(w & 0xfffff000, 32)
            elif op == 0x1b:
                imm = sx(w >> 20, 12)
                if f3 == 0: r = sx(a + imm, 32)
                elif f3 == 1: r = sx(a << ((w >> 20) & 31), 32)
                else:
                    sh = (w >> 20) & 31
                    r = (sx(a, 32) >> sh) if (w >> 30) & 1 else sx((a & 0xffffffff) >> sh, 32)
            elif op == 0x3b:
                if f7 == 1:
                    sa, sb = sx(a, 32), sx(b, 32); ua, ub = a & 0xffffffff, b & 0xffffffff
                    if f3 == 0: r = sx(a * b, 32)
                    elif f3 == 4:
                        r = -1 if sb == 0 else sx(int(abs(sa) // abs(sb)) * (-1 if (sa < 0) != (sb < 0) else 1), 32)
                    elif f3 == 5: r = -1 if ub == 0 else sx(ua // ub, 32)
                    elif f3 == 6: r = sa if sb == 0 else (abs(sa) % abs(sb)) * (-1 if sa < 0 else 1)
                    else: r = sx(ua, 32) if ub == 0 else sx(ua % ub, 32)
                else:
                    if f3 == 0: r = sx(a - b, 32) if f7 == 0x20 else sx(a + b, 32)
                    elif f3 == 1: r = sx(a << (b & 31), 32)
                    else: r = (sx(a, 32) >> (b & 31)) if f7 == 0x20 else sx((a & 0xffffffff) >> (b & 31), 32)
            elif op == 0x73:
                if w == 0x73:
                    raise Halt()
                raise Fault('system %x' % w)
            else:
                raise Fault('opcode %x at %x' % (op, pc))
            if rd: x[rd] = r & M64
            pc = npc
