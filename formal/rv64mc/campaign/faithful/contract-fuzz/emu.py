# Minimal RV64IM emulator over the faithful image's ELF, for contract fuzzing. Standard library only.
import struct
M64 = (1 << 64) - 1
def sx(v, b):
    v &= (1 << b) - 1
    return v - (1 << b) if v >> (b - 1) else v
class Halt(Exception):
    pass
class Fault(Exception):
    pass
class Emu:
    def __init__(self, elf):
        d = open(elf, 'rb').read()
        self.base = {}
        phoff, = struct.unpack_from('<Q', d, 0x20)
        phentsz, phnum = struct.unpack_from('<HH', d, 0x36)
        self.segs = []
        for i in range(phnum):
            t, fl, off, va, pa, fsz, msz, al = struct.unpack_from('<IIQQQQQQ', d, phoff + i * phentsz)
            if t == 1:
                self.segs.append((va, msz, fl))
                for k in range(fsz):
                    self.base[va + k] = d[off + k]
        self.dec = {}
        self.reset()
    def reset(self):
        self.mem = {}
        self.x = [0] * 32
        self.written = set()
        self.read = set()
        self.steps = 0
    def rb(self, a):
        a &= M64
        v = self.mem.get(a)
        if v is None:
            v = self.base.get(a, 0)
        return v
    def load(self, a, n):
        self.read.add((a & M64) & ~7)
        v = 0
        for k in range(n):
            v |= self.rb(a + k) << (8 * k)
        return v
    def store(self, a, n, v, track=True):
        a &= M64
        if track:
            self.written.add(a & ~7)
            if 0x80000000 <= a < 0x80030000:
                raise Fault('store into code %x' % a)
        for k in range(n):
            self.mem[a + k] = (v >> (8 * k)) & 0xff
    def poke(self, a, v):
        self.store(a, 8, v, track=False)
    def peek(self, a):
        v = 0
        for k in range(8):
            v |= self.rb(a + k) << (8 * k)
        return v
    def run(self, pc, ret, limit=2000000):
        x = self.x
        x[1] = ret
        while True:
            if pc == ret:
                return 'ret'
            self.steps += 1
            if self.steps > limit:
                raise Fault('step limit')
            i = self.dec.get(pc)
            if i is None:
                if not (0x80000000 <= pc < 0x80030000):
                    raise Fault('pc %x' % pc)
                w = 0
                for k in range(4):
                    w |= self.base.get(pc + k, 0) << (8 * k)
                i = (w & 0x7f, (w >> 7) & 31, (w >> 12) & 7, (w >> 15) & 31, (w >> 20) & 31, w >> 25, w)
                self.dec[pc] = i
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
                r = self.load(ad, n)
                if f3 < 4: r = sx(r, 8 * n)
            elif op == 0x23:
                imm = sx(((w >> 25) << 5) | ((w >> 7) & 31), 12)
                ad = (a + imm) & M64
                n = 1 << f3
                if ad % n: raise Fault('unaligned store %x at %x' % (ad, pc))
                self.store(ad, n, b)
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
