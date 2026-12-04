# The capture fuzzer (`waves.md` 2.1, `WFcommon.md` 5): runs the faithful image from `_start` on whole guest inputs
# under `emu_fast.FastEmu`, with a shadow `llff.py` heap, hooks the entry and return of every function of
# `Rv64mc/GenF/index.tsv`, and checks contracts (`contracts/`) at every dynamic call, or (census) records each
# function's observed heap shape, peak, drift and frame anomalies. Standard library only.
#
#   python3 -I capture.py [options] WORDS...
#
#   --mode census|contracts   default contracts
#   --contracts a,b           keys of `CONTRACTS` (default keccak, memcpy, memset, emul; also clone, main-stop, and
#                             the negative control probe-main-nostop)
#   --flips N --seed S        add N variants of each input, each with one random bit of a stream word flipped
#   --jobs J                  inputs in parallel (default 1)
#   --mutate NAME             a deliberate mutation, a negative control: in `contracts/` keccak-out-heap,
#                             keccak-post-off1, memcpy-post-off1, memset-out-short, emul-swap, model-perturb,
#                             clone-shape-none, clone-D-low, clone-P-low; here `MUTATIONS`
#   --model                   check the contracts that have a Model route against Lean, once per batch
#   --model-dir DIR           the Model route's Lean files (default ./capture-lean under the working directory)
#   --no-windows              do not fault outside the statement's windows (`emu_fast.FastEmu.windows`)
#   --cut NAME                a cut predicate (`CUTS`; `main-new` is the example)
#   --waves PATH              waves.md for the census's comparison (default ../waves.md)
#   --elf PATH                default ../../../out/genF.elf
#   --cover MOD,MOD           record the instructions of these modules each run executes, and list the labels (the
#                             instruction's index in the module) no run executes
#
# The input is loaded as the end statement's `Loaded` says: the words at `0x10000000`, their count in `a0`, the pc
# at `_start` (which sets `sp`), every other register and word zero. The emulator faults, as the statement's machine
# stops, on a load or store outside the windows. The image's facts are read, not written here: the allocator's and
# `halt`'s entries and every function's from `Rv64mc/GenF/index.tsv`, each function's stack need from
# `Rv64mc/GenF/Needs.lean`, the static `ALLOCATOR` and the code segment from the ELF.
#
# At each contract call: the convention's half of `HoldsTH`'s `Pre` (`sp % 16 = 0`, `stackLimit + need <= sp`),
# then the contract's `Pre` (a failure means the contract is vacuous there; a contract marked `expected_vacuous` has
# its `Pre` failures reported apart). On return: the ABI registers, the frame, the post, the heap post by shape. A
# call in flight when the machine halts is checked against the stop: a failure if the contract has `stops = False`,
# else `con.stop`; a fault or a return with the wrong `sp` fails every call in flight. The exit status is 1 on any
# failure that is not an expected `Pre` failure.
#
# Per call, from the shadow heap: the blocks in use at entry (allocated before the call and not yet freed), `tau`
# (`HoleList.hi`), the peak top during the call, the blocks it frees that were in use at entry, and the blocks it
# returns (allocated during the call and in use on return). The shadow follows every `allocate_first_fit` and
# `deallocate` with `llff.py` and is compared with the hole list in memory after each, and `used` before each.
#
# A write is a doubleword. A call's frame: for shape `none` (`StackW`) its stack below the entry `sp` and `Out`;
# for a heap shape (`HeapW`, `MayWriteH`) also the allocator's static and the heap outside the blocks in use at
# entry that it does not own. The census reports, per function, every
# write into a block in use at entry that the call does not free (with the argument register that points at or into
# the block, `aN`, or at a word that does, `*aN+off`: an `&mut` argument or an `Out`), every write into the caller's
# stack (above the entry `sp`: an `Out`, by the argument register nearest below it), and every other write outside
# the frame.
import sys, os, time, random, bisect, struct, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import emu, emu_fast, llff, bcmodel, census_map, model_route
from llff import align_size
from contracts.common import BOT, TOP, ALLOC, ALLOC_SIZE, STACKLIM, STACKTOP, STATIC, INPUT, MUT, CHARGES
from contracts import t, mem, hash as chash, field, runtime, main as cmain, k1, k3, whir, whir2, layout, walk

ROOT = os.path.normpath(os.path.join(HERE, '../../..'))
ABI = (8, 9) + tuple(range(18, 28))
MOD_AFF = 'LinkedListAllocator.Hole.HoleList.AllocateFirstFit'
MOD_DEALLOC = 'LinkedListAllocator.Hole.HoleList.Deallocate'
MOD_HALT = 'VerifierRv64.Halt'
MOD_START = 'Start'
CONTRACTS = {'keccak': [chash.KeccakH()], 'memcpy': [mem.MemcpyGH()], 'memset': [mem.MemsetH(), mem.MemsetGH()],
             'emul': [field.EMulC()], 'clone': [runtime.CloneEC()], 'main-stop': [cmain.MainStopC()],
             'probe-main-nostop': [cmain.MainNoStopProbe()], 'l1': layout.ALL}
CONTRACTS.update(t.CONTRACTS)
CONTRACTS.update(k1.CONTRACTS)
CONTRACTS.update(k3.CONTRACTS)
CONTRACTS['whir'] = whir.ALL
BOUND = False  # `--bound`: the bound-carrying twin, through `BOUND_HOOK` (wave B2's `contracts/bus_b2.TsBound`)
BOUND_HOOK = None
CONTRACTS.update(whir2.CONTRACTS)
CONTRACTS.update(walk.CONTRACTS)
CONTRACTS.update(cmain.CONTRACTS)
DEFAULT_CONTRACTS = ['keccak', 'memcpy', 'memset', 'emul']
# The negative controls implemented here (the contract modules have their own, `contracts/`):
MUTATIONS = {
    'abi-clobber': 'a contract call returns with s1 changed (restored after the check): the ABI check',
    'frame-inject': 'a write into a heap hole and the allocator static at a contract call\'s entry: the frame',
    'shadow-skew': 'the shadow allocator asks one doubleword more at the tenth allocation: the shadow heap',
    'ret-sp': 'a contract call\'s recorded entry sp is off by 16: a return with the wrong sp',
    'conv-need': 'every contract\'s stack need is raised by 0x10000000: the convention check',
    'window-store': 'the first memcpy call\'s destination moved to the heap\'s last doubleword: the windows',
}
MUTATIONS.update(walk.MUTATIONS)
QUIET = {'WalkProbe'}  # contracts whose call sites are not listed (a recording probe)


def funcs():
    fs = []
    for line in open(os.path.join(ROOT, 'Rv64mc/GenF/index.tsv')).read().splitlines()[1:]:
        mod, i, addr, n = line.split('\t')[:4]
        fs.append((mod, int(addr, 16), int(n)))
    return fs


def needs():
    """Each module's stack need, from `Rv64mc/GenF/Needs.lean` (`def <Module> : Nat := <need>`)."""
    import re
    out = {}
    for line in open(os.path.join(ROOT, 'Rv64mc/GenF/Needs.lean')):
        m = re.match(r'def (\S+) : Nat := (\d+)', line)
        if m:
            out[m.group(1)] = int(m.group(2))
    return out


def elf_symbols(path):
    """`{name: (value, size)}` of the ELF's symbol table."""
    d = open(path, 'rb').read()
    shoff, = struct.unpack_from('<Q', d, 0x28)
    shentsize, shnum = struct.unpack_from('<HH', d, 0x3a)
    sh = [struct.unpack_from('<IIQQQQIIQQ', d, shoff + i * shentsize) for i in range(shnum)]
    out = {}
    for name, typ, fl, addr, off, size, link, info, al, entsize in sh:
        if typ != 2:
            continue
        stro = sh[link][4]
        for k in range(size // 24):
            st_name, st_info, st_other, st_shndx, val, sz = struct.unpack_from('<IBBHQQ', d, off + 24 * k)
            e = d.index(b'\0', stro + st_name)
            out[d[stro + st_name:e].decode()] = (val, sz)
    return out


# ---- cut predicates: `(module, pc, pred)`, `pred(cap)` None or a failure, run when `pc` is reached in `module` ----
def cut_main_new(cap):
    """`NewPre` at `main`'s `Bytecode::new` call site: the words at `INPUT + 8`, their count the first input word,
    the result slot `sp + 0xe8` (8-aligned, in the stack), `sp` 16-aligned, the heap empty and canonical."""
    x, e = cap.x, cap
    if x[11] != INPUT + 8 or x[12] != e.peek(INPUT):
        return 'words %x count %d' % (x[11], x[12])
    if x[10] != x[2] + 0xe8 or x[10] % 8 or x[2] % 16 or not STACKLIM <= x[2] < x[10] + 64 <= STACKTOP:
        return 'slot %x sp %x' % (x[10], x[2])
    if cap.live or cap.holes != [(BOT, TOP - BOT)] or cap.mem_holes() != cap.holes or e.peek(cap.alloc) != 0:
        return 'heap not empty'
    return None


CUTS = {'main-new': ('Main', 0x8002b880, cut_main_new)}
CUTS.update(k1.CUTS)
CUTS.update(whir2.CUTS)
CUTS.update(k3.CUTS)
CUTS.update(t.CUTS)


class Frame:
    __slots__ = ('fi', 'ra', 'sp', 'regs', 'seq0', 'tau', 'peak', 'nalloc', 'nfree', 'freed', 'heapw', 'stackw',
                 'other', 'cons', 'aux', 'step0', 'charge', 'bst', 'bch')


class Call:
    """What a contract reads of a call (`contracts/common.py`)."""

    def __init__(self, cap, f, con):
        self.cap, self.emu, self.f, self.con = cap, cap, f, con
        self.regs, self.sp, self.tau = f.regs, f.sp, f.tau
        self.data = None
        self.pre_fail = None
        self.conv_fail = None
        self.bad = []

    def region(self, p, n):
        return self.cap.region(p, n, self.sp)


class Cap(emu_fast.FastEmu):
    bound = None  # the bound-carrying twin's state, a dict once switched on (`contracts.common.bound_cut`)
    curcut = None

    def __init__(self, elf, fs, cons, census, cuts, windows=True, cover=()):
        super().__init__(elf)
        self.fs = fs
        self.mods = [m for m, _, _ in fs]
        self.entry_fi = {a: i for i, (_, a, _) in enumerate(fs)}
        self.addrs = [a for _, a, _ in fs]
        self.fi_aff, self.fi_dealloc, self.fi_halt = (self.mods.index(m) for m in (MOD_AFF, MOD_DEALLOC, MOD_HALT))
        self.start = fs[self.mods.index(MOD_START)][1]
        nd = needs()
        self.need = [nd.get(m) for m in self.mods]
        syms = [(n, v) for n, v in elf_symbols(elf).items() if 'ALLOCATOR' in n]
        if len(syms) != 1:
            raise SystemExit('capture: expected one ALLOCATOR symbol, found %s' % syms)
        self.alloc, self.alloc_size = syms[0][1]
        if (self.alloc, self.alloc_size) != (ALLOC, ALLOC_SIZE):
            raise SystemExit('capture: ALLOCATOR at %x+%d, contracts/common.py (`AllocEnv.image`) says %x+%d' % (
                self.alloc, self.alloc_size, ALLOC, ALLOC_SIZE))
        self.selfp = self.alloc + 8
        code = [(va, msz) for va, msz, fl in self.segs if fl & 1]
        self.code_lo, self.code_hi = code[0][0], code[0][0] + code[0][1]
        self.windows = windows
        self.cons = {}
        for c in cons:
            for m in c.modules:
                self.cons.setdefault(self.mods.index(m), []).append(c)
        self.census = census
        self.cuts = {}
        for name in cuts:
            m, pc, pred = CUTS[name]
            self.cuts.setdefault(pc, []).append((name, self.mods.index(m), pred))
        self.ret_pcs = set()
        self.hooks = {}
        for pc in list(self.entry_fi) + list(self.cuts):
            self.hooks[pc] = self.make_hook(pc)
        self.covered = set()
        for m in cover:
            _, base, n = fs[self.mods.index(m)]
            for pc in range(base, base + 4 * n, 4):
                self.hooks[pc] = self.cover_hook(pc, self.hooks.get(pc) or self.make_hook(pc))

    def cover_hook(self, pc, h):
        cov = self.covered

        def g(e):
            cov.add(pc)
            h(e)
        return g

    # ---- the input ----
    def load_input(self, words):
        self.reset()
        self.put_bytes(INPUT, struct.pack('<%dQ' % len(words), *words))
        self.x[10] = len(words)
        self.stack, self.cframes = [], []
        self.wlo, self.whi = 0, 1 << 64
        self.holes = [(BOT, TOP - BOT)]
        self.live, self.order, self.starts = {}, {}, []
        self.used, self.seq = 0, 0
        self.hi = bcmodel.hi(self.holes, TOP)
        self.st = collections.Counter()      # counts
        self.errs = []                        # shadow and ABI errors
        self.cen = {}                         # census, per module
        self.cres = {}                        # contracts, per name
        self.cutres = collections.Counter()
        self.cutfail = []
        self.halt_stack = None
        self.model = {}
        self.inflight = collections.Counter()  # census: calls in flight at the stop, per module
        self.injected = 0

    # ---- memory ----
    def store(self, a, n, v, track=True):
        if track and not (self.wlo <= a < self.whi):
            if self.code_lo <= a < self.code_hi:
                raise emu.Fault('store into code %x' % a)
            self.on_write(a & ~7)
        o = a & 4095
        v &= (1 << (8 * n)) - 1
        if o + n <= 4096:
            self.page(a >> 12)[o:o + n] = v.to_bytes(n, 'little')
        else:
            for k in range(n):
                self.page((a + k) >> 12)[(a + k) & 4095] = (v >> (8 * k)) & 0xff

    def mem_holes(self):
        hs = []
        p = self.peek(self.selfp + 8)
        while p:
            hs.append((p, self.peek(p)))
            p = self.peek(p + 8)
            if len(hs) > 1000000:
                return None
        return hs

    def block_at(self, a):
        i = bisect.bisect_right(self.starts, a) - 1
        if i >= 0:
            b = self.starts[i]
            s, q = self.live[b]
            if a < b + s:
                return b, s, q
        return None

    def region(self, p, n, sp):
        if n == 0:
            return 'n=0'
        if STACKLIM <= p < STACKTOP:
            return 'caller stack' if p >= sp else 'callee stack'
        if BOT <= p < TOP:
            b = self.block_at(p)
            if b is None:
                return 'heap hole'
            return 'heap block' if p + n <= b[0] + b[1] else 'heap block (overrun)'
        if self.alloc <= p < self.alloc + self.alloc_size:
            return 'allocator static'
        if STATIC <= p < STACKLIM:
            return 'static'
        if INPUT <= p < BOT:
            return 'input'
        return 'other'

    def on_write(self, a):
        st = self.stack
        if not st:
            return
        b = None
        if STACKLIM <= a < STACKTOP:
            for f in reversed(st):
                if f.sp > a:
                    break
                if f.stackw is None:
                    f.stackw = set()
                f.stackw.add(a)
        elif self.alloc <= a < self.alloc + self.alloc_size:
            pass
        elif BOT <= a < TOP:
            b = self.block_at(a)
            if b is None:
                f = st[-1]
                if f.fi != self.fi_aff and f.fi != self.fi_dealloc:
                    self.note_other(f, 'heap hole')
            else:
                addr, s, q = b
                for f in reversed(st):
                    if f.seq0 <= q:
                        break
                    if f.heapw is None:
                        f.heapw = {}
                    if addr not in f.heapw:
                        f.heapw[addr] = a
        else:
            kind = 'static' if STATIC <= a < STACKLIM else 'input' if INPUT <= a < BOT else 'other'
            for f in st:
                self.note_other(f, kind)
        for f in self.cframes:
            for c in f.cons:
                if c.pre_fail is None and not self.may_write(f, c, a, b):
                    c.bad.append(a)

    def note_other(self, f, kind):
        if f.other is None:
            f.other = collections.Counter()
        f.other[kind] += 1

    def may_write(self, f, c, a, b):
        """The contract's write set: `StackW` (its stack below the entry `sp`, `Out`) for shape `none`, `HeapW`
        (`MayWriteH`: also the allocator's static and the heap outside the blocks in use at entry it does not own)
        for a heap shape."""
        if STACKLIM <= a < f.sp:
            return True
        if c.con.shape != 'none':
            if self.alloc <= a < self.alloc + self.alloc_size:
                return True
            if BOT <= a < TOP and (b is None or b[2] >= f.seq0 or (b[0], b[1]) in c.con.own(c)):
                return True
        return c.con.out(c, a)

    # ---- hooks ----
    def make_hook(self, pc):
        entry_fi, cuts = self.entry_fi, self.cuts

        def h(e):
            st = self.stack
            if st and st[-1].ra == pc:
                if st[-1].sp == self.x[2]:
                    self.ret(pc)
                else:
                    self.bad_return(pc)
            fi = entry_fi.get(pc)
            if fi is not None:
                self.enter(fi)
            cs = cuts.get(pc)
            if cs:
                for name, mi, pred in cs:
                    if st and st[-1].fi == mi:
                        self.curcut = name
                        r = pred(self)
                        self.lastcut = name
                        if getattr(self, 'cuttrace', None) is not None:
                            self.cuttrace.append((name, self.hi, getattr(self, 'maxhi', self.hi)))
                        self.cutres[(name, r is None)] += 1
                        if r is not None and len(self.cutfail) < 20:
                            self.cutfail.append((name, r))
        return h

    def enter(self, fi):
        x, st = self.x, self.stack
        if st:
            t = st[-1]
            if t.fi == fi and t.ra == x[1] and t.sp == x[2]:
                return  # a branch back to the entry, not a call
        f = Frame()
        f.fi, f.ra, f.sp, f.regs = fi, x[1], x[2], list(x)
        f.seq0, f.tau, f.peak = self.seq, self.hi, self.hi
        f.nalloc = f.nfree = 0
        f.freed = f.heapw = f.stackw = f.other = f.aux = None
        f.step0 = self.steps
        f.cons = None
        f.charge = None
        if self.bound is not None and st and id(st[-1]) in self.bound:
            f.charge = self.charge_at_entry(f, fi)
        f.bst = f.bch = None
        st.append(f)
        self.wlo, self.whi = STACKLIM, x[2]
        ra = x[1]
        if ra not in self.ret_pcs:
            self.ret_pcs.add(ra)
            if ra not in self.hooks:
                self.hooks[ra] = self.make_hook(ra)
        if fi == self.fi_aff:
            self.check_used()
            f.aux = (x[10], x[12], x[13])
        elif fi == self.fi_dealloc:
            self.check_used()
            self.on_dealloc(f, x[11], x[13])
        elif fi == self.fi_halt:
            self.halt_stack = [self.mods[g.fi] for g in st]
        cl = self.cons.get(fi)
        if cl:
            if 'window-store' in MUT and not self.injected and self.mods[fi] == 'Memcpy' and x[12] >= 16:
                self.injected = 1
                x[10] = f.regs[10] = TOP - 8
            f.cons = []
            need = self.need[fi]
            if need is not None and 'conv-need' in MUT:
                need += 0x10000000
            for con in cl:
                c = Call(self, f, con)
                if x[2] % 16 or need is None or STACKLIM + need > x[2]:
                    c.conv_fail = 'sp %x, need %s' % (x[2], need)
                c.pre_fail = con.pre(c)
                if c.pre_fail is None:
                    c.data = con.snap(c)
                f.cons.append(c)
            self.cframes.append(f)
            if 'ret-sp' in MUT:
                f.sp += 16
            if 'frame-inject' in MUT and f.cons[0].pre_fail is None:
                self.store(TOP - 8, 8, self.peek(TOP - 8))
                self.store(self.alloc + 40, 8, self.peek(self.alloc + 40))
        self.bound_enter(f)

    def bound_enter(self, f):
        """The bound-carrying twin (`--bound`), for a function whose own twin (`BOUND_HOOK`) charges its direct callees
        what their Lean contracts charge: called once a frame's contracts have read its entry."""
        if BOUND and BOUND_HOOK is not None:
            BOUND_HOOK.enter(self, f)

    def bad_return(self, pc):
        """The caller's code after a call runs while the call is in flight with another `sp`: the callee returned
        with the wrong `sp` (or jumped there). Every call in flight down to it fails; the frames are dropped."""
        st = self.stack
        k = len(st) - 1
        self.err('%s returns to %x with sp %x, entry sp %x' % (self.mods[st[k].fi], pc, self.x[2], st[k].sp))
        while k >= 0 and st[k].ra == pc:
            k -= 1
        for f in st[k + 1:]:
            if f.cons:
                for c in f.cons:
                    self.record_inflight(f, c, 'returns with sp %x, entry sp %x' % (self.x[2], f.sp))
                self.cframes.remove(f)
        del st[k + 1:]
        if st:
            self.wlo, self.whi = STACKLIM, st[-1].sp
        else:
            self.wlo, self.whi = 0, 1 << 64

    def stop_inflight(self, outcome):
        """The machine stopped (`outcome` `halt` or a fault) with these calls in flight."""
        for f in self.stack:
            self.inflight[self.mods[f.fi]] += 1
            if f.cons:
                for c in f.cons:
                    if outcome != 'halt':
                        self.record_inflight(f, c, outcome)
                    elif not c.con.stops:
                        self.record_inflight(f, c, 'halts (a0 = %d) under a contract with no stop' % self.x[10])
                    else:
                        self.record_inflight(f, c, c.con.stop(c, self.x, self) if c.pre_fail is None else None,
                                             stopped=True)

    def record_inflight(self, f, c, msg, stopped=False):
        """Count a call that did not return; `msg` None when its stop is allowed."""
        r = self.cres_of(c.con)
        r['calls'] += 1
        r['inflight'] += 1
        caller = self.mods[bisect.bisect_right(self.addrs, f.ra - 4) - 1]
        r['sites'][('%s (%s)' % (caller, self.mods[f.fi]), f.ra, 'stopped' if stopped else 'did not return',
                    c.pre_fail is None)] += 1
        if c.conv_fail is not None:
            r['conv'] += 1
            self.cfail(r, c, f, caller, 'convention', c.conv_fail)
        if c.pre_fail is not None:
            self.pre_failed(r, c, caller, f.ra)
            return
        if msg is not None:
            self.cfail(r, c, f, caller, 'stop', msg)

    def cres_of(self, con):
        r = self.cres.get(con.name)
        if r is None:
            r = self.cres[con.name] = dict(calls=0, pre_fail=0, fail=0, inflight=0, conv=0,
                                           sites=collections.Counter(), first=[],
                                           vacuous=getattr(con, 'expected_vacuous', False))
        return r

    def cfail(self, r, c, f, caller, kind, msg):
        r['fail'] += 1
        if len(r['first']) < 12:
            r['first'].append('%s at %s ra %x: %s; args %s; stack %s' % (
                kind, caller, f.ra, msg, ' '.join('%x' % v for v in c.regs[10:14]),
                ' > '.join(self.mods[g.fi] for g in self.stack[-5:])))

    def pre_failed(self, r, c, caller, ra):
        r['pre_fail'] += 1
        if len(r['first']) < (2 if r['vacuous'] else 12):
            r['first'].append('Pre fails (%s) at %s ra %x; sp %x args %s; stack %s' % (
                c.pre_fail, caller, ra, c.sp, ' '.join('%x' % v for v in c.regs[10:14]),
                ' > '.join(self.mods[g.fi] for g in self.stack[-5:])))

    def ret(self, pc):
        st = self.stack
        x = self.x
        while st and st[-1].ra == pc and st[-1].sp == x[2]:
            f = st.pop()
            if self.bound is not None:
                self.bound_charge(f)
            if f.fi == self.fi_aff:
                self.on_alloc(f)
            elif f.fi == self.fi_dealloc:
                if self.mem_holes() != self.holes:
                    self.err('dealloc: memory holes differ from the shadow')
            if BOUND and BOUND_HOOK is not None:
                BOUND_HOOK.ret(self, f)
            if f.cons and 'abi-clobber' in MUT:
                x[9] ^= 1
                self.finish(f)
                x[9] ^= 1
            else:
                self.finish(f)
            if f.cons is not None:
                self.cframes.remove(f)
        if st:
            self.wlo, self.whi = STACKLIM, st[-1].sp
        else:
            self.wlo, self.whi = 0, 1 << 64

    def bound_on(self):
        """Switch the bound-carrying twin on (`contracts.common.bound_cut`). Its charges come from every contract
        `CONTRACTS` holds, checked here or not, and from `common.CHARGES`' stand-ins."""
        self.bound = {}
        self.bound_kinds = collections.Counter()
        reg = {}
        for cl in CONTRACTS.values():
            for con in cl:
                for m in con.modules:
                    if m in self.mods:
                        l = reg.setdefault(self.mods.index(m), [])
                        if con not in l:
                            l.append(con)
        self.charge_cons = reg

    def charge_at_entry(self, f, fi):
        """A call into a frame the twin follows: what the proof charges for it, fixed at entry where it can be. The
        first contract whose `Pre` holds gives its `D`; `common.CHARGES` gives a stand-in for a callee whose Lean
        contract has no Python twin (the allocator's `alignSize`, `grow_one`'s new buffer); else `None`, the
        observed value at return."""
        m = self.mods[fi]
        for con in self.charge_cons.get(fi, ()):
            c = Call(self, f, con)
            try:
                if con.pre(c) is None:
                    c.data = con.snap(c)
                    return ('contract ' + con.name, con.D(c))
            except Exception as e:  # a contract that cannot read this call charges nothing: reported
                self.bound_kinds[(m, 'contract %s raised %s' % (con.name, type(e).__name__))] += 1
        fn = CHARGES.get(m)
        if fn is not None:
            return ('stand-in', fn(f.regs, self.peek))
        return None

    def bound_charge(self, f):
        """The bound-carrying twin's charge (`contracts.common.bound_cut`) for a call returning to a frame whose cut
        stated a bound: what the proof charges (`charge_at_entry`), or, for a callee with neither a contract nor a
        stand-in, the observed drift, the larger of the top's rise and the blocks the call allocated and still holds.
        A charge below the observed drift is an error: the contract's `D` does not cover what the call left."""
        b = self.bound
        b.pop(id(f), None)
        s = b.get(id(self.stack[-1])) if self.stack else None
        if s is not None:
            keep = sum(z for z, q in self.live.values() if q >= f.seq0)
            seen = max(self.hi - f.tau, keep, 0)
            m = self.mods[f.fi]
            if f.charge is None:
                kind, ch = 'observed', seen
            else:
                kind, ch = f.charge
                if ch < seen:
                    self.err('bound: %s charged %d (%s), below its observed drift %d' % (m, ch, kind, seen))
            self.bound_kinds[(m, kind)] += 1
            s[2] += ch
            s[3] += 1

    def err(self, msg):
        self.st['shadow/abi errors'] += 1
        if len(self.errs) < 30:
            self.errs.append('%s (stack %s)' % (msg, ' > '.join(self.mods[g.fi] for g in self.stack[-4:])))

    # ---- the shadow heap ----
    def check_used(self):
        if self.peek(self.alloc) != self.used:
            self.err('used %d, shadow %d' % (self.peek(self.alloc), self.used))
            self.used = self.peek(self.alloc)

    def on_alloc(self, f):
        res, al, size = f.aux
        self.st['allocations'] += 1
        if 'shadow-skew' in MUT and self.st['allocations'] == 10:
            size += 8
        r = llff.allocate(self.holes, size, al)
        if self.peek(res + 8) == 0:
            if r is not None:
                self.err('allocate failed where llff succeeds')
            return
        ptr, sz = self.peek(res), self.peek(res + 16)
        if r is None or r[0] != ptr or r[1] != sz:
            self.err('allocate %d/%d: image %x+%d, llff %s' % (size, al, ptr, sz, r and (hex(r[0]), r[1])))
            return
        self.holes = r[2]
        if self.mem_holes() != self.holes:
            self.err('allocate: memory holes differ from the shadow')
        q = self.seq
        self.seq += 1
        self.live[ptr] = (sz, q)
        self.order[q] = ptr
        bisect.insort(self.starts, ptr)
        self.used += sz
        self.hi = hi = bcmodel.hi(self.holes, TOP)
        self.maxhi = max(getattr(self, 'maxhi', hi), hi)
        if self.st['allocations'] % 4096 == 0:
            self.check_canon()
        for g in self.stack:
            g.nalloc += 1
        for g in reversed(self.stack):
            if g.peak >= hi:
                break
            g.peak = hi

    def check_canon(self):
        hs, a = [], BOT
        for b in self.starts:
            if b > a:
                hs.append((a, b - a))
            a = b + self.live[b][0]
        if a < TOP:
            hs.append((a, TOP - a))
        if hs != self.holes:
            self.err('the hole list is not the complement of the blocks in use')

    def on_dealloc(self, f, ptr, size):
        sz = align_size(size)
        self.st['frees'] += 1
        b = self.live.get(ptr)
        if b is None or b[0] != sz:
            self.err('deallocate %x+%d: not a block in use (%s)' % (ptr, sz, b))
            return
        q = b[1]
        del self.live[ptr]
        del self.order[q]
        self.starts.pop(bisect.bisect_left(self.starts, ptr))
        hs = llff.deallocate(self.holes, BOT, TOP, ptr, sz)
        if hs is None:
            self.err('llff deallocate fails')
            return
        self.holes = hs
        self.used -= sz
        self.hi = bcmodel.hi(self.holes, TOP)
        for g in self.stack[:-1]:
            g.nfree += 1
            if g.seq0 > q:
                if g.freed is None:
                    g.freed = []
                g.freed.append((ptr, sz))

    def new_live(self, f):
        out = []
        for q in reversed(self.order):
            if q < f.seq0:
                break
            p = self.order[q]
            out.append((p, self.live[p][0]))
        return out

    # ---- a call returns ----
    def finish(self, f):
        x = self.x
        abi = all(x[i] == f.regs[i] for i in ABI)
        if not abi:
            self.err('%s: ABI registers not restored' % self.mods[f.fi])
        new = self.new_live(f) if f.nalloc else []
        freed = f.freed or []
        if self.census:
            self.census_call(f, new, freed, abi)
        if f.cons:
            for c in f.cons:
                self.check_call(f, c, new, freed, abi)

    def attribute(self, f, addr, size):
        for k in range(8):
            if addr <= f.regs[10 + k] < addr + size:
                return 'a%d' % k
        for k in range(8):
            v = f.regs[10 + k]
            if STACKLIM <= v < STACKTOP or BOT <= v < TOP:
                for off in range(0, 64, 8):
                    if addr <= self.peek(v + off) < addr + size:
                        return '*a%d+%d' % (k, off)
        return '?'

    def held_by(self, f, addr, size):
        """Where a returned block is referenced on return: a word at an argument pointer (`*aN+off`, as the
        entry's argument registers give it: an sret result or an `&mut`), else a return register."""
        for k in range(8):
            v = f.regs[10 + k]
            if STACKLIM <= v < STACKTOP or BOT <= v < TOP:
                for off in range(0, 128, 8):
                    if addr <= self.peek(v + off) < addr + size:
                        return '*a%d+%d' % (k, off)
        for k in (10, 11):
            if addr <= self.x[k] < addr + size:
                return 'ret a%d' % (k - 10)
        return 'elsewhere'

    def census_call(self, f, new, freed, abi):
        m = self.mods[f.fi]
        s = self.cen.get(m)
        if s is None:
            s = self.cen[m] = dict(calls=0, alloc=0, ret=0, cons=0, regrow=0, nfree=0, peak=0, drift=0,
                                   net_min=None, net_max=None, heapw=collections.Counter(),
                                   stackw=collections.Counter(), other=collections.Counter(), abi=0, steps=0,
                                   retw=collections.Counter())
        s['calls'] += 1
        s['steps'] = max(s['steps'], self.steps - f.step0)
        if f.nalloc:
            s['alloc'] += 1
        if f.nfree:
            s['nfree'] += 1
        if new:
            s['ret'] += 1
        if freed:
            s['cons'] += 1
        if new and freed:
            s['regrow'] += 1
        net = sum(z for _, z in new) - sum(z for _, z in freed)
        s['net_min'] = net if s['net_min'] is None else min(s['net_min'], net)
        s['net_max'] = net if s['net_max'] is None else max(s['net_max'], net)
        s['peak'] = max(s['peak'], f.peak - f.tau)
        if new:
            s['drift'] = max(s['drift'], max(p + z for p, z in new) - f.tau)
            for p, z in new:
                s['retw'][self.held_by(f, p, z)] += 1
        if not abi:
            s['abi'] += 1
        if f.heapw:
            fr = {p for p, _ in freed}
            for addr in f.heapw:
                if addr not in fr and addr in self.live:
                    s['heapw'][self.attribute(f, addr, self.live[addr][0])] += 1
                elif addr not in fr:
                    s['heapw']['freed by a callee of an outer call'] += 1
        if f.stackw:
            labs = set()
            for a in f.stackw:
                best = None
                for k in range(8):
                    v = f.regs[10 + k]
                    if f.sp <= v <= a and (best is None or v > f.regs[10 + best]):
                        best = k
                labs.add('a%d' % best if best is not None else '?')
            for lab in labs:
                s['stackw'][lab] += 1
        if f.other:
            for k in f.other:
                s['other'][k] += 1

    def check_call(self, f, c, new, freed, abi):
        con = c.con
        r = self.cres_of(con)
        r['calls'] += 1
        ra = f.ra
        caller = self.mods[bisect.bisect_right(self.addrs, ra - 4) - 1]
        site = con.site(c)
        r['sites'][('%s (%s)' % (caller, self.mods[f.fi]), ra, site, c.pre_fail is None)] += 1

        def fail(kind, msg):
            self.cfail(r, c, f, caller, kind, msg)
        if c.conv_fail is not None:
            r['conv'] += 1
            fail('convention', c.conv_fail)
        if c.pre_fail is not None:
            self.pre_failed(r, c, caller, ra)
            return
        if not abi:
            fail('abi', 'registers not restored')
        if c.bad:
            fail('frame', 'writes %s' % ' '.join(a if isinstance(a, str) else '%x' % a for a in c.bad[:4]))
        p = con.post(c, self.x)
        if p is not None:
            fail('post', p)
        own = con.own(c)
        if con.shape == 'none' and (f.nalloc or f.nfree):
            fail('heap', 'allocator reached (%d allocations, %d frees)' % (f.nalloc, f.nfree))
        elif con.shape == 'scoped' and (new or freed):
            fail('heap', 'not scoped')
        elif con.shape in ('alloc', 'consume'):
            if any(b not in own for b in freed):
                fail('heap', 'frees a block in use at entry that it does not own')
            if sorted(new) != sorted(con.bufs(c, self.x)):
                fail('heap', 'returned blocks are not bufs')
            if con.shape == 'consume' and (new or sorted(freed) != sorted(own)):
                fail('heap', 'consume')
            if any(p_ + z > f.tau + con.D(c) for p_, z in new):
                fail('heap', 'drift above D')
        if f.peak > f.tau + con.P(c):
            fail('heap', 'peak %d above P %d' % (f.peak - f.tau, con.P(c)))
        if con.model_src is not None:
            d = self.model.setdefault(con.name, [])
            if len(d) < 20000:
                d.append((con.model_args(c, self.x), con.model_want(c, self.x)))


def flip_variants(words, n, rng, label):
    nb = words[0]
    i = 1 + nb + 4
    cnt = words[i] if i < len(words) else 0
    lo, hi = i + 1, min(len(words), i + 1 + 2 * cnt)
    out = []
    for _ in range(n):
        w = list(words)
        k, bit = rng.randrange(lo, hi), rng.randrange(64)
        w[k] ^= 1 << bit
        out.append(('%s+flip@w%db%d' % (label, k, bit), w))
    return out


def run_one(args):
    label, words, opts = args
    MUT.clear()
    MUT.update(opts['mutate'])
    cons = [c for k in opts['contracts'] for c in CONTRACTS[k]] if opts['mode'] == 'contracts' else []
    cap = Cap(opts['elf'], funcs(), cons, opts['mode'] == 'census', opts['cuts'], opts.get('windows', True),
              opts.get('cover', ()))
    cap.load_input(words)
    t0 = time.time()
    try:
        cap.run(cap.start, 0x7ffffff0, opts['limit'])
        outcome = 'returned'
        cap.err('the run returned from _start')
    except emu.Halt:
        outcome = 'halt %d' % cap.x[10]
        cap.stop_inflight('halt')
    except emu.Fault as e:
        outcome = 'fault: %s' % e
        cap.err('fault: %s' % e)
        cap.stop_inflight('fault: %s' % e)
    if cap.mem_holes() != cap.holes:
        cap.err('end: memory holes differ from the shadow')
    cap.check_canon()
    ws = (dict(walk.STATS), dict(walk.RATIOS), list(walk.CEX))
    walk.STATS.clear(), walk.RATIOS.clear(), walk.CEX.clear()
    return dict(label=label, words=len(words), steps=cap.steps, wall=time.time() - t0, outcome=outcome,
                st=cap.st, errs=cap.errs, cen=cap.cen, cres=cap.cres, cutres=cap.cutres, cutfail=cap.cutfail,
                halt_stack=cap.halt_stack, model=cap.model, inflight=cap.inflight, walk=ws, covered=cap.covered)


def ranges(ks):
    out, i = [], 0
    while i < len(ks):
        j = i
        while j + 1 < len(ks) and ks[j + 1] == ks[j] + 1:
            j += 1
        out.append(str(ks[i]) if i == j else '%d-%d' % (ks[i], ks[j]))
        i = j + 1
    return ','.join(out) or '-'


def merge_census(res):
    tot = {}
    for r in res:
        for m, s in r['cen'].items():
            t = tot.get(m)
            if t is None:
                tot[m] = s
                continue
            for k in ('calls', 'alloc', 'ret', 'cons', 'regrow', 'nfree', 'abi'):
                t[k] += s[k]
            for k in ('peak', 'drift', 'steps', 'net_max'):
                t[k] = max(t[k], s[k])
            t['net_min'] = min(t['net_min'], s['net_min'])
            for k in ('heapw', 'stackw', 'other', 'retw'):
                t[k].update(s[k])
    return tot


def observed_shape(s):
    if not s['alloc'] and not s['nfree']:
        return 'none'
    if s['ret'] and s['cons']:
        return 'regrow'
    if s['ret']:
        return 'alloc'
    if s['cons']:
        return 'consume'
    return 'scoped'


# An observed shape agrees with a declared one when the declared contract allows it (`alloc` and `regrow` may
# return no block on a call; `consume` and `regrow` may free without allocating).
ALLOWS = {'none': {'none'}, 'scoped': {'none', 'scoped'}, 'consume': {'none', 'scoped', 'consume'},
          'alloc': {'none', 'scoped', 'alloc'}, 'regrow': {'none', 'scoped', 'alloc', 'consume', 'regrow'}}


def report_census(res, waves, out):
    tot = merge_census(res)
    decl = census_map.waves_heap(waves)
    cmt = lambda c: ', '.join('%s:%d' % kv for kv in sorted(c.items())) or '-'
    out('census: %d functions called on %d inputs' % (len(tot), len(res)))
    out('module | calls | allocating | returning | freeing-entry | both | shape | waves | peak-tau max | '
        'drift max | net min..max | returned blocks held by | heap writes to entry blocks kept (by argument) | '
        'caller-stack writes (calls, by argument) | other writes | ABI')
    dis, weaker = [], []
    for m in sorted(tot):
        s = tot[m]
        sh = observed_shape(s)
        w = decl.get(m)
        ws = census_map.declared_shape(w[1]) if w else '-'
        if w:
            if sh not in ALLOWS[ws]:
                dis.append((m, w[0], w[1], sh, s))
            elif sh != ws:
                weaker.append((m, w[0], w[1], sh))
        out('%s | %d | %d | %d | %d | %d | %s | %s | %d | %d | %d..%d | %s | %s | %s | %s | %s' % (
            m, s['calls'], s['alloc'], s['ret'], s['cons'], s['regrow'], sh, w[1] if w else '(not in waves)',
            s['peak'], s['drift'], s['net_min'], s['net_max'], cmt(s['retw']), cmt(s['heapw']), cmt(s['stackw']),
            cmt(s['other']), s['abi']))
    nc = [m for m in decl if m not in tot]
    infl = collections.Counter()
    for r in res:
        infl.update(r.get('inflight', {}))
    out('')
    out('calls in flight when the machine stopped (not counted above), by module: %s' % (
        ', '.join('%s:%d' % kv for kv in sorted(infl.items())) or '-'))
    out('disagreements with waves.md (observed shape not allowed by the heap column): %d' % len(dis))
    for m, n, h, sh, s in dis:
        out('  %s (`%s`): waves `%s`, observed %s (calls %d, allocating %d, returning %d, freeing entry %d)' % (
            m, n, h, sh, s['calls'], s['alloc'], s['ret'], s['cons']))
    out('observed narrower than declared (allowed; the fixtures never exercise the declared shape): %d' % len(weaker))
    for m, n, h, sh in weaker:
        out('  %s (`%s`): waves `%s`, observed %s' % (m, n, h, sh))
    out('waves.md functions never called on these inputs: %d: %s' % (len(nc), ', '.join(sorted(
        decl[m][0] if decl[m][0] != 'panic stub' else m for m in nc))))
    return sum(s['calls'] for s in tot.values()), len(dis)


def report_contracts(res, out):
    tot = {}
    for r in res:
        for n, c in r['cres'].items():
            t = tot.setdefault(n, dict(calls=0, pre_fail=0, fail=0, inflight=0, conv=0, vacuous=c['vacuous'],
                                       sites=collections.Counter(), first=[]))
            for k in ('calls', 'pre_fail', 'fail', 'inflight', 'conv'):
                t[k] += c[k]
            t['sites'].update(c['sites'])
            t['first'] += ['[%s] %s' % (r['label'], x) for x in c['first']][:12 - len(t['first'])]
    calls = fails = 0
    for n in sorted(tot):
        t = tot[n]
        out('%s: %d calls (%d in flight at the stop), Pre fails at %d%s, convention fails at %d, '
            'post/frame/heap/stop failures %d' % (n, t['calls'], t['inflight'], t['pre_fail'],
                                                  ' (expected: a narrower existing contract)' if t['vacuous'] else '',
                                                  t['conv'], t['fail']))
        out('  call sites (caller (hooked function), return address, where the pointers are, Pre held): calls')
        if n in QUIET:
            out('    (%d sites, not listed)' % len(t['sites']))
            t['sites'] = {}
        for (caller, ra, site, ok), k in sorted(t['sites'].items(), key=lambda kv: (kv[0][1], str(kv[0][2]))):
            out('    %s %x | %s | Pre %s: %d' % (caller, ra, site, 'held' if ok else 'FAILED', k))
        for x in t['first']:
            out('  ' + x)
        calls += t['calls']
        fails += t['fail'] + (0 if t['vacuous'] else t['pre_fail'])
    per = '; '.join('%s %d calls, Pre fails %d%s, other failures %d' % (
        n, t['calls'], t['pre_fail'], ' (expected)' if t['vacuous'] else '', t['fail']) for n, t in sorted(tot.items()))
    return calls, fails, per


def main():
    a = sys.argv[1:]
    opts = dict(mode='contracts', contracts=list(DEFAULT_CONTRACTS), mutate=[], cuts=[], limit=3_000_000_000,
                elf=os.path.join(ROOT, 'out/genF.elf'), windows=True)
    flips, seed, jobs, waves, model = 0, 0, 1, os.path.join(HERE, '../waves.md'), False
    model_dir = os.environ.get('CAPTURE_LEAN_DIR', os.path.join(os.getcwd(), 'capture-lean'))
    inputs = []
    i = 0
    while i < len(a):
        o = a[i]
        v = a[i + 1] if i + 1 < len(a) else None
        if o == '--mode': opts['mode'] = v; i += 1
        elif o == '--contracts': opts['contracts'] = v.split(','); i += 1
        elif o == '--flips': flips = int(v); i += 1
        elif o == '--seed': seed = int(v); i += 1
        elif o == '--jobs': jobs = int(v); i += 1
        elif o == '--mutate': opts['mutate'].append(v); i += 1
        elif o == '--cut': opts['cuts'].append(v); i += 1
        elif o == '--waves': waves = v; i += 1
        elif o == '--elf': opts['elf'] = v; i += 1
        elif o == '--limit': opts['limit'] = int(v); i += 1
        elif o == '--model': model = True
        elif o == '--model-dir': model_dir = os.path.abspath(v); i += 1
        elif o == '--no-windows': opts['windows'] = False
        elif o == '--cover': opts['cover'] = v.split(','); i += 1
        elif o == '--bound':
            global BOUND
            BOUND = True
        else: inputs.append(o)
        i += 1
    MUT.clear()
    MUT.update(opts['mutate'])
    rng = random.Random(seed)
    work = []
    for p in inputs:
        d = open(p, 'rb').read()
        words = list(struct.unpack('<%dQ' % (len(d) // 8), d))
        label = os.path.basename(p).replace('.words', '')
        work.append((label, words, opts))
        if flips:
            work += [(lab, w, opts) for lab, w in flip_variants(words, flips, rng, label)]
    out = lambda s: print(s, flush=True)
    out('capture.py %s' % ' '.join(sys.argv[1:]))
    out('mode %s, contracts %s, mutations %s, cuts %s, windows %s, seed %d, %d runs' % (
        opts['mode'], ','.join(opts['contracts']) if opts['mode'] == 'contracts' else '-',
        ','.join(opts['mutate']) or '-', ','.join(opts['cuts']) or '-', 'on' if opts['windows'] else 'off', seed,
        len(work)))
    for m in opts['mutate']:
        if m in MUTATIONS:
            out('mutation %s: %s' % (m, MUTATIONS[m]))
    t0 = time.time()
    if jobs > 1:
        import multiprocessing
        with multiprocessing.Pool(jobs) as pool:
            res = pool.map(run_one, work, chunksize=1)
    else:
        res = [run_one(w) for w in work]
    errs = 0
    for r in res:
        out('run %s: %d words, %d steps, %.0fs, %s; allocations %d, frees %d%s' % (
            r['label'], r['words'], r['steps'], r['wall'], r['outcome'], r['st']['allocations'], r['st']['frees'],
            '; halt in %s' % ' > '.join(r['halt_stack'][-4:]) if r['halt_stack'] else ''))
        bk = sorted((k, v) for k, v in r['st'].items() if k.startswith('bound'))
        if bk:
            out('  ' + ', '.join('%s %d' % kv for kv in bk))
        for e in r['errs']:
            out('  ERROR ' + e)
        errs += r['st']['shadow/abi errors']
        for (name, ok), k in sorted(r['cutres'].items()):
            out('  cut %s: %s %d' % (name, 'held' if ok else 'FAILED', k))
        for name, msg in r['cutfail']:
            out('  cut %s FAILED: %s' % (name, msg))
    cutf = sum(k for r in res for (name, ok), k in r['cutres'].items() if not ok)
    wst, wra, wcx = collections.Counter(), {}, []
    for r in res:
        wst.update(r['walk'][0])
        for k, v in r['walk'][1].items():
            if k not in wra or v > wra[k][0]:
                wra[k] = (v, r['label'])
        wcx += ['[%s] %s' % (r['label'], x) for x in r['walk'][2]]
    if wst or wra:
        out('walk/main twin counts:')
        for k in sorted(wst):
            out('  %s: %d' % (k, wst[k]))
        out('walk max ratios (observed / bound, the run reaching it):')
        for k in sorted(wra):
            out('  %s: %.4f (%s)' % (k, wra[k][0], wra[k][1]))
        for x in wcx[:30]:
            out('  COUNTEREXAMPLE ' + x)
    cutf += len(wcx)
    for m in opts.get('cover', ()):
        fs = funcs()
        _, base, n = next(f for f in fs if f[0] == m)
        seen = set().union(*(r['covered'] for r in res))
        dead = [k for k in range(n) if base + 4 * k not in seen]
        out('cover %s: %d of %d labels executed; never executed: %s' % (m, n - len(dead), n, ranges(dead)))
    if opts['mode'] == 'census':
        calls, dis = report_census(res, waves, out)
        out('summary: census, %d runs, %d steps, %d calls observed, %d failures (shadow heap, ABI, faults, cuts), '
            '%d disagreements with waves.md, %.0fs' % (len(res), sum(r['steps'] for r in res), calls,
                                                       errs + cutf, dis, time.time() - t0))
        return 1 if errs + cutf else 0
    calls, fails, per = report_contracts(res, out)
    mchecked = mfail = 0
    if model:
        items = {}
        for r in res:
            for n, d in r['model'].items():
                items.setdefault(n, []).extend(d)
        for n, lst in items.items():
            con = next(c for k in opts['contracts'] for c in CONTRACTS[k] if c.name == n)
            seen = {}
            for args, want in lst:
                if seen.setdefault(args, want) != want:
                    mfail += 1
                    out('model %s: equal arguments %s, different results %s and %s' % (n, args, seen[args], want))
            for b in range(0, len(lst), 5000):
                chunk = lst[b:b + 5000]
                k, bad, e = model_route.run_batch(ROOT, model_dir, '%s_%d' % (n, b // 5000), con.model_imports,
                                                  con.model_src, chunk)
                if e:
                    out('model %s: ERROR %s' % (n, e))
                    mfail += 1
                    continue
                mchecked += k
                mfail += len(bad)
                out('model %s batch %d: %d calls (%d distinct) evaluated by Lean, %d differ' % (
                    n, b // 5000, k, len({a for a, _ in chunk}), len(bad)))
                for x in bad[:5]:
                    out('  differs: args %s image %s model %s' % x)
    out('summary: contracts %s, %d runs, %d calls checked, %d failures (Pre %d, other %d), %d shadow/ABI errors, '
        '%d cut failures, Model route %d checked %d failures, %.0fs' % (
            ','.join(opts['contracts']), len(res), calls, fails + errs + cutf + mfail,
            sum(t['pre_fail'] for r in res for t in r['cres'].values()),
            sum(t['fail'] for r in res for t in r['cres'].values()), errs, cutf, mchecked, mfail, time.time() - t0)
        + ' (%s)' % per)
    return 1 if fails + errs + cutf + mfail else 0


if __name__ == '__main__':
    sys.exit(main())
