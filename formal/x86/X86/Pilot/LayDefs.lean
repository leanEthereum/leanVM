module

public import X86.Pilot.LayModel
public import X86.Pilot.LayWalks
public import X86.Pilot.RustAllocKit
public import X86.Cfg.Tac2Kit

/-!
# `AdditiveNttF64::layers`: the contract and the cuts

LTO passes `self` in RDI, `runs` in RSI:RDX (`n = 2^g` entries `(ptr, len)` of 16 bytes, every `len` the first's,
`L`), `layer` in RCX, `index` in R8. `pairs` is `Vec::with_capacity(g << g)` (`__rust_alloc(24 g 2^g, 8)` for
`g ≠ 0`), filled with the model's pairs (`preP`), which never grow it (`push_lt`); then for each chunk of `RUN` words,
`butterfly` on each pair's two runs over the chunk; `pairs` freed (a tail jump to `free`). The precondition keeps
`g < 32` (no capacity overflow) and excludes every bounds check: equal runs, apart from each other, `runs`, the
stack, the registry and `butterfly`'s table; `self` and the twiddle rows of layers `layer..layer + g` apart from the
stack and the registry, so the twiddles are the entry's (`tw`).
-/

namespace X86.Pilot.Lay

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit

@[expose] public section

def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
def rsOf (m : MachineData) : BitVec 64 := reg m .rsi
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat
def layOf (m : MachineData) : Nat := (reg m .rcx).toNat
def idxOf (m : MachineData) : BitVec 64 := reg m .r8
def gOf (m : MachineData) : Nat := Nat.log2 (nOf m)
def capOf (m : MachineData) : Nat := gOf m * 2 ^ gOf m
/-- Run `k`'s pointer and length. -/
def rp (m : MachineData) (k : Nat) : BitVec 64 := word m.dmem (rsOf m + BitVec.ofNat 64 (16 * k))
def rl (m : MachineData) (k : Nat) : BitVec 64 := word m.dmem (rsOf m + BitVec.ofNat 64 (16 * k + 8))
def LOf (m : MachineData) : Nat := (rl m 0).toNat
/-- The chunks of `RUN` words. -/
def ncOf (m : MachineData) : Nat := (LOf m + 127) / 128
/-- The twiddles. -/
def tw (m : MachineData) : Nat → BitVec 64 → BitVec 64 := TransformCache.twv m.dmem (selfOf m)
def P (m : MachineData) : List Pair := preP (tw m) (gOf m) (layOf m) (idxOf m) (gOf m)
/-- Run `k`'s word `w` at the entry, and at the end. -/
def v0 (m : MachineData) (k w : Nat) : BitVec 64 := word m.dmem (rp m k + BitVec.ofNat 64 (8 * w))
def outW (m : MachineData) (k w : Nat) : BitVec 64 := colF (P m) (fun k' => v0 m k' w) k

/-- The frame: 168 bytes from the callees' return slot, 160 below the return address. -/
def B (m : MachineData) : BitVec 64 := R 160 m

/-- The caller's words: the saves, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(112, reg m .rbx), (120, reg m .r12), (128, reg m .r13), (136, reg m .r14), (144, reg m .r15), (152, reg m .rbp),
    (160, word m.dmem (rspOf m))]

/-- A byte of a run. -/
def InRuns (m : MachineData) (q : BitVec 64) : Prop := ∃ k < nOf m, InRange (rp m k) (8 * LOf m) q

/-- The pairs `ps` at `pb`. -/
def VecAt (d : DataMem) (pb : BitVec 64) (ps : List Pair) : Prop :=
  ∀ q (h : q < ps.length), word d (pb + BitVec.ofNat 64 (24 * q)) = BitVec.ofNat 64 ps[q].1 ∧
    word d (pb + BitVec.ofNat 64 (24 * q + 8)) = BitVec.ofNat 64 ps[q].2.1 ∧
    word d (pb + BitVec.ofNat 64 (24 * q + 16)) = ps[q].2.2

/-- Layer `L`'s twiddle row: `twiddle`'s precondition on it, apart from two ranges. -/
structure Row (d : DataMem) (self : BitVec 64) (L : Nat) (b : BitVec 64) (nb : Nat) (f : BitVec 64) (nf : Nat) :
    Prop where
  st : (TransformCache.startAt d self L).toNat ≤ (word d (self + BitVec.ofNat 64 16)).toNat
  ly : L ≤ (word d (self + BitVec.ofNat 64 16) - TransformCache.startAt d self L).toNat
  rMap : Mapped d (TransformCache.rowAt d self L) (8 * L)
  rNw : NoWrap (TransformCache.rowAt d self L) (8 * L)
  rb : Apart (TransformCache.rowAt d self L) (8 * L) b nb
  rk : Apart (TransformCache.rowAt d self L) (8 * L) f nf

section
variable [AllocModel] [XHostV]

/-- The stack: `__rust_alloc`'s window and the frame. -/
def W (m : MachineData) : BitVec 64 := WR 160 m

abbrev tbl : BitVec 64 := NttButterfly.tbl

/-- What the function may change but the runs: the registry, the stack below the return address, bytes not data
memory at the entry. -/
def Fr (m : MachineData) (q : BitVec 64) : Prop :=
  InRange base size q ∨ InRange (W m) (stack + 192) q ∨ m.dmem.get? q = none

/-- Run `k`: data memory, not wrapping, apart from the stack, the registry, `runs` and the table. -/
structure RunOk (m : MachineData) (k : Nat) : Prop where
  map : Mapped m.dmem (rp m k) (8 * LOf m)
  nw : NoWrap (rp m k) (8 * LOf m)
  w : Apart (rp m k) (8 * LOf m) (W m) (stack + 200)
  g : Apart (rp m k) (8 * LOf m) base size
  rs : Apart (rp m k) (8 * LOf m) (rsOf m) (16 * nOf m)
  tb : Apart (rp m k) (8 * LOf m) tbl 16

/-- The precondition. -/
structure Pre (m : MachineData) : Prop where
  stk : RStk 160 m
  pw : nOf m = 2 ^ gOf m
  g32 : gOf m < 32
  rsMap : Mapped m.dmem (rsOf m) (16 * nOf m)
  rsNw : NoWrap (rsOf m) (16 * nOf m)
  rsW : Apart (rsOf m) (16 * nOf m) (W m) (stack + 200)
  rsG : Apart (rsOf m) (16 * nOf m) base size
  lenEq : ∀ k < nOf m, rl m k = rl m 0
  Llt : LOf m < 2 ^ 60
  runs : ∀ k < nOf m, RunOk m k
  disj : ∀ k < nOf m, ∀ k' < nOf m, k ≠ k' → Apart (rp m k) (8 * LOf m) (rp m k') (8 * LOf m)
  sMap : Mapped m.dmem (selfOf m) 32
  sNw : NoWrap (selfOf m) 32
  sW : Apart (selfOf m) 32 (W m) (stack + 200)
  sG : Apart (selfOf m) 32 base size
  rows : ∀ i < gOf m, Row m.dmem (selfOf m) (layOf m + i) (W m) (stack + 200) base size
  gMap : Mapped m.dmem tbl 16
  gNw : NoWrap tbl 16
  g0 : word m.dmem tbl = BitVec.ofNat 64 VecLanes.G0
  g1 : word m.dmem (tbl + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1
  gW : Apart tbl 16 (W m) (stack + 200)
  gG : Apart tbl 16 base size

/-- The postcondition: every run's words the model's; the registry the entry's but entries gone; every byte but the
runs', the registry's and the stack's below the return address as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ k < nOf m, ∀ w < LOf m, word m'.dmem (rp m k + BitVec.ofNat 64 (8 * w)) = outW m k w) ∧
    (∀ q, live m'.dmem q = live m.dmem q ∨ live m'.dmem q = none) ∧
    SameOutside m.dmem m'.dmem (fun q => InRuns m q ∨ Fr m q) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- `pairs`' block at `pb`: the dangling `8` for `g = 0`, else fresh and live. -/
structure VBlk (m : MachineData) (pb : BitVec 64) (d : MachineData) : Prop where
  z : gOf m = 0 → pb = 8#64 ∧ ∀ q, live d.dmem q = live m.dmem q
  nz : gOf m ≠ 0 → pb ≠ 0 ∧ Fresh m.dmem d.dmem pb (24 * capOf m) ∧ live d.dmem pb = some (24 * capOf m) ∧
    ∀ q, q ≠ pb → live d.dmem q = live m.dmem q

/-- What every point keeps: the block, the frame, the caller's words, `n`, the capacity, the block's pointer and
`self` in the frame. -/
structure Mem (m : MachineData) (pb : BitVec 64) (d : MachineData) : Prop where
  blk : VBlk m pb d
  f : SameOutside m.dmem d.dmem (fun q => InRuns m q ∨ Fr m q)
  cf : CallFrame m (B m) (ws m) d
  vec : WordsAt d.dmem (B m) [(56, reg m .rdx), (64, BitVec.ofNat 64 (capOf m)), (72, pb), (104, selfOf m)]

/-- The pair loops' words: the length twice, `index`, `layer`, `2^g`, `g`. -/
def pw (m : MachineData) (len : Nat) : List (Nat × BitVec 64) :=
  [(8, BitVec.ofNat 64 len), (16, idxOf m), (24, reg m .rcx), (80, BitVec.ofNat 64 len),
    (88, BitVec.ofNat 64 (2 ^ gOf m)), (96, BitVec.ofNat 64 (gOf m))]

/-- At 55, layer `i`'s head. -/
structure At55 (k : Nat) (m : MachineData) (pb : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 55)
  lt : i < gOf m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rbp : reg st.data .rbp = BitVec.ofNat 64 i
  rcx : reg st.data .rcx = BitVec.ofNat 64 (2 ^ gOf m)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (gOf m)
  r12 : reg st.data .r12 = pb
  r14 : reg st.data .r14 = rsOf m
  rdx : reg st.data .rdx = reg m .rdx
  wds : WordsAt st.data.dmem (B m) (pw m (preP (tw m) (gOf m) (layOf m) (idxOf m) i).length)
  pf : SameOutside m.dmem st.data.dmem (Fr m)
  mem : Mem m pb st.data
  vs : VecAt st.data.dmem pb (preP (tw m) (gOf m) (layOf m) (idxOf m) i)

/-- Layer `i`'s pairs below `j` with the layers' below. -/
def pij (m : MachineData) (i j : Nat) : List Pair :=
  preP (tw m) (gOf m) (layOf m) (idxOf m) i ++ pairsI (tw m) (gOf m) (layOf m) (idxOf m) i j

/-- At 72, layer `i`'s candidate `j`. -/
structure At72 (k : Nat) (m : MachineData) (pb : BitVec 64) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 72)
  lt : i < gOf m
  jle : j ≤ 2 ^ gOf m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rax : reg st.data .rax = BitVec.ofNat 64 (2 ^ gOf m)
  rcx : reg st.data .rcx = BitVec.ofNat 64 (2 ^ gOf m)
  rbp : reg st.data .rbp = BitVec.ofNat 64 i
  r8 : reg st.data .r8 = BitVec.ofNat 64 (gOf m - i)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (hf (gOf m) i)
  rsi : reg st.data .rsi = reg m .rcx + BitVec.ofNat 64 i
  rdi : reg st.data .rdi = idxOf m <<< i
  r15 : reg st.data .r15 = BitVec.ofNat 64 j
  r12 : reg st.data .r12 = pb
  r14 : reg st.data .r14 = rsOf m
  rdx : reg st.data .rdx = reg m .rdx
  wds : WordsAt st.data.dmem (B m) (pw m (pij m i j).length)
  pf : SameOutside m.dmem st.data.dmem (Fr m)
  mem : Mem m pb st.data
  vs : VecAt st.data.dmem pb (pij m i j)

/-- The butterfly loops' words: the pairs' count, `L`, the block, the pairs' end. -/
def bw (m : MachineData) (pb : BitVec 64) : List (Nat × BitVec 64) :=
  [(8, BitVec.ofNat 64 (P m).length), (16, BitVec.ofNat 64 (LOf m)), (24, pb),
    (48, pb + BitVec.ofNat 64 (24 * (P m).length))]

/-- The runs after the chunks below `c` and `p` pairs of chunk `c`. -/
def RunsAt (m : MachineData) (d : DataMem) (c p : Nat) : Prop :=
  ∀ k < nOf m, ∀ w < LOf m, word d (rp m k + BitVec.ofNat 64 (8 * w)) = val (P m) (v0 m) (LOf m) c p k w

/-- At 133, chunk `c`'s head. -/
structure At133 (k : Nat) (m : MachineData) (pb : BitVec 64) (c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 133)
  lt : c < ncOf m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rcx : reg st.data .rcx = BitVec.ofNat 64 (ncOf m - c)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (128 * c)
  r14 : reg st.data .r14 = rsOf m
  rdx : reg st.data .rdx = reg m .rdx
  wds : WordsAt st.data.dmem (B m) (bw m pb)
  mem : Mem m pb st.data
  vs : VecAt st.data.dmem pb (P m)
  runs : RunsAt m st.data.dmem c 0

/-- Chunk `c`'s end. -/
def eOf (m : MachineData) (c : Nat) : Nat := min (128 * c + 128) (LOf m)

/-- At 146, chunk `c`'s pair `p`. -/
structure At146 (k : Nat) (m : MachineData) (pb : BitVec 64) (c p : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 146)
  lt : c < ncOf m
  plt : p < (P m).length
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  r13 : reg st.data .r13 = pb + BitVec.ofNat 64 (24 * p)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (128 * c)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (eOf m c)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (eOf m c - 128 * c)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (8 * (128 * c))
  r14 : reg st.data .r14 = rsOf m
  rdx : reg st.data .rdx = reg m .rdx
  wds : WordsAt st.data.dmem (B m) (bw m pb)
  w32 : word st.data.dmem (B m + BitVec.ofNat 64 32) = BitVec.ofNat 64 (128 * c + 128)
  w40 : word st.data.dmem (B m + BitVec.ofNat 64 40) = BitVec.ofNat 64 (ncOf m - c)
  mem : Mem m pb st.data
  vs : VecAt st.data.dmem pb (P m)
  runs : RunsAt m st.data.dmem c p

/-- At 183, the runs done. -/
structure At183 (k : Nat) (m : MachineData) (pb : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 183)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  mem : Mem m pb st.data
  done : ∀ k < nOf m, ∀ w < LOf m, word st.data.dmem (rp m k + BitVec.ofNat 64 (8 * w)) = outW m k w

end

end

end X86.Pilot.Lay
