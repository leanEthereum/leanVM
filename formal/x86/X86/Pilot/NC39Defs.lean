module

public import X86.Pilot.NC39Walks
public import X86.Pilot.Block
public import X86.Pilot.FieldMul
public import X86.Pilot.Memset
public import X86.Pilot.MallocKit
public import X86.Pilot.ReduceMap
public import X86.Spec.CallStep
public import X86.Cfg.Tac2

/-!
# `eq_sums`' fold block task: the model and the contract

The Rust (`fold_reduce` and `map_collect` in `crates/stable_prover/parallel/src/lib.rs`, `eq_sums` in
`crates/stable_prover/primitives/src/multilinear.rs`), for each block `b` of the task's range `s..e` (RSI, RDX):
`sums = vec![ZERO; columns.len()]` (`malloc`, then `memset` when nonempty), then for `i` in `block(b, n, blocks)`,
for `h` in `rows i..min(hi.len(), rows (i + 1))` with `z0 = h << lo_bits`, for each `(sum, column)` of
`sums.iter_mut().zip(columns)` with `column.len() > z0`: `row = Σ_j lo[j].mul_base_unreduced(column[z0 + j])` over
`j < min(lo.len(), column.len() - z0)`, then `*sum += mul(hi[h], row.reduce())`; `out[b] = sums`. The products
wrap as the binary's; `lo_bits` is read as its low byte, the shift taken mod 64.

The closure (RDI): the init closure (0, the captured `columns`: its length at 8), `&n` (8), `&blocks` (16), the fold
closure (24), the output (32). The fold closure: `&rows` (0), `&hi` (8, a `Vec`), `&lo_bits` (16), `&columns` (24,
pointer and length), `&lo` (32, a `Vec`).
-/

namespace X86.Pilot.NC39Model

open X86.Sym X86.Model X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Alloc X86.AllocModel

@[expose] public section

/-- The XOR of `f k` for `k < n`. -/
def xs : Nat → (Nat → BitVec 64) → BitVec 64
  | 0, _ => 0
  | n + 1, f => xs n f ^^^ f n

/-- The XOR of `f k` for `k < n`, in `E`. -/
def xv : Nat → (Nat → V) → V
  | 0, _ => 0
  | n + 1, f => xv n f ^^^ f n

/-! ## The inputs -/

def clOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eW (m : MachineData) : BitVec 64 := m.regs.get64 .rdx
def eOf (m : MachineData) : Nat := (eW m).toNat
def cw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 o)
/-- The init closure: the captured `columns`, whose length is the vector's. -/
def pP (m : MachineData) : BitVec 64 := cw m 0
def nW (m : MachineData) : BitVec 64 := word m.dmem (pP m + BitVec.ofNat 64 8)
def nA (m : MachineData) : Nat := (nW m).toNat
def ntP (m : MachineData) : BitVec 64 := cw m 8
def ntW (m : MachineData) : BitVec 64 := word m.dmem (ntP m)
def bkP (m : MachineData) : BitVec 64 := cw m 16
def bkW (m : MachineData) : BitVec 64 := word m.dmem (bkP m)
def fc (m : MachineData) : BitVec 64 := cw m 24
def outP (m : MachineData) : BitVec 64 := cw m 32
def fw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (fc m + BitVec.ofNat 64 o)
def rowsP (m : MachineData) : BitVec 64 := fw m 0
def rowsW (m : MachineData) : BitVec 64 := word m.dmem (rowsP m)
/-- `hi`: the `Vec`'s header, pointer, length. -/
def hP (m : MachineData) : BitVec 64 := fw m 8
def hiP (m : MachineData) : BitVec 64 := word m.dmem (hP m + BitVec.ofNat 64 8)
def hiLW (m : MachineData) : BitVec 64 := word m.dmem (hP m + BitVec.ofNat 64 16)
def hiL (m : MachineData) : Nat := (hiLW m).toNat
/-- `lo_bits`: its cell, the shift (its low byte mod 64). -/
def lbP (m : MachineData) : BitVec 64 := fw m 16
def lbS (m : MachineData) : Nat := (wordN m.dmem (lbP m) 1).toNat % 64
/-- `columns`: its cell, pointer, length. -/
def cP (m : MachineData) : BitVec 64 := fw m 24
def colP (m : MachineData) : BitVec 64 := word m.dmem (cP m)
def colLW (m : MachineData) : BitVec 64 := word m.dmem (cP m + BitVec.ofNat 64 8)
def colL (m : MachineData) : Nat := (colLW m).toNat
/-- `lo`: the `Vec`'s header, pointer, length. -/
def lP (m : MachineData) : BitVec 64 := fw m 32
def loP (m : MachineData) : BitVec 64 := word m.dmem (lP m + BitVec.ofNat 64 8)
def loL (m : MachineData) : Nat := (word m.dmem (lP m + BitVec.ofNat 64 16)).toNat

/-- Column `t`: its pointer, its length, its word `j`. -/
def cpt (m : MachineData) (t : Nat) : BitVec 64 := word m.dmem (colP m + BitVec.ofNat 64 (16 * t))
def clt (m : MachineData) (t : Nat) : Nat := (word m.dmem (colP m + BitVec.ofNat 64 (16 * t + 8))).toNat
def cwd (m : MachineData) (t j : Nat) : BitVec 64 := word m.dmem (cpt m t + BitVec.ofNat 64 (8 * j))
/-- Limb `e` of `lo[j]`; `hi[h]`. -/
def loW (m : MachineData) (j e : Nat) : BitVec 64 := word m.dmem (loP m + BitVec.ofNat 64 (16 * j + 8 * e))
def hiV (m : MachineData) (h : Nat) : V := word128 m.dmem (hiP m + BitVec.ofNat 64 (16 * h))

/-- `block(b, n, blocks)`, the products wrapping. -/
def loBW (m : MachineData) (b : Nat) : BitVec 64 := ntW m * BitVec.ofNat 64 b / bkW m
def hiBW (m : MachineData) (b : Nat) : BitVec 64 := ntW m * (BitVec.ofNat 64 b + 1) / bkW m
def loB (m : MachineData) (b : Nat) : Nat := (loBW m b).toNat
def hiB (m : MachineData) (b : Nat) : Nat := (hiBW m b).toNat

/-- Fold index `i`'s rows: `rows i..min(hi.len(), rows (i + 1))`, the products wrapping. -/
def h0W (m : MachineData) (i : Nat) : BitVec 64 := rowsW m * BitVec.ofNat 64 i
def h1W (m : MachineData) (i : Nat) : BitVec 64 :=
  if hiLW m < rowsW m * (BitVec.ofNat 64 i + 1) then hiLW m else rowsW m * (BitVec.ofNat 64 i + 1)
def h0 (m : MachineData) (i : Nat) : Nat := (h0W m i).toNat
def h1 (m : MachineData) (i : Nat) : Nat := (h1W m i).toNat

/-- Row `h`'s first point, `h << lo_bits`. -/
def z0W (m : MachineData) (h : Nat) : BitVec 64 := BitVec.ofNat 64 h <<< lbS m
def z0 (m : MachineData) (h : Nat) : Nat := (z0W m h).toNat
/-- The slots a row visits: `min(columns.len(), sums.len())`. -/
def nz (m : MachineData) : Nat := min (colL m) (nA m)
/-- The terms of column `t`'s row `h`: `min(lo.len(), column.len() - z0)`. -/
def cnt (m : MachineData) (h t : Nat) : Nat := min (loL m) (clt m t - z0 m h)

/-- Half `q` of limb `e` of row `h`'s unreduced sum against column `t`, after its first `n` terms. -/
def uw (m : MachineData) (h t n e q : Nat) : BitVec 64 :=
  xs n fun j => (BitVec.clmul (loW m j e) (cwd m t (z0 m h + j))).extractLsb' (64 * q) 64
/-- The reduced row: `F128(reduce(limb 0), reduce(limb 1))`. -/
def rowV (m : MachineData) (h t : Nat) : V :=
  pair (ReduceMap.red64 (uw m h t (cnt m h t) 1 0) (uw m h t (cnt m h t) 1 1))
    (ReduceMap.red64 (uw m h t (cnt m h t) 0 0) (uw m h t (cnt m h t) 0 1))

section
variable [XHostV]

/-- `mul(hi[h], row)`. -/
def prod (m : MachineData) (h t : Nat) : V := mulF128 (word128 m.dmem FieldMul.tableAddr) (hiV m h) (rowV m h t)
/-- What row `h` adds to slot `t`: its product when the slot is visited and the column reaches `z0`. -/
def term (m : MachineData) (h t : Nat) : V := if t < nz m ∧ z0 m h < clt m t then prod m h t else 0
/-- Slot `t` after fold index `i`'s rows below `hE`. -/
def hs (m : MachineData) (i hE t : Nat) : V := xv (hE - h0 m i) fun k => term m (h0 m i + k) t
/-- Slot `t` after block `b`'s fold indices below `iE`. -/
def isv (m : MachineData) (b iE t : Nat) : V := xv (iE - loB m b) fun k => hs m (loB m b + k) (h1 m (loB m b + k)) t
/-- Slot `t` of block `b`'s vector. -/
def slotV (m : MachineData) (b t : Nat) : V := isv m b (hiB m b) t

end

/-! ## The frame -/

variable [AllocModel]

/-- The frame (region 0); the stack the task and its callees use (from the allocator's window to the return
address). -/
def G (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 328
def T (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 400)
/-- Output slot `b`, its vector's pointer. -/
def outE (m : MachineData) (b : Nat) : BitVec 64 := outP m + BitVec.ofNat 64 (24 * b)
def slotP (m : MachineData) (d : DataMem) (b : Nat) : BitVec 64 := word d (outE m b + BitVec.ofNat 64 8)

/-- The frame's fixed words: the closure's (fold closure, `&blocks`, `&n`), the pushes, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(40, fc m), (136, cw m 16), (144, cw m 8), (280, m.regs.get64 .rbx), (288, m.regs.get64 .r12),
    (296, m.regs.get64 .r13), (304, m.regs.get64 .r14), (312, m.regs.get64 .r15), (320, m.regs.get64 .rbp),
    (328, word m.dmem (rspOf m))]

/-- What the task may change by block `b`: the outputs before it, the registry, the stack, bytes that were not data
memory at the entry (the vectors' blocks). -/
def XT (m : MachineData) (b : Nat) (q : BitVec 64) : Prop :=
  InRange (outE m (sOf m)) (24 * (b - sOf m)) q ∨ InRange base size q ∨ InRange (T m) (stack + 408) q ∨
    m.dmem.get? q = none

variable [XHostV]

/-- A read-only input: mapped, not wrapping, apart from the stack, the outputs and the registry. -/
structure Ro (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem a n
  nw : NoWrap a n
  k : Apart a n (T m) (stack + 408)
  o : Apart a n (outE m (sOf m)) (24 * (eOf m - sOf m))
  g : Apart a n base size

/-- The precondition: the stack (the allocator's window up to the return address, 16-byte aligned at the call), the
outputs of the range apart from it and the registry; the closures, the cells they point to, `columns`, each column,
`lo`'s and `hi`'s elements and `field::mul`'s table read-only, those a walk reads together apart; DF clear. The Rust's
invariants the binary's checks need: `blocks` nonzero (`block`'s division), `16 columns.len()` within `isize::MAX`
(`vec!`). The slices' own bounds keep every other read in range. An empty range's facts (the column headers for no
column, an empty column) are not asked: the task reads none of its bytes. -/
structure Pre (m : MachineData) : Prop where
  sp : stack + 400 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  kMap : Mapped m.dmem (T m) (stack + 408)
  kNw : NoWrap (T m) (stack + 408)
  kG : Apart (T m) (stack + 408) base size
  df : m.df = false
  oMap : Mapped m.dmem (outE m (sOf m)) (24 * (eOf m - sOf m))
  oNw : NoWrap (outE m (sOf m)) (24 * (eOf m - sOf m))
  oK : Apart (outE m (sOf m)) (24 * (eOf m - sOf m)) (T m) (stack + 408)
  oG : Apart (outE m (sOf m)) (24 * (eOf m - sOf m)) base size
  cl : Ro m (clOf m) 40
  pC : Ro m (pP m) 16
  nC : Ro m (ntP m) 8
  bC : Ro m (bkP m) 8
  fC : Ro m (fc m) 40
  rC : Ro m (rowsP m) 8
  hC : Ro m (hP m) 24
  lbC : Ro m (lbP m) 1
  cC : Ro m (cP m) 16
  lC : Ro m (lP m) 24
  colC : 0 < colL m → Ro m (colP m) (16 * colL m)
  colsC : ∀ t < colL m, 0 < clt m t → Ro m (cpt m t) (8 * clt m t)
  loC : Ro m (loP m) (16 * loL m)
  hiC : Ro m (hiP m) (16 * hiL m)
  tC : Ro m FieldMul.tableAddr 16
  tAl : FieldMul.tableAddr.toNat % 2 ^ 4 = 0
  nb : Apart (ntP m) 8 (bkP m) 8
  rh : Apart (rowsP m) 8 (hP m) 24
  rf : Apart (rowsP m) 8 (fc m) 40
  hf : Apart (hP m) 24 (fc m) 40
  lbc : Apart (lbP m) 1 (cP m) 16
  coll : Apart (colP m) (16 * colL m) (lP m) 24
  colh : Apart (colP m) (16 * colL m) (hP m) 24
  colhi : 0 < colL m → Apart (colP m) (16 * colL m) (hiP m) (16 * hiL m)
  lh : Apart (lP m) 24 (hP m) 24
  lhi : Apart (lP m) 24 (hiP m) (16 * hiL m)
  hhi : Apart (hP m) 24 (hiP m) (16 * hiL m)
  loc : ∀ t < colL m, 0 < clt m t → Apart (loP m) (16 * loL m) (cpt m t) (8 * clt m t)
  loh : Apart (loP m) (16 * loL m) (hP m) 24
  lohi : Apart (loP m) (16 * loL m) (hiP m) (16 * hiL m)
  ch : ∀ t < colL m, Apart (cpt m t) (8 * clt m t) (hP m) 24
  chi : ∀ t < colL m, 0 < clt m t → Apart (cpt m t) (8 * clt m t) (hiP m) (16 * hiL m)
  bk : bkW m ≠ 0
  n16 : 16 * nA m ≤ 9223372036854775800

/-- A block of `n` bytes allocated since the entry, live. -/
structure Blk (m : MachineData) (d : DataMem) (p : BitVec 64) (n : Nat) : Prop where
  ne : p ≠ 0
  al : p.toNat % 16 = 0
  nw : NoWrap p n
  map : Mapped d p n
  rg : Apart p n base size
  fresh : ∀ i < n, m.dmem.get? (p + BitVec.ofNat 64 i) = none
  lv : live d p = some n

/-- Output slot `b`: `Vec { cap: n, ptr, len: n }`, `ptr` dangling (8) for `n = 0`, else a block of its slots, slot
`t` `slotV b t`. -/
structure Slot (m : MachineData) (d : DataMem) (b : Nat) : Prop where
  cap : word d (outE m b) = nW m
  len : word d (outE m b + BitVec.ofNat 64 16) = nW m
  z : nA m = 0 → slotP m d b = BitVec.ofNat 64 8
  blk : nA m ≠ 0 → Blk m d (slotP m d b) (16 * nA m)
  val : ∀ t < nA m, word128 d (slotP m d b + BitVec.ofNat 64 (16 * t)) = slotV m b t

/-- Slots `s..b` done, their blocks apart. -/
structure Done (m : MachineData) (d : DataMem) (b : Nat) : Prop where
  slot : ∀ b', sOf m ≤ b' → b' < b → Slot m d b'
  ap : ∀ b1 b2, sOf m ≤ b1 → b1 < b2 → b2 < b → nA m ≠ 0 →
    Apart (slotP m d b1) (16 * nA m) (slotP m d b2) (16 * nA m)

/-- The postcondition: every output slot of the range done; every byte outside `XT` as it was; the callee-saved
registers kept. -/
def Post (m m' : MachineData) : Prop :=
  Done m m'.dmem (eOf m) ∧ SameOutside m.dmem m'.dmem (XT m (eOf m)) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-! ## The invariants -/

/-- The frame word at `o`. -/
def fwd (m : MachineData) (d : MachineData) (o : Nat) : BitVec 64 := word d.dmem (G m + BitVec.ofNat 64 o)

/-- What every point keeps, block `b` running or next. -/
structure Bs (m : MachineData) (b : Nat) (d : MachineData) : Prop where
  cf : CallFrame m (G m) (ws m) d
  done : Done m d.dmem b
  frame : SameOutside m.dmem d.dmem (XT m b)

/-- The registers every point past the entry keeps: RSP, the frame's pointers. -/
structure Rg (m : MachineData) (d : MachineData) : Prop where
  rsp : rspOf d = G m + BitVec.ofNat 64 16
  r12 : d.regs.get64 .r12 = G m + BitVec.ofNat 64 264
  r13 : d.regs.get64 .r13 = G m + BitVec.ofNat 64 80

/-- At block `b`'s head (22). -/
structure H22 (k : Nat) (m : MachineData) (b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 22)
  ge : sOf m ≤ b
  lt : b < eOf m
  bs : Bs m b st.data
  rg : Rg m st.data
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 b
  rsi : st.data.regs.get64 .rsi = pP m
  rdx : st.data.regs.get64 .rdx = eW m
  r15 : st.data.regs.get64 .r15 = outP m
  rcx : st.data.regs.get64 .rcx = 9223372036854775801#64

/-- Block `b`'s vector at 16 (`ptr: p, len: n, cap: n`): its block apart from the done slots'. -/
structure Acc (m : MachineData) (b : Nat) (p : BitVec 64) (d : DataMem) : Prop where
  ptr : word d (G m + BitVec.ofNat 64 16) = p
  len : word d (G m + BitVec.ofNat 64 24) = nW m
  cap : word d (G m + BitVec.ofNat 64 32) = nW m
  z : nA m = 0 → p = BitVec.ofNat 64 8
  blk : nA m ≠ 0 → Blk m d p (16 * nA m)
  ap : ∀ b', sOf m ≤ b' → b' < b → nA m ≠ 0 → Apart (slotP m d b') (16 * nA m) p (16 * nA m)

/-- Back from `malloc` (40): the fresh block `p`. -/
structure A40 (k : Nat) (m : MachineData) (b : Nat) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 40)
  ge : sOf m ≤ b
  lt : b < eOf m
  bs : Bs m b st.data
  rg : Rg m st.data
  n0 : nA m ≠ 0
  rax : st.data.regs.get64 .rax = p
  blk : Blk m st.data.dmem p (16 * nA m)
  ap : ∀ b', sOf m ≤ b' → b' < b → Apart (slotP m st.data.dmem b') (16 * nA m) p (16 * nA m)
  w24 : fwd m st.data 24 = nW m
  w128 : fwd m st.data 128 = pP m
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 b
  r15 : st.data.regs.get64 .r15 = outP m
  rbx : st.data.regs.get64 .rbx = eW m
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (16 * nA m)

/-- What a point of block `b`'s rows keeps. -/
structure Bk (m : MachineData) (b : Nat) (p : BitVec 64) (d : MachineData) : Prop where
  ge : sOf m ≤ b
  lt : b < eOf m
  bs : Bs m b d
  rg : Rg m d
  acc : Acc m b p d.dmem
  w104 : fwd m d 104 = outP m
  w120 : fwd m d 120 = eW m
  w128 : fwd m d 128 = pP m

/-- Slot `t'` of the vector: fold indices below `i` and rows below `h` of `i` folded, and row `h` for the slots
below `t`. -/
def VT [XHostV] (m : MachineData) (b i h t : Nat) (p : BitVec 64) (d : DataMem) : Prop :=
  ∀ t' < nA m, word128 d (p + BitVec.ofNat 64 (16 * t')) =
    isv m b i t' ^^^ hs m i h t' ^^^ (if t' < t then term m h t' else 0)

/-- The vector's slots: fold indices below `i` folded. -/
def VI [XHostV] (m : MachineData) (b i : Nat) (p : BitVec 64) (d : DataMem) : Prop :=
  ∀ t < nA m, word128 d (p + BitVec.ofNat 64 (16 * t)) = isv m b i t

/-- The vector zeroed (60): back from `memset`, or past it for `n = 0`. -/
structure A60 (k : Nat) (m : MachineData) (b : Nat) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 60)
  bk : Bk m b p st.data
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 b
  vals : ∀ t < nA m, word128 st.data.dmem (p + BitVec.ofNat 64 (16 * t)) = 0

/-- Back from `block` (68). -/
structure A68 (k : Nat) (m : MachineData) (b : Nat) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 68)
  bk : Bk m b p st.data
  w112 : fwd m st.data 112 = BitVec.ofNat 64 b
  rax : st.data.regs.get64 .rax = loBW m b
  rdx : st.data.regs.get64 .rdx = hiBW m b
  vals : ∀ t < nA m, word128 st.data.dmem (p + BitVec.ofNat 64 (16 * t)) = 0

/-- What a point of a nonempty block's fold indices keeps. -/
structure Rw (m : MachineData) (b : Nat) (p : BitVec 64) (d : MachineData) : Prop where
  bk : Bk m b p d
  w112 : fwd m d 112 = BitVec.ofNat 64 b
  lohi : loB m b < hiB m b
  w152 : fwd m d 152 = rowsP m
  w160 : fwd m d 160 = hiBW m b
  w176 : fwd m d 176 = hP m

/-- At fold index `i`'s head (83). -/
structure I83 (k : Nat) (m : MachineData) (b i : Nat) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 83)
  rw : Rw m b p st.data
  i1 : loB m b ≤ i
  i2 : i < hiB m b
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 i
  rsi : st.data.regs.get64 .rsi = nW m
  r14 : st.data.regs.get64 .r14 = hP m
  vals : VI m b i p st.data.dmem

/-- Fold index `i` done (79). -/
structure E79 (k : Nat) (m : MachineData) (b i : Nat) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 79)
  rw : Rw m b p st.data
  i1 : loB m b ≤ i
  i2 : i < hiB m b
  w168 : fwd m st.data 168 = BitVec.ofNat 64 (i + 1)
  rsi : st.data.regs.get64 .rsi = nW m
  r14 : st.data.regs.get64 .r14 = hP m
  vals : VI m b (i + 1) p st.data.dmem

/-- What a point of fold index `i`'s row `h` keeps. -/
structure Hc (m : MachineData) (b i h : Nat) (p : BitVec 64) (d : MachineData) : Prop where
  rw : Rw m b p d
  i1 : loB m b ≤ i
  i2 : i < hiB m b
  w168 : fwd m d 168 = BitVec.ofNat 64 (i + 1)
  w184 : fwd m d 184 = lP m
  w192 : fwd m d 192 = cP m
  w200 : fwd m d 200 = lbP m
  w208 : fwd m d 208 = h1W m i
  hge : h0 m i ≤ h
  hlt : h < h1 m i

/-- At row `h`'s head (109). -/
structure H109 (k : Nat) (m : MachineData) (b i h : Nat) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 109)
  hc : Hc m b i h p st.data
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 h
  r8 : st.data.regs.get64 .r8 = lP m
  rsi : st.data.regs.get64 .rsi = nW m
  r14 : st.data.regs.get64 .r14 = hP m
  vals : VT m b i h 0 p st.data.dmem

/-- What a point of row `h`'s column loop keeps, at slot `t`. -/
structure Tc (m : MachineData) (b i h t : Nat) (p : BitVec 64) (d : MachineData) : Prop where
  hc : Hc m b i h p d
  w216 : fwd m d 216 = z0W m h <<< 3
  rdi : d.regs.get64 .rdi = BitVec.ofNat 64 (h + 1)
  rbp : d.regs.get64 .rbp = BitVec.ofNat 64 h
  r8 : d.regs.get64 .r8 = lP m
  r9 : d.regs.get64 .r9 = z0W m h
  r10 : d.regs.get64 .r10 = BitVec.ofNat 64 (nz m)
  r11 : d.regs.get64 .r11 = colP m - 16#64
  rsi : d.regs.get64 .rsi = nW m
  r14 : d.regs.get64 .r14 = hP m
  rbx : d.regs.get64 .rbx = BitVec.ofNat 64 t
  vals : VT m b i h t p d.dmem

/-- At slot `t`'s test (132). -/
structure T132 (k : Nat) (m : MachineData) (b i h t : Nat) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 132)
  tc : Tc m b i h t p st.data
  t2 : t ≤ nz m
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (nz m)
  rax : st.data.regs.get64 .rax = colP m + BitVec.ofNat 64 (16 * t) - 16#64

/-- At slot `t`'s turn (135), past the test. -/
structure T135 (k : Nat) (m : MachineData) (b i h t : Nat) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 135)
  tc : Tc m b i h t p st.data
  t2 : t < nz m
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (nz m)
  rax : st.data.regs.get64 .rax = colP m + BitVec.ofNat 64 (16 * t) - 16#64

/-- The slots saved across `field::mul` (written at 147). -/
structure Sv (m : MachineData) (h : Nat) (d : MachineData) : Prop where
  w224 : fwd m d 224 = colP m - 16#64
  w232 : fwd m d 232 = BitVec.ofNat 64 (nz m)
  w240 : fwd m d 240 = z0W m h
  w248 : fwd m d 248 = BitVec.ofNat 64 h

/-- At term `j` of column `t`'s row `h` (160): the first `j` terms summed. -/
structure T160 (k : Nat) (m : MachineData) (b i h t j : Nat) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 160)
  hc : Hc m b i h p st.data
  sv : Sv m h st.data
  w216 : fwd m st.data 216 = z0W m h <<< 3
  w256 : fwd m st.data 256 = loP m
  t2 : t < nz m
  hit : z0 m h < clt m t
  j2 : j < cnt m h t
  rdi : st.data.regs.get64 .rdi = cpt m t + (z0W m h <<< 3)
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (cnt m h t)
  r10 : st.data.regs.get64 .r10 = BitVec.ofNat 64 j
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 t
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (t + 1)
  rdx : st.data.regs.get64 .rdx = uw m h t j 0 0
  r9 : st.data.regs.get64 .r9 = uw m h t j 0 1
  rax : st.data.regs.get64 .rax = uw m h t j 1 0
  r8 : st.data.regs.get64 .r8 = uw m h t j 1 1
  vals : VT m b i h t p st.data.dmem

/-- Back from `field::mul` (244): `mul(hi[h], row)` in RDX:RAX, slot `t`'s address in R15. -/
structure A244 (k : Nat) (m : MachineData) (b i h t : Nat) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 244)
  hc : Hc m b i h p st.data
  sv : Sv m h st.data
  w216 : fwd m st.data 216 = z0W m h <<< 3
  t2 : t < nz m
  hit : z0 m h < clt m t
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (t + 1)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 h
  r14 : st.data.regs.get64 .r14 = hP m
  r15 : st.data.regs.get64 .r15 = p + BitVec.ofNat 64 (16 * t)
  rax : st.data.regs.get64 .rax = (prod m h t).extractLsb' 0 64
  rdx : st.data.regs.get64 .rdx = (prod m h t).extractLsb' 64 64
  vals : VT m b i h t p st.data.dmem

/-- The block's fold indices done (254). -/
structure O254 (k : Nat) (m : MachineData) (b : Nat) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 254)
  bk : Bk m b p st.data
  w112 : fwd m st.data 112 = BitVec.ofNat 64 b
  rsi : st.data.regs.get64 .rsi = nW m
  vals : ∀ t < nA m, word128 st.data.dmem (p + BitVec.ofNat 64 (16 * t)) = slotV m b t

end

end X86.Pilot.NC39Model
