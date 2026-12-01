module

public import X86.Pilot.NC37Walks
public import X86.Pilot.TensorModel
public import X86.Pilot.MallocKit

/-!
# The pool task of `induce_basis`' tables: the model and the contract

`induce_basis` (`crates/stable_prover/pcs/src/whir_induce.rs`) maps each query `i` of the task's range `s..e` to
`(low, high)`: `what = novel_basis_at(log_msg_cols, queries[i])` (inlined: `w = queries[i]`, then per `k <= mu`
`what[k] = w * inverse_k`, `w = w^2 + root_k w`, over `xmul::CONSTANTS`), `low = tensor(&what[..lo])` resized to
whole lanes of eight with zeros, `high = tensor(&what[lo..mu])` mapped by `weights[i].mul_base`. The temporaries
(`what`, the second tensor) are freed. The closure: `&log_msg_cols` (0), `queries` (pointer 8, length 16), `&lo`
(24), `weights` (pointer 32, length 40), the output's base (48). An output slot is 48 bytes: `low` then `high`, each
`Vec { cap, ptr, len }`.
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel
open X86.Pilot.XmulXAt (mulF64)

@[expose] public section

/-! ## The inputs -/

def clOf (m : MachineData) : BitVec 64 := reg m .rdi
def sOf (m : MachineData) : Nat := (reg m .rsi).toNat
def eOf (m : MachineData) : Nat := (reg m .rdx).toNat
def cw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 o)
/-- `&log_msg_cols`, `queries`, `&lo`, `weights`, the output. -/
def muP (m : MachineData) : BitVec 64 := cw m 0
def qP (m : MachineData) : BitVec 64 := cw m 8
def nQ (m : MachineData) : Nat := (cw m 16).toNat
def loP (m : MachineData) : BitVec 64 := cw m 24
def wP (m : MachineData) : BitVec 64 := cw m 32
def nW (m : MachineData) : Nat := (cw m 40).toNat
def outP (m : MachineData) : BitVec 64 := cw m 48
def mu (m : MachineData) : Nat := (word m.dmem (muP m)).toNat
def lo (m : MachineData) : Nat := (word m.dmem (loP m)).toNat
/-- `queries[i]`, word `h` of `weights[i]`. -/
def qv (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (qP m + BitVec.ofNat 64 (8 * i))
def wv (m : MachineData) (i h : Nat) : BitVec 64 := word m.dmem (wP m + BitVec.ofNat 64 (16 * i + 8 * h))

section
variable [XHostV]

/-- `xmul::CONSTANTS.0[k]`: the root, the inverse. -/
def rootW (m : MachineData) (k : Nat) : BitVec 64 := word m.dmem (XmulXAt.T + BitVec.ofNat 64 (16 * k))
def invW (m : MachineData) (k : Nat) : BitVec 64 := word m.dmem (XmulXAt.T + BitVec.ofNat 64 (16 * k + 8))

/-! ## The model -/

/-- `novel_basis_at`'s `w` before step `k`. -/
def wq (m : MachineData) (i : Nat) : Nat → BitVec 64
  | 0 => qv m i
  | k + 1 => mulF64 (wq m i k) (wq m i k) ^^^ mulF64 (wq m i k) (rootW m k)

/-- `what[k]`, and the first `n` of them. -/
def whatV (m : MachineData) (i k : Nat) : BitVec 64 := mulF64 (wq m i k) (invW m k)
def whatL (m : MachineData) (i n : Nat) : List (BitVec 64) := (List.range n).map (whatV m i)

/-- `low`'s length: `2^lo` rounded up to a multiple of eight. -/
def L8 (m : MachineData) : Nat := (2 ^ lo m + 7) / 8 * 8
/-- `low`: the tensor of `what[..lo]`, then zeros. -/
def lowL (m : MachineData) (i : Nat) : List (BitVec 64) :=
  tens (whatL m i (lo m)) ++ List.replicate (L8 m - 2 ^ lo m) 0
/-- `high`'s length `2^(mu - lo)`; the tensor of `what[lo..mu]`. -/
def nH (m : MachineData) : Nat := 2 ^ (mu m - lo m)
def highT (m : MachineData) (i : Nat) : List (BitVec 64) := tens (((whatL m i (mu m)).drop (lo m)))
/-- `high[j]`'s word `h`: `weights[i].mul_base(t[j])`, `reduce(mul_wide(weights[i][h], t[j]))`. -/
def hiW (m : MachineData) (i j h : Nat) : BitVec 64 := mulF64 (wv m i h) ((highT m i).getD j 0)

end

/-! ## The outputs -/

/-- Output slot `i`; `low`'s capacity and pointer, `high`'s pointer, in `d`. -/
def outE (m : MachineData) (i : Nat) : BitVec 64 := outP m + BitVec.ofNat 64 (48 * i)
def capL (m : MachineData) (d : DataMem) (i : Nat) : Nat := (word d (outE m i)).toNat
def ptrL (m : MachineData) (d : DataMem) (i : Nat) : BitVec 64 := word d (outE m i + BitVec.ofNat 64 8)
def ptrH (m : MachineData) (d : DataMem) (i : Nat) : BitVec 64 := word d (outE m i + BitVec.ofNat 64 32)

/-- The frame (region 0): the calls' return slot, the locals, the pushes, the return address. -/
def B (m : MachineData) : BitVec 64 := R 376 m

/-- The caller's words in the frame: the pushes, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(328, reg m .rbx), (336, reg m .r12), (344, reg m .r13), (352, reg m .r14), (360, reg m .r15), (368, reg m .rbp),
    (376, word m.dmem (rspOf m))]

section
variable [XHostV] [AllocModel]

/-- The stack the task and its callees use: `tensor`'s window below its return address, 368 below the entry's. -/
def Wn (m : MachineData) : BitVec 64 := W 664 m

/-- What a run up to query `b` may change: the outputs `s..b`, the registry, the stack, bytes that were no data. -/
def XT (m : MachineData) (b : Nat) (a : BitVec 64) : Prop :=
  InRange (outE m (sOf m)) (48 * (b - sOf m)) a ∨ InRange base size a ∨ InRange (Wn m) (stack + 664) a ∨
    m.dmem.get? a = none

/-- A read-only input: data memory, not wrapping, apart from the stack, the outputs and the registry. -/
structure Ro (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem a n
  nw : NoWrap a n
  w : Apart a n (Wn m) (stack + 672)
  o : Apart a n (outE m (sOf m)) (48 * (eOf m - sOf m))
  g : Apart a n base size

/-- **The precondition**: the stack (`tensor`'s window up to the return address), aligned as at a call; the range
inside `queries` and `weights` (the bounds checks' traps excluded); `lo <= log_msg_cols < 64` (`CONSTANTS`' slice and
`what[lo..]`), both tensors' lengths below `2^59` (`tensor`'s precondition); the outputs; the closure, the cells, the
queries, the weights and `CONSTANTS` read-only, those a walk reads together apart; `CONSTANTS` below `2^32` (`movl`). -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 664 m
  al : (rspOf m).toNat % 16 = 8
  se : sOf m ≤ eOf m
  eq : eOf m ≤ nQ m
  ew : eOf m ≤ nW m
  mu64 : mu m < 64
  lm : lo m ≤ mu m
  lo59 : lo m < 59
  h59 : mu m - lo m < 59
  oMap : Mapped m.dmem (outE m (sOf m)) (48 * (eOf m - sOf m))
  oNw : NoWrap (outE m (sOf m)) (48 * (eOf m - sOf m))
  oW : Apart (outE m (sOf m)) (48 * (eOf m - sOf m)) (Wn m) (stack + 672)
  oG : Apart (outE m (sOf m)) (48 * (eOf m - sOf m)) base size
  cl : Ro m (clOf m) 56
  muR : Ro m (muP m) 8
  loR : Ro m (loP m) 8
  qR : Ro m (qP m) (8 * eOf m)
  wR : Ro m (wP m) (16 * eOf m)
  tR : Ro m XmulXAt.T 1024
  ml : Apart (muP m) 8 (loP m) 8
  mq : Apart (muP m) 8 (qP m) (8 * eOf m)
  tl : Apart XmulXAt.T 1024 (loP m) 8
  t32 : XmulXAt.T.toNat < 2 ^ 32

/-- A block of `n` bytes allocated since the entry, live. -/
structure Blk (m : MachineData) (d : DataMem) (p : BitVec 64) (n : Nat) : Prop where
  ne : p ≠ 0
  nw : NoWrap p n
  map : Mapped d p n
  rg : Apart p n base size
  fresh : ∀ i < n, m.dmem.get? (p + BitVec.ofNat 64 i) = none
  lv : live d p = some n

/-- Output slot `i`: `low` a `Vec { cap, ptr, len: L8 }` over a block of its capacity holding `lowL m i`; `high` a
`Vec { cap: nH, ptr, len: nH }` over a block holding `hiW m i`; the blocks apart. -/
structure Slot (m : MachineData) (d : DataMem) (i : Nat) : Prop where
  c63 : capL m d i * 8 < 2 ^ 63
  lcap : L8 m ≤ capL m d i
  lblk : Blk m d (ptrL m d i) (capL m d i * 8)
  llen : word d (outE m i + BitVec.ofNat 64 16) = BitVec.ofNat 64 (L8 m)
  lval : vals d (ptrL m d i) (L8 m) = lowL m i
  hcap : word d (outE m i + BitVec.ofNat 64 24) = BitVec.ofNat 64 (nH m)
  hblk : Blk m d (ptrH m d i) (nH m * 16)
  hlen : word d (outE m i + BitVec.ofNat 64 40) = BitVec.ofNat 64 (nH m)
  hval : ∀ j < nH m, ∀ h < 2, word d (ptrH m d i + BitVec.ofNat 64 (16 * j + 8 * h)) = hiW m i j h
  lh : Apart (ptrL m d i) (capL m d i * 8) (ptrH m d i) (nH m * 16)

/-- Slot `i`'s blocks. -/
def bk (m : MachineData) (d : DataMem) (i : Nat) : List (BitVec 64 × Nat) :=
  [(ptrL m d i, capL m d i * 8), (ptrH m d i, nH m * 16)]

/-- Slots `s..b` done, their blocks apart. -/
structure Done (m : MachineData) (d : DataMem) (b : Nat) : Prop where
  slot : ∀ i, sOf m ≤ i → i < b → Slot m d i
  ap : ∀ i1 i2, sOf m ≤ i1 → i1 < i2 → i2 < b → ∀ x ∈ bk m d i1, ∀ y ∈ bk m d i2,
    Apart x.1 x.2 y.1 y.2

/-- **The postcondition**: every slot of the range done; every byte outside `XT` as it was; the registry kept at the
entry's data memory; the callee-saved registers and data memory kept. -/
def Post (m m' : MachineData) : Prop :=
  Done m m'.dmem (eOf m) ∧ SameOutside m.dmem m'.dmem (XT m (eOf m)) ∧
    (∀ a, (m.dmem.get? a).isSome → live m'.dmem a = live m.dmem a) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

end

end X86.Pilot.NC37Model
