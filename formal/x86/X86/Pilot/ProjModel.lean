module

public import X86.Pilot.TWPModel
public import X86.Pilot.DispatchAlloc
public import X86.Code.F.New_call_77bcc9ac

/-!
# `stack_open::basis::Terms::project` (`Project`): the model and the contract

`Terms::project(n, s, sequences)` (`crates/stable_prover/pcs/src/stack_open/basis.rs`): `row = n_terms` (`Terms` words
16 and 64, `claims.len() + 128 rings.len()`), `n_blocks = 2 ^ (lane_vars - 6)` (the byte at 72), `n_sequences = n s`,
`per = ceil(n_blocks / ceil(128 / max(n_sequences, 1)))`, `n_ranges = ceil(n_blocks / per)`; the parts
(`n_sequences n_ranges` vectors of 24 bytes, `__rust_alloc`, the dangling 8 when empty) from
`dispatch(n_sequences n_ranges, New_call_35, &closure)`; `rows = vec![ZERO; n_sequences row]` (`from_elem`); each task's
part added (XOR) into its sequence's row; each part's buffer freed, then the parts. Arguments: RDI the result's
`Vec`, RSI `&Terms`, RDX `n`, RCX `s`, R8 `&Sequences`.

The task (`New_call_35`) is another function's: as for `write_pairs` (`TWP.Ix`), the contract is over an abstract
per-task semantics `PIx` (its stack, inputs, requirement, word `i` of task `t`'s part `val`) and takes the task's
contract as `TaskSpec`, over `DispatchAlloc`'s allocating families: each task leaves a fresh live vector of `row`
values. The result's word `2 (q row + j) + h` is the XOR over the sequence's ranges `k < n_ranges` of word `2 j + h`
of task `q n_ranges + k`'s part.
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.Pilot.TWP (xsR)

@[expose] public section

/-! ## The arguments and the counts -/

def resP (m : MachineData) : BitVec 64 := reg m .rdi
def tmP (m : MachineData) : BitVec 64 := reg m .rsi
def sqP (m : MachineData) : BitVec 64 := reg m .r8

/-- `row`, as the binary computes it. -/
def rowW (m : MachineData) : BitVec 64 :=
  word m.dmem (tmP m + BitVec.ofNat 64 16) + word m.dmem (tmP m + BitVec.ofNat 64 64) * BitVec.ofNat 64 128
def row (m : MachineData) : Nat := (rowW m).toNat

/-- `lane_vars`, `n_blocks = 2 ^ (lane_vars - 6)` (a shift by the byte plus 58, modulo 64). -/
def laneV (m : MachineData) : Nat := ((m.dmem.get? (tmP m + BitVec.ofNat 64 72)).getD 0).toNat
def nB (m : MachineData) : Nat := 2 ^ ((laneV m + 58) % 64)

def nSeq (m : MachineData) : Nat := (reg m .rdx).toNat * (reg m .rcx).toNat

/-- `a.div_ceil(b)`. -/
def cdiv (a b : Nat) : Nat := (a + b - 1) / b

def tpb (m : MachineData) : Nat := cdiv 128 (max (nSeq m) 1)
def per (m : MachineData) : Nat := cdiv (nB m) (tpb m)
def nR (m : MachineData) : Nat := cdiv (nB m) (per m)
/-- The tasks. -/
def tot (m : MachineData) : Nat := nR m * nSeq m

/-- The frame's base: the calls' return slot, 160 below the entry's RSP. -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 160

/-- **The task's per-task semantics**: its stack, its inputs (at `project`'s entry), what it requires of the entry,
word `i` of task `t`'s part. -/
structure PIx where
  S : Nat
  ro : MachineData → BitVec 64 → Prop
  req : MachineData → Prop
  val : MachineData → Nat → Nat → BitVec 64

/-- Word `2 j + h` of sequence `q`'s row: its ranges' parts added. -/
def rowV (X : PIx) (m : MachineData) (q i : Nat) : BitVec 64 := xsR (fun k => X.val m (q * nR m + k) i) 0 (nR m)

section
variable [AllocModel]

/-! ## The dispatch family -/

/-- Part `b`'s capacity and pointer in `d`, the parts at `p`. -/
def pcap (d : DataMem) (p : BitVec 64) (b : Nat) : BitVec 64 := word d (p + BitVec.ofNat 64 (24 * b))
def pptr (d : DataMem) (p : BitVec 64) (b : Nat) : BitVec 64 := word d (p + BitVec.ofNat 64 (24 * b + 8))

/-- Part `b` at the parts `p` in `d`, its buffer not data memory in `d0`: `Vec { cap, ptr, len: row }`, its buffer fresh
and live for a nonzero capacity, word `i` task `b`'s value. -/
structure PSlot (X : PIx) (m : MachineData) (d0 d : DataMem) (p : BitVec 64) (b : Nat) : Prop where
  len : word d (p + BitVec.ofNat 64 (24 * b + 16)) = rowW m
  cap : row m ≤ (pcap d p b).toNat
  c63 : (pcap d p b).toNat * 16 < 2 ^ 63
  blk : pcap d p b ≠ 0 → pptr d p b ≠ 0 ∧ Fresh d0 d (pptr d p b) (16 * (pcap d p b).toNat) ∧
    live d (pptr d p b) = some (16 * (pcap d p b).toNat)
  val : ∀ i < 2 * row m, word d (pptr d p b + BitVec.ofNat 64 (8 * i)) = X.val m b i

/-- Parts `b1 < b2` in `s..e` with buffers: apart. -/
def PAp (d : DataMem) (p : BitVec 64) (s e : Nat) : Prop :=
  ∀ b1 b2, s ≤ b1 → b1 < b2 → b2 < e → pcap d p b1 ≠ 0 → pcap d p b2 ≠ 0 →
    Apart (pptr d p b1) (16 * (pcap d p b1).toNat) (pptr d p b2) (16 * (pcap d p b2).toNat)

/-- **The task family** for the entry `m` and the parts at `p`: the frame's counts and the closure, the task's inputs;
range `s..e`'s parts; each part's vector, distinct parts' buffers apart. -/
def fam (X : PIx) (m : MachineData) (p : BitVec 64) : Family where
  S := X.S
  ro := fun _ a => InRange (B m + BitVec.ofNat 64 24) 88 a ∨ X.ro m a
  out := fun _ s e a => InRange (p + BitVec.ofNat 64 (24 * s)) (24 * (e - s)) a
  post := fun _ s e m1 m1' => (∀ b, s ≤ b → b < e → PSlot X m m1.dmem m1'.dmem p b) ∧ PAp m1'.dmem p s e

/-! ## The contract -/

/-- The stack: `Z` bytes below the entry's RSP (the frame's 160, `from_elem`'s 296, `dispatch`'s `D`, the task's, the
allocator's). -/
def Z (D : Nat) (X : PIx) : Nat := stack + D + X.S + 456
def K (D : Nat) (X : PIx) (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (Z D X)

/-- What may change: the stack below the return address, the registry, what was not data memory. -/
def Fr (D : Nat) (X : PIx) (m : MachineData) (a : BitVec 64) : Prop :=
  InRange (K D X m) (Z D X) a ∨ InRange base size a ∨ m.dmem.get? a = none

/-- The words the task reads, at offsets from `B`: the counts and the closure. -/
def clW (m : MachineData) (p : BitVec 64) : List (Nat × BitVec 64) :=
  [(24, BitVec.ofNat 64 (nR m)), (32, reg m .rcx), (40, BitVec.ofNat 64 (nB m)), (48, BitVec.ofNat 64 (per m)),
    (56, B m + BitVec.ofNat 64 24), (64, B m + BitVec.ofNat 64 48), (72, B m + BitVec.ofNat 64 40), (80, tmP m),
    (88, sqP m), (96, B m + BitVec.ofNat 64 32), (104, p)]

variable [XHostV]

/-- **At `dispatch`'s entry** `md` from `project`'s entry `m`: RSP at `B`, the tasks of `New_call_35` over the closure
at `B + 56`, the frame's words, the parts fresh and live, the rest outside the stack, the registry and what was not
data memory as at the entry, every byte of the entry still data memory; DF clear. -/
structure DAt (D : Nat) (X : PIx) (m : MachineData) (p : BitVec 64) (md : MachineData) : Prop where
  rsp : rspOf md = B m
  n : nOf md = tot m
  call : callOf md = Labels.label X86.Code.F.New_call_77bcc9ac.sym
  data : dataOf md = B m + BitVec.ofNat 64 56
  words : ∀ w ∈ clW m p, word md.dmem (B m + BitVec.ofNat 64 w.1) = w.2
  parts : 0 < tot m → p ≠ 0 ∧ Fresh m.dmem md.dmem p (24 * tot m) ∧ live md.dmem p = some (24 * tot m)
  lv : ∀ a, (m.dmem.get? a).isSome → live md.dmem a = live m.dmem a
  same : SameOutside m.dmem md.dmem (Fr D X m)
  kept : Kept m.dmem md.dmem
  df : md.df = false

/-- **The precondition**: the stack (`Z` bytes and the return address) data memory, not wrapping, apart from the
registry, aligned as at a call; the result's 24 bytes and `Terms`' first 73 data memory, not wrapping, apart from the
stack and the registry; the counts' bounds (the binary's traps: `n s` and `n_sequences row` without overflow, the parts'
and the rows' capacities); the task's inputs data memory, outside the stack, the result and the registry; the task's
requirement; the task's label below `2 ^ 32`; DF clear. -/
structure Pre (D : Nat) (X : PIx) (m : MachineData) : Prop where
  sp : Z D X ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (K D X m) (Z D X + 8)
  wNw : NoWrap (K D X m) (Z D X + 8)
  wG : Apart (K D X m) (Z D X + 8) base size
  rMap : Mapped m.dmem (resP m) 24
  rNw : NoWrap (resP m) 24
  rK : Apart (resP m) 24 (K D X m) (Z D X + 8)
  rG : Apart (resP m) 24 base size
  tMap : Mapped m.dmem (tmP m) 73
  tNw : NoWrap (tmP m) 73
  tK : Apart (tmP m) 73 (K D X m) (Z D X + 8)
  nsq : nSeq m < 2 ^ 64
  totC : tot m ≤ 384307168202282325
  rowC : 16 * (nSeq m * row m) ≤ 9223372036854775800
  ro : ∀ a, X.ro m a → (m.dmem.get? a).isSome ∧ ¬InRange (K D X m) (Z D X + 8) a ∧ ¬InRange (resP m) 24 a ∧
    ¬InRange base size a
  req : X.req m
  df : m.df = false
  z32 : (Labels.label X86.Code.F.New_call_77bcc9ac.sym).toBitVec.toNat < 2 ^ 32

/-- **The task's contract**, at every dispatch entry `project` makes. -/
def TaskSpec (D : Nat) (X : PIx) : Prop :=
  ∀ m p md, Pre D X m → DAt D X m p md → TasksA (fam X m p) md

/-- The result's capacity and pointer. -/
def capR (m m' : MachineData) : Nat := (word m'.dmem (resP m)).toNat
def ptrR (m m' : MachineData) : BitVec 64 := word m'.dmem (resP m + BitVec.ofNat 64 8)

/-- **The postcondition**: the result is a vector of `n_sequences row` values and capacity at least that, its buffer
(for a nonzero capacity) fresh and live, word `2 (q row + j) + h` the XOR of its sequence's parts' (`rowV`); every
other registry entry at an address that was data memory kept (the parts' buffers freed); every byte outside the
result, the stack, the registry and what was not data memory as it was; `Saved`. -/
def Post (D : Nat) (X : PIx) (m m' : MachineData) : Prop :=
  word m'.dmem (resP m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (nSeq m * row m) ∧ nSeq m * row m ≤ capR m m' ∧
    capR m m' * 16 < 2 ^ 63 ∧
    (capR m m' ≠ 0 → ptrR m m' ≠ 0 ∧ Fresh m.dmem m'.dmem (ptrR m m') (capR m m' * 16) ∧
      live m'.dmem (ptrR m m') = some (capR m m' * 16)) ∧
    (∀ q < nSeq m, ∀ i < 2 * row m,
      word m'.dmem (ptrR m m' + BitVec.ofNat 64 (16 * (q * row m) + 8 * i)) = rowV X m q i) ∧
    (∀ a, a ≠ ptrR m m' → (m.dmem.get? a).isSome → live m'.dmem a = live m.dmem a) ∧
    SameOutside m.dmem m'.dmem (fun a => InRange (resP m) 24 a ∨ Fr D X m a) ∧ Saved m m'

def Ret (D : Nat) (X : PIx) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post D X m st.data

end

end

end X86.Pilot.Proj
