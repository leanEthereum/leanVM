module

public import X86.Pilot.EqTableSerialModel
public import X86.Pilot.FieldMul
public import X86.Code.F.New_call_4da59e2b
public import X86.Cfg.EndStatement

/-!
# `map_collect` for `multilinear::eq_table` (`Stable_parallel_map_collect_3911ab6d`): the contract

`map_collect(1 << r.len(), |i| high[i >> 10] * low[i % low.len()])` (`crates/stable_prover/primitives/src/
multilinear.rs`, `eq_table`'s closure, captured by reference): the output `Vec` in RDI, the count `n` in RSI, `&high`
in RDX, `&low` in RCX (two `Vec<F128>` headers). The result is `Vec { cap: n, ptr, len: n }`, `ptr` a fresh block of
`16 n` bytes, entry `i` the product (`mulEl`, `lanes::x86::mul`'s) of `high[i >> 10]` and `low[i % low.len()]`. The
stack: the wrapper's frame, `dispatch`'s `D` bytes and the allocator's, `Stk (D + 96)`.
-/

namespace X86.Auto.ETW

open X86 X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El mulEl TblAt)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

/-- The output, the count, the two headers. -/
def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def nOf (m : MachineData) : Nat := (reg m .rsi).toNat
def hOf (m : MachineData) : BitVec 64 := reg m .rdx
def lOf (m : MachineData) : BitVec 64 := reg m .rcx

/-- A `Vec<F128>`'s pointer and length at its header `v`. -/
def ptrV (d : DataMem) (v : BitVec 64) : BitVec 64 := word d (v + BitVec.ofNat 64 8)
def lenV (d : DataMem) (v : BitVec 64) : Nat := (word d (v + BitVec.ofNat 64 16)).toNat

/-- Element `i` of the `F128` slice at `p`: its two words. -/
def elV (d : DataMem) (p : BitVec 64) (i : Nat) : El :=
  (word d (p + BitVec.ofNat 64 (16 * i)), word d (p + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8))

/-- Entry `i` of the result: `high[i >> 10] * low[i % low.len()]`. -/
def val (m : MachineData) (i : Nat) : El :=
  mulEl (elV m.dmem (ptrV m.dmem (hOf m)) (i / 1024)) (elV m.dmem (ptrV m.dmem (lOf m)) (i % lenV m.dmem (lOf m)))

/-- The result's block, as the output holds it at the return. -/
def blk (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)

section
variable [XHostV] [AllocModel]

/-- The stack: the wrapper's frame, `dispatch`'s `D` bytes, the allocator's. -/
abbrev Kw (D : Nat) : Nat := D + 96

/-- A range the tasks or the wrapper read: data memory, not wrapping, apart from the stack, the registry and the
output's header. -/
structure In (D : Nat) (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem a n
  nw : NoWrap a n
  w : Apart a n (W (Kw D) m) (stack + Kw D + 8)
  g : Apart a n base size
  o : Apart a n (outOf m) 24

/-- The ranges the tasks read: both headers, both slices, `mul`'s table. -/
def ro (m : MachineData) : List (BitVec 64 × Nat) :=
  [(hOf m, 24), (lOf m, 24), (ptrV m.dmem (hOf m), 16 * lenV m.dmem (hOf m)),
    (ptrV m.dmem (lOf m), 16 * lenV m.dmem (lOf m)), (FieldMul.tableAddr, 16)]

/-- **The precondition**: the stack (`Stk (D + 96)`, aligned as at a call); `0 < n`, `16 n ≤ 2^62`; the output's
header data memory, not wrapping, apart from the stack and the registry; both headers and both slices (`In`); every
`i < n` has `i >> 10 < high.len()`, and `low` is not empty (no bounds trap); `mul`'s table (`G_SPILL`, 16-byte
aligned); the task's label below `2 ^ 32` (`movl`); `dispatch`'s statics apart from the header and what the tasks
read. -/
structure Pre (D : Nat) (m : MachineData) : Prop where
  stk : Stk (Kw D) m
  al : (rspOf m).toNat % 16 = 8
  n0 : 0 < nOf m
  nB : 16 * nOf m ≤ 2 ^ 62
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W (Kw D) m) (stack + Kw D + 8)
  oG : Apart (outOf m) 24 base size
  hH : In D m (hOf m) 24
  hL : In D m (lOf m) 24
  hS : In D m (ptrV m.dmem (hOf m)) (16 * lenV m.dmem (hOf m))
  lS : In D m (ptrV m.dmem (lOf m)) (16 * lenV m.dmem (lOf m))
  hB : (nOf m - 1) / 1024 < lenV m.dmem (hOf m)
  lB : 0 < lenV m.dmem (lOf m)
  t : In D m FieldMul.tableAddr 16
  tAl : FieldMul.tableAddr.toNat % 16 = 0
  t0 : word m.dmem FieldMul.tableAddr = BitVec.ofNat 64 G0
  t1 : word m.dmem (FieldMul.tableAddr + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1
  z32 : (Labels.label X86.Code.F.New_call_4da59e2b.sym).toBitVec.toNat < 2 ^ 32
  no : Apart X86.End.numThreadsAddr 8 (outOf m) 24
  io : ¬ InRange (outOf m) 24 (X86.End.inTaskAddr m)
  it : ∀ x ∈ ro m, ¬ InRange x.1 x.2 (X86.End.inTaskAddr m)

/-- **The postcondition**: the output is `Vec { cap: n, ptr, len: n }`, `ptr` a fresh 16-byte aligned block of `16 n`
bytes added to the registry, holding `val`; every byte outside the output's header, the block, the registry and the
stack as it was; `Saved`. -/
def Post (D : Nat) (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = BitVec.ofNat 64 (nOf m) ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (nOf m) ∧
    blk m m' ≠ 0 ∧ (blk m m').toNat % 16 = 0 ∧ Fresh m.dmem m'.dmem (blk m m') (16 * nOf m) ∧
    Adds m.dmem m'.dmem (blk m m') (16 * nOf m) ∧ TblAt m'.dmem (blk m m') (val m) (nOf m) ∧
    SameOutside m.dmem m'.dmem (fun a => InRange (outOf m) 24 a ∨ InRange (blk m m') (16 * nOf m) a ∨
      InRange base size a ∨ InRange (W (Kw D) m) (stack + Kw D) a) ∧ Saved m m'

end

end

end X86.Auto.ETW
