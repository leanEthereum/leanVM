module

public import X86.Pilot.DispatchKit
public import X86.Pilot.ReduceMap
public import X86.Spec.Alloc
public import X86.Code.F.New_call_2f8a699f

/-!
# `keccak_gkr::table::write_pairs` (`Table_write_pairs`): the model and the contract

`write_pairs(summand, source, out, eq)` (`crates/stable_prover/keccak_gkr/src/table.rs`) is
`map_reduce_chunks_mut([out], [2 BITS], ...)` with `fold_reduce` inlined: `n = ceil(len / 3200)` chunks,
`blocks = min(n, 128)` slots of 64 bytes from `malloc(64 blocks)` (the dangling 16 for an empty `out`),
`dispatch(blocks, New_call_6, &closure)`, the slots XORed in block order, the buffer freed, and both accumulators
reduced (`F128Unreduced::reduce`, `ReduceMap.red64` on each half). Arguments: RDI the 32-byte result, RSI `&Summand`,
RDX `&Source`, RCX and R8 `out`, R9 `eq`'s pointer, `eq.len` the word past the return address.

The task (`New_call_6`, `pair_values` per index) is another function's: the contract is over an abstract per-index
semantics `Ix` (its stack, inputs, requirement, the eight words of index `i`'s values `val`, the rows `rows` chunk `i`
holds, local to chunk `i`), and takes the task's contract as `TaskSpec`: at every dispatch entry `DAt` (the closure's
words, the slots, the rest as at the entry), the task meets `fam X m q`'s contract on every range. Block `b` of
range `s..e` folds indices `blk b..blk (b + 1)` (`block(b, n, blocks)`) into slot `b` and writes their chunks.

The result is word-wise: word `j` of the result is `red64` of the XOR over `i < n` of words `2 j` and `2 j + 1` of
the values.
-/

namespace X86.Pilot.TWP

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit
open X86.Pilot.ReduceMap (red64)

@[expose] public section

/-! ## The arguments -/

def resP (m : MachineData) : BitVec 64 := reg m .rdi
def outP (m : MachineData) : BitVec 64 := reg m .rcx
def len (m : MachineData) : Nat := (reg m .r8).toNat
/-- `eq.len`, past the return address. -/
def eqN (m : MachineData) : BitVec 64 := word m.dmem (rspOf m + BitVec.ofNat 64 8)

/-- The chunks `ceil(len / 3200)`, the blocks `min(n, 128)`, block `b`'s first index `b n / blocks`. -/
def nC (m : MachineData) : Nat := (len m + 3199) / 3200
def nT (m : MachineData) : Nat := min (nC m) 128
def blk (m : MachineData) (b : Nat) : Nat := b * nC m / nT m

/-- The frame's base: the calls' return slot, 336 below the entry's RSP. -/
def B0 (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 336

/-- Chunk `i`'s rows: from `3200 i`, and the rows of chunks `i..j`, `16 (min(len, 3200 j) - 3200 i)` bytes. -/
def rowA (m : MachineData) (i : Nat) : BitVec 64 := outP m + BitVec.ofNat 64 (51200 * i)
def rowN (m : MachineData) (i j : Nat) : Nat := 16 * (min (len m) (3200 * j) - 3200 * i)

/-! ## The values -/

/-- The XOR of `f i` for `i < n`. -/
def xsN : Nat → (Nat → BitVec 64) → BitVec 64
  | 0, _ => 0
  | n + 1, f => xsN n f ^^^ f n

/-- The XOR of `f i` for `lo ≤ i < hi`. -/
def xsR (f : Nat → BitVec 64) (lo hi : Nat) : BitVec 64 := xsN (hi - lo) fun j => f (lo + j)

/-- **The task's per-index semantics**: its stack, its inputs (at `write_pairs`' entry), what it requires of the
entry, the eight words of index `i`'s values (two `F128Unreduced`), what chunk `i`'s rows hold, depending on chunk `i`'s
bytes only. -/
structure Ix where
  S : Nat
  ro : MachineData → BitVec 64 → Prop
  req : MachineData → Prop
  val : MachineData → Nat → Nat → BitVec 64
  rows : MachineData → Nat → DataMem → Prop
  loc : ∀ m i (d d' : DataMem), (∀ p, InRange (rowA m i) (rowN m i (i + 1)) p → d'.get? p = d.get? p) →
    rows m i d → rows m i d'

/-- Slot `b`'s word `w`: block `b`'s indices' values XORed. -/
def slotV (X : Ix) (m : MachineData) (b w : Nat) : BitVec 64 :=
  xsR (fun i => X.val m i w) (blk m b) (blk m (b + 1))

/-- Slot `b` at `q` in `d`. -/
def SlotOk (X : Ix) (m : MachineData) (q : BitVec 64) (b : Nat) (d : DataMem) : Prop :=
  ∀ w < 8, word d (q + BitVec.ofNat 64 (64 * b + 8 * w)) = slotV X m b w

/-- The accumulated word `w`: the XOR over every index. -/
def accV (X : Ix) (m : MachineData) (w : Nat) : BitVec 64 := xsR (fun i => X.val m i w) 0 (nC m)

/-! ## The dispatch family -/

/-- **The task family** for the entry `m` and the slots at `q`: the closure's and the frame's words it reads and the
task's inputs; range `s..e`'s slots and its blocks' chunks; slot `b` and chunk `i`'s rows for its blocks and their
indices. -/
def fam (X : Ix) (m : MachineData) (q : BitVec 64) : Family where
  S := X.S
  ro := fun _ p => InRange (B0 m + BitVec.ofNat 64 120) 136 p ∨ X.ro m p
  out := fun _ s e p => InRange (q + BitVec.ofNat 64 (64 * s)) (64 * (e - s)) p ∨
    InRange (rowA m (blk m s)) (rowN m (blk m s) (blk m e)) p
  post := fun _ s e _ m1' => (∀ b, s ≤ b → b < e → SlotOk X m q b m1'.dmem) ∧
    ∀ i, blk m s ≤ i → i < blk m e → X.rows m i m1'.dmem

/-! ## The contract -/

section
variable [AllocModel]

/-- The stack: `Z` bytes below the entry's RSP (the frame's 336, `dispatch`'s `D`, the task's, the allocator's). -/
def Z (D : Nat) (X : Ix) : Nat := stack + D + X.S + 336
def K (D : Nat) (X : Ix) (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (Z D X)

/-- What may change: the stack below the return address, the registry, what was not data memory. -/
def Fr (D : Nat) (X : Ix) (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (K D X m) (Z D X) p ∨ InRange base size p ∨ m.dmem.get? p = none

/-- The words the task reads, at offsets from `B0`: `n`, `blocks`, the captures, the view, the closures. -/
def clW (m : MachineData) (q : BitVec 64) : List (Nat × BitVec 64) :=
  [(120, BitVec.ofNat 64 (nC m)), (128, BitVec.ofNat 64 (nT m)), (136, reg m .rsi), (144, reg m .rdx),
    (152, reg m .r9), (160, eqN m), (168, outP m), (176, BitVec.ofNat 64 3200), (184, reg m .r8),
    (192, BitVec.ofNat 64 (nC m)), (200, B0 m + BitVec.ofNat 64 168), (208, B0 m + BitVec.ofNat 64 136),
    (216, B0 m + BitVec.ofNat 64 23), (224, B0 m + BitVec.ofNat 64 120), (232, B0 m + BitVec.ofNat 64 128),
    (240, B0 m + BitVec.ofNat 64 200), (248, q)]

variable [XHostV]

/-- **At `dispatch`'s entry** `md` from `write_pairs`' entry `m`: RSP at `B0`, `blocks` tasks of `New_call_6` over
the closure at `B0 + 216`, the frame's words, the slots fresh and live, the rest outside the stack, the registry and
what was not data memory as at the entry, every byte of the entry still data memory; DF clear. -/
structure DAt (D : Nat) (X : Ix) (m : MachineData) (q : BitVec 64) (md : MachineData) : Prop where
  rsp : rspOf md = B0 m
  n : nOf md = nT m
  call : callOf md = Labels.label X86.Code.F.New_call_2f8a699f.sym
  data : dataOf md = B0 m + BitVec.ofNat 64 216
  words : ∀ w ∈ clW m q, word md.dmem (B0 m + BitVec.ofNat 64 w.1) = w.2
  slots : 0 < nT m → q ≠ 0 ∧ Fresh m.dmem md.dmem q (64 * nT m) ∧ live md.dmem q = some (64 * nT m)
  same : SameOutside m.dmem md.dmem (Fr D X m)
  kept : Kept m.dmem md.dmem
  df : md.df = false

/-- **The precondition**: the stack (`Z` bytes, the return address and `eq.len`) data memory, not wrapping, apart from
the registry, aligned as at a call; the result's 32 bytes and `out` data memory, not wrapping, apart from the stack,
the registry and each other; the task's inputs data memory, outside the stack and `out`; the task's requirement; the
task's label below `2 ^ 32` (`movl`); DF clear. -/
structure Pre (D : Nat) (X : Ix) (m : MachineData) : Prop where
  sp : Z D X ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (K D X m) (Z D X + 16)
  wNw : NoWrap (K D X m) (Z D X + 16)
  wG : Apart (K D X m) (Z D X + 16) base size
  rMap : Mapped m.dmem (resP m) 32
  rNw : NoWrap (resP m) 32
  rK : Apart (resP m) 32 (K D X m) (Z D X + 16)
  rG : Apart (resP m) 32 base size
  rO : Apart (resP m) 32 (outP m) (16 * len m)
  oMap : Mapped m.dmem (outP m) (16 * len m)
  oNw : NoWrap (outP m) (16 * len m)
  oK : Apart (outP m) (16 * len m) (K D X m) (Z D X + 16)
  oG : Apart (outP m) (16 * len m) base size
  ro : ∀ p, X.ro m p → (m.dmem.get? p).isSome ∧ ¬InRange (K D X m) (Z D X + 16) p ∧
    ¬InRange (outP m) (16 * len m) p
  req : X.req m
  df : m.df = false
  z32 : (Labels.label X86.Code.F.New_call_2f8a699f.sym).toBitVec.toNat < 2 ^ 32

/-- **The task's contract**, at every dispatch entry `write_pairs` makes. -/
def TaskSpec (D : Nat) (X : Ix) : Prop :=
  ∀ m q md, Pre D X m → DAt D X m q md → Tasks (fam X m q) md

/-- **The postcondition**: result word `j` is `red64` of the accumulated words `2 j` and `2 j + 1`; every chunk's rows;
every registry entry at an address that was data memory kept; every byte outside the result, `out`, the stack, the
registry and what was not data memory as it was; `Saved`. -/
def Post (D : Nat) (X : Ix) (m m' : MachineData) : Prop :=
  (∀ j < 4, word m'.dmem (resP m + BitVec.ofNat 64 (8 * j)) = red64 (accV X m (2 * j)) (accV X m (2 * j + 1))) ∧
    (∀ i < nC m, X.rows m i m'.dmem) ∧ (∀ p, (m.dmem.get? p).isSome → live m'.dmem p = live m.dmem p) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (resP m) 32 p ∨ InRange (outP m) (16 * len m) p ∨ Fr D X m p) ∧
    Saved m m'

def Ret (D : Nat) (X : Ix) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post D X m st.data

end

end

end X86.Pilot.TWP
