module

public import X86.Pilot.LayoutOfDefs
public import X86.Spec.CallFrame
public import X86.Code.F.Layout_layout_of_b7fbef7d

/-!
# `cpu::layout::layout_of`: the interface

The body (`Layout_layout_of`, 85 blocks) in four parts, each a hypothesis to prove apart, joined by `spec_of`:

- `EntryOk` (entry to block 5, `.LLayout_layout_of_b7fbef7d_3`): the pushes, `table_logs` (block 1, six unrolled turns),
  `boundary_blocks(false)` and `(true)` (blocks 2, 3), the table order and `count`'s empty header (block 4);
- `TurnOk` (block 5 to block 5 or 42, one table): `Table::padding`; `flushes` (blocks 6 to 25: per static flush
  `memcpy`, the pull's two entries, two `from_iter`s, two pushes with `grow_one`); the read-count columns (blocks 26
  to 35: `__rust_alloc`, a `malloc(32)` per column); three `table_blocks`; `free` of the padding row;
- `KappaOk` (block 42 to block 56, `.LLayout_layout_of_b7fbef7d_16`): `col_kappa_sources`, `__rust_alloc`, `col_kappas`' map
  (blocks 46 to 51), `free` of the sources;
- `FinOk` (block 56 to the return): `placements_of` (the committed kappas with `grow_one`, `stack_offsets`,
  `__rust_alloc`, the placements' loop, three `free`s), the shape, the result's words, the pops.

Frame offsets are from `F m`, RSP inside the body (936 below the entry RSP). At every cut the three `Vec<Block>`
headers (272 `push`, 296 `pull`, 320 `count`) hold the model's blocks so far (`Body`); their buffers are fresh at the
entry, live and apart, and every byte the blocks' contents read lies outside them (`Yc`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Code.F.Layout_layout_of_b7fbef7d (code b5Offset)

@[expose] public section

/-- The frame's base: RSP inside the body. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 936

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(888, reg m .rbx), (896, reg m .r12), (904, reg m .r13), (912, reg m .r14), (920, reg m .r15),
    (928, reg m .rbp), (936, word m.dmem (rspOf m))]

/-- The body's words from block 3 on: the result's pointer (224), `&rows` (128), `log_bytecode` (72), `log_mem`
(232), `taus` (456). -/
def fws (m : MachineData) : List (Nat × BitVec 64) :=
  [(224, outOf m), (128, rowsP m), (72, lbOf m), (232, lmOf m)] ++
    (List.range 6).map fun t => (456 + 8 * t, BitVec.ofNat 64 (tauOf m t))

/-- The three `Vec<Block>` headers. -/
def vH (m : MachineData) : List (BitVec 64) := [F m + 272#64, F m + 296#64, F m + 320#64]

section
variable [AllocModel]

/-- A buffer of the `Vec<Block>` at `v`: dangling for no capacity, else live, fresh at the entry, not wrapping,
apart from the registry, below `isize::MAX`. -/
def BufOk (m : MachineData) (d : DataMem) (v : BitVec 64) : Prop :=
  lenAt d v ≤ capAt d v ∧ capAt d v * 80 < 2 ^ 63 ∧ (capAt d v = 0 → ptrAt d v = 8#64) ∧
    (capAt d v ≠ 0 → ptrAt d v ≠ 0 ∧ live d (ptrAt d v) = some (capAt d v * 80) ∧
      Mapped d (ptrAt d v) (capAt d v * 80) ∧ NoWrap (ptrAt d v) (capAt d v * 80) ∧
      Apart (ptrAt d v) (capAt d v * 80) base size ∧
      ∀ i < capAt d v * 80, m.dmem.get? (ptrAt d v + BitVec.ofNat 64 i) = none)

/-- A byte the blocks' contents may read: fresh at the entry, data memory, off the registry and the buffers. -/
def Yc (m : MachineData) (d : DataMem) (a : BitVec 64) : Prop :=
  m.dmem.get? a = none ∧ (d.get? a).isSome ∧ ¬InRange base size a ∧
    ∀ v ∈ vH m, capAt d v ≠ 0 → ¬InRange (ptrAt d v) (capAt d v * 80) a

/-- **What every cut keeps**, the tables below `n` done: the three vectors hold the model's blocks, their buffers
`BufOk` and pairwise apart; every byte outside `Wr` as at the entry; data memory and the registry's entries at the
entry's data bytes kept. -/
structure Body [XHostV] (m : MachineData) (d : DataMem) (n : Nat) : Prop where
  push : BlocksAt d (Yc m d) (F m + 272#64) (pushOf m n)
  pull : BlocksAt d (Yc m d) (F m + 296#64) (pullOf m n)
  count : BlocksAt d (Yc m d) (F m + 320#64) (countOf m n)
  buf : ∀ v ∈ vH m, BufOk m d v
  ap : ∀ v ∈ vH m, ∀ v' ∈ vH m, v ≠ v' → capAt d v ≠ 0 → capAt d v' ≠ 0 →
    Apart (ptrAt d v) (capAt d v * 80) (ptrAt d v') (capAt d v' * 80)
  fr : SameOutside m.dmem d (Wr m)
  kp : Kept m.dmem d
  lv : ∀ q, (m.dmem.get? q).isSome → live d q = live m.dmem q

/-! ## The cuts -/

variable [XHostV]

/-- `col_kappas`' buffer at `p`: `Option<usize>` entries (tag, value), 16 bytes each, the model's kappas. -/
def KsAt (d : DataMem) (p : BitVec 64) (ks : List (Option (BitVec 64))) : Prop :=
  ∀ j (h : j < ks.length), word d (p + BitVec.ofNat 64 (16 * j)) = (if ks[j].isSome then 1 else 0) ∧
    ∀ v, ks[j] = some v → word d (p + BitVec.ofNat 64 (16 * j + 8)) = v

/-! ## The parts -/

end

end

end X86.Pilot.LayoutOf
