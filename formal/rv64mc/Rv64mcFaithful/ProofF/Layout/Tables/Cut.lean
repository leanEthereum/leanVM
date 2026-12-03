/-
  Rv64mcFaithful.ProofF.Layout.Tables.Cut

  **The cut predicates of `verifier::layout::tables`** (`Rv64mc.GenF.Verifier.Layout.Tables`, 2,823 instructions;
  `campaign/faithful/maps/tables.md`), frozen in order from the entry, for wave L4's parts. Each cut names, at its
  label, the frame's `sp` and saves, `sret`'s slot, the callee-saved registers the rest of the function reads, the
  frame slots it reads, the ghost heap (the entry's live set and the blocks of the values built so far, each value's
  representation at its place, `Shared/Repr/Layout.lean`), and the Model's value built so far, a prefix of
  `Model.tablesRust`'s computation.

  Frozen here: the entry (`TablesPre`, under `Fx`), `C60` (after label 59), `C152`, `C203`, the side loop's head
  `HS` (label 340), the cell loop's head `HC` (label 369), a cell's end `HD` (label 366), the cuts inside a cell
  (`CV` at 410, `CA0` at 955, `CC0` at 1036, `CC1` at 574 and 859, `CM0` at 681, `CM1` at 738, `CM2` at 806, `HV`
  at 1093), the loops' exit `CX` (label 1166) and `KECCAK`'s table built, `CP` (label 1292); then `CF` (1386, both
  `flushes_arith`), `CS1` (1430), `CS2` (1564, `SET` built), `CD0` (1647, 1756, 1864: `store[0]`'s sum), `CD1`
  (1937), `CD2` (2076, 2148, 2200: `DEREF`'s flushes beside `store`), `CD5` (2303, `DEREF` built), `CJ1` (2357),
  `CJ2` (2458), `CJ3` (2538), `CJ4` (2627), `CJ5` (2686, every table built) and the return `CR` (2820). Where these
  differ from the map's section 6, `maps/tables.md` section 9 says why. `TablesPre` is `TablesC`'s
  (`Shared/Contracts/Layout.lean`).

  Every cut takes `D`, the bound on the ends of the blocks built since the entry and on the allocator's top, as an
  argument: the composition instantiates it with what the run has charged (every allocation `alignSize`d, the frees
  not credited), which needs the peaks of `Flushes::state_derived`, `bytecode` and `counted` (track L2's contracts).

  ## Main definitions

  * `kOperands`, `kf0`, `kf1`, `kSide`, `kSideFold`, `kfSide`, `kfCell`: `flushesKeccakRust`'s prefixes
  * `kLimbs`, `kCount`, `kFlag`, `kAddr`, `kCounter`: one cell's `values`, count, flag, address and counter
  * `Fx`, `Saved`, `HeapAt`, `Base`, `Alc`, `OptUsizeAtH`, `LaneTabs`, `SideTup`, `SideSlots`
  * `TermBufH`, `Cell`, `Vals`, `EBufH`
  * `C60`, `C152`, `C203`, `HS`, `HC`, `HD`, `CV`, `CA0`, `CC0`, `CC1`, `CM0`, `CM1`, `CM2`, `HV`, `CX`, `CP`
  * `tab`, `sOps`, `sF0`, `sF1`, `dGated`, `dS0`, `dS1`, `dPos0`, `dStore`, `dOps`, `dF0`, `dF1`, `jNpc`, `jNfp`,
    `jOps`, `jF0`, `jF2`: the other tables' prefixes
  * `TabAt`, `Kept`, `Fin3`, `OpBuf`, `FormRegH`, `StoreAt`, `Ops`
  * `CF`, `CS1`, `CS2`, `CD0`, `CD1`, `CD2`, `CD5`, `CJ1`, `CJ2`, `CJ3`, `CJ4`, `CJ5`, `CR`

  ## Main results

  * `kfSide_two`, `kfCell_zero`, `kfCell_full`: the prefixes chain to `flushesKeccakRust`
  * `kfCell_succ`: one cell is `counted` of its prefix, address, counter, count and `values`
  * `sF1_full`, `dF1_full`, `jF2_full`: the prefixes chain to `flushesSetRust`, `flushesDerefRust`, `flushesJumpRust`
-/

import Rv64mcFaithful.ProofF.Layout.Defs
import Rv64mcFaithful.ProofF.Shared.Lemmas.Layout
import Rv64mcFaithful.ProofF.Shared.Contracts.Hash
import Rv64mc.GenF.Tmpl.Verifier.Layout.Tables
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)

/-! ## The Model's prefixes of `flushes_keccak` -/

/-- `flushes_keccak`'s twelve operands, `col(c, 0)` for `O_M ++ [O_TAIL, .., OUT_ALL]`. -/
def kOperands : List Form :=
  (KeccakCol.oM ++ [KeccakCol.oTail, KeccakCol.oB8, KeccakCol.oCap, KeccakCol.oOut, KeccakCol.oddIn,
    KeccakCol.oddOut, KeccakCol.outTwo, KeccakCol.outAll]).map (colRust · 0)

/-- After `state_step(PC, FP)` on `Flushes::default()`. -/
def kf0 : Flushes := FlushesRust.stateStep {} KeccakCol.pc KeccakCol.fp

/-- After `bytecode(PC, KECCAK_CNT_BC, OP_KECCAK, operands)`. -/
def kf1 : Flushes := FlushesRust.bytecode kf0 KeccakCol.pc keccakCntBcRust opKeccakRust kOperands

/-- Side `s`'s tuple `(side, lanes, flag, missing)`. -/
def kSide (s : Nat) : Nat × Nat × Nat × Option Nat :=
  if s = 0 then (0, keccakInRust, KeccakCol.oddIn, some KeccakCol.free)
  else (1, keccakOutRust, KeccakCol.oddOut, none)

/-- One side's thirteen cells. -/
def kSideFold (f : Flushes) (x : Nat × Nat × Nat × Option Nat) : Flushes :=
  (List.range keccakCellsRust).foldl (keccakCellRust x.1 x.2.1 x.2.2.1 x.2.2.2) f

/-- **After the first `s` sides.** -/
def kfSide (s : Nat) : Flushes := ((List.range s).map kSide).foldl kSideFold kf1

/-- **After the first `c` cells of side `s`.** -/
def kfCell (s c : Nat) : Flushes :=
  (List.range c).foldl (keccakCellRust (kSide s).1 (kSide s).2.1 (kSide s).2.2.1 (kSide s).2.2.2) (kfSide s)

/-- Cell `c` of side `s`'s two `values` (`limb` of the even and odd lanes, `keccakCellRust`'s `values`). -/
def kLimbs (s c : Nat) : List Form :=
  let x := kSide s
  let lane := fun (l : Option Nat) => l.map (x.2.1 + ·)
  [layoutLimbRust (lane (keccakCellLanesRust false c).1) (lane (keccakCellLanesRust true c).1) x.2.2.1 x.2.2.2,
    layoutLimbRust (lane (keccakCellLanesRust false c).2) (lane (keccakCellLanesRust true c).2) x.2.2.1 x.2.2.2]

/-- Cell `c` of side `s`'s count column. -/
def kCount (s c : Nat) : Nat := keccakCntRust + keccakCellsRust * s + c

/-- Side 1's flag column at cell `c ≥ 1`. -/
def kFlag (c : Nat) : Nat := if c = 1 then KeccakCol.outTwo else KeccakCol.outAll

/-- Cell `c` of side `s`'s address. -/
def kAddr (s c : Nat) : Form := if s = 0 then keccakAddressRust c else prodRust KeccakCol.fp KeccakCol.oOut c

/-- Cell `c` of side `s`'s counter: `col(count, 1)`, or `memory_if`'s sum on side 1 past cell 0. -/
def kCounter (s c : Nat) : Form :=
  if s = 0 ∨ c = 0 then colRust (kCount s c) 1
  else
    addRust (addRust (colRust (kCount s c) 0) (prodRust (kFlag c) (kCount s c) 1))
      (prodRust (kFlag c) (kCount s c) 0)

theorem kfCell_succ (s c : Nat) (hs : s < 2) :
    kfCell s (c + 1) =
      FlushesRust.counted (kfCell s c) [constantRust gen, kAddr s c] (kCounter s c) (kCount s c) (kLimbs s c) := by
  rw [kfCell, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← kfCell]
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  · rfl
  · by_cases hc : c = 0
    · subst hc; rfl
    · simp only [keccakCellRust, kSide, kAddr, kCounter, kCount, kLimbs, kFlag, FlushesRust.memoryIf, hc]
      rfl

theorem kfSide_two : kfSide 2 = flushesKeccakRust := rfl

theorem kfCell_zero (s : Nat) : kfCell s 0 = kfSide s := rfl

theorem kfCell_full (s : Nat) : kfCell s keccakCellsRust = kfSide (s + 1) := by
  simp only [kfCell, kfSide, List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil,
    List.foldl_cons, List.foldl_nil]
  rfl

/-! ## The run's fixed facts and the common part of every cut -/

/-- A frame slot: `sp + o`. -/
abbrev sl (sp : Word) (o : Nat) : Word := sp + BitVec.ofNat 64 o

/-- **The run's fixed facts**: the template and its link, the image's allocator and the constant arrays the code
reads (`O_M` and the `memory_cols` column slices), the stack (`need` bytes below `top`, `sp = top - 0x600`), the
entry's registers `R0` and memory `m0`, the precondition and the ghost allocator at entry. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (need : Nat) (sp : Word)
    (m0 : MachineState) (R0 : Reg → Word) (live : List Hole) (τ : Nat) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  dOM : DataWords env (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) GenF.Verifier.Layout.Tables.d_c32_b0e6f25f_words
  dK : DataWords env (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo) GenF.Verifier.Layout.Tables.d_c16_fd223b85_words
  d7 : DataWords env (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo) GenF.Verifier.Layout.Tables.d_c8_aae89fc0_words
  dV3 : DataWords env (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo) GenF.Verifier.Layout.Tables.d_c16_5ec0616d_words
  d5 : DataWords env (L.d_c8_f13ee6ed.hi + L.d_c8_f13ee6ed.lo) GenF.Verifier.Layout.Tables.d_c8_f13ee6ed_words
  d6 : DataWords env (L.d_c8_23d7f42b.hi + L.d_c8_23d7f42b.lo) GenF.Verifier.Layout.Tables.d_c8_23d7f42b_words
  d7' : DataWords env (L.d_c8_aae89fc0_1.hi + L.d_c8_aae89fc0_1.lo)
    GenF.Verifier.Layout.Tables.d_c8_aae89fc0_1_words
  needLe : GenF.Needs.Verifier.Layout.Tables ≤ need
  stk : env.stackLimit.toNat + need ≤ (sp + 0x600#64).toNat
  al : (sp + 0x600#64).toNat % 16 = 0
  win : WindowsH env (sp + 0x600#64) m0
  hsp : R0 .x2 = sp + 0x600#64
  pre : TablesPre live [] τ R0 m0
  hheap : HeapPre env.alloc live [] τ m0

/-- **The saves** of the prologue (labels 1 to 13): `ra` at `sp + 0x5f8`, then `s0`, `s1`, `s2` to `s11`. -/
def Saved (sp : Word) (R0 : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (sl sp 0x5f8) = R0 .x1 ∧ M.getMem (sl sp 0x5f0) = R0 .x8 ∧ M.getMem (sl sp 0x5e8) = R0 .x9 ∧
    M.getMem (sl sp 0x5e0) = R0 .x18 ∧ M.getMem (sl sp 0x5d8) = R0 .x19 ∧ M.getMem (sl sp 0x5d0) = R0 .x20 ∧
    M.getMem (sl sp 0x5c8) = R0 .x21 ∧ M.getMem (sl sp 0x5c0) = R0 .x22 ∧ M.getMem (sl sp 0x5b8) = R0 .x23 ∧
    M.getMem (sl sp 0x5b0) = R0 .x24 ∧ M.getMem (sl sp 0x5a8) = R0 .x25 ∧ M.getMem (sl sp 0x5a0) = R0 .x26 ∧
    M.getMem (sl sp 0x598) = R0 .x27

/-- **The ghost heap at a cut**: the allocator in memory with live set `lv`, the entry's `live` and the blocks `B`
of the values built so far, none in use at entry, each ending at most `τ + D`, the allocator's top too. -/
def HeapAt (env : EnvH) (live : List Hole) (τ D : Nat) (B : List Hole) (M : MachineState) (g : LHeap)
    (lv : List Hole) : Prop :=
  AllocAt env.alloc M g lv ∧ lv.Perm (B ++ live) ∧ (∀ b ∈ B, b ∉ live ∧ b.stop ≤ τ + D) ∧ g.list.hi ≤ τ + D

/-- **What every cut says**: `sp`, the saves, `sret` at `sp + 0x10`, the ghost heap, the memory written only where
`StepW` of the entry allows (the stack below the entry's `sp`, the allocator and its holes: never the entry's
blocks in use, the caller's stack or the result's slot), the static data and the code. -/
structure Base (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (B : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop where
  hsp : r .x2 = sp
  saved : Saved sp R0 M
  sret : M.getMem (sl sp 0x10) = R0 .x10
  heap : HeapAt env live τ D B M g lv
  frame : FrameW (StepW env live (sp + 0x600#64)) m0 M
  static : env.Static M
  code : M.code = m0.code

/-- The allocator's static in `s1` and its `HoleList` in `s0` (from label 40 on). -/
def Alc (r : Reg → Word) : Prop := r .x9 = 0xa0002008#64 ∧ r .x8 = 0xa0002010#64

/-! ## R0: `state_step`, the operands, `bytecode` -/

/-- **After label 59** (end of T1): `state_step`'s pushes in the `Flushes` at `sp + 0x4c0`; the operands' buffer
(`0x120` bytes) at `s6`, nothing in it yet; `col(O_M[0], 0)` in the scratch slot `sp + 0x2c0`; `s2 = 1`, `s10 = 8`. -/
def C60 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF ob bc, Base env sp R0 m0 live τ D (bF ++ [ob] ++ bc) r M g lv ∧ Alc r ∧ r .x18 = 1#64 ∧ r .x26 = 8#64 ∧
    FlushesAtH M (sl sp 0x4c0) kf0 bF ∧
    ob.addr = (r .x22).toNat ∧ ob.size = alignSize 0x120 ∧ (r .x22).toNat % 8 = 0 ∧
    FormAtH M (sl sp 0x2c0) (colRust 2 0) bc

/-- **After label 151** (end of T2): the buffer's first eight operands `col(2 + k, 0)`, the ninth (`col(10, 0)`) in
the scratch slot; the column constants `s3 = 6`, `s5 = 7`, `s4 = 9`, `s7 = 10` set for R1. -/
def C152 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF ob ebs bc, Base env sp R0 m0 live τ D (bF ++ [ob] ++ ebs.flatten ++ bc) r M g lv ∧ Alc r ∧
    r .x18 = 1#64 ∧ r .x19 = 6#64 ∧ r .x20 = 9#64 ∧ r .x21 = 7#64 ∧ r .x23 = 10#64 ∧ r .x26 = 8#64 ∧
    FlushesAtH M (sl sp 0x4c0) kf0 bF ∧
    ob.addr = (r .x22).toNat ∧ ob.size = alignSize 0x120 ∧ (r .x22).toNat % 8 = 0 ∧
    ArrH GenF.Layouts.Form.byteSize FormAtH M (r .x22) (kOperands.take 8) ebs ∧
    FormAtH M (sl sp 0x2c0) (colRust 10 0) bc

/-- **After `bytecode`** (label 203, end of T3): the `Flushes` `kf1` at `sp + 0x4c0`, the operands moved into it;
the constants R1 stores in the lane tables, `s2 = 1`, `s3 = 6`, `s5 = 7`, `s4 = 9`, `s10 = 8`, `s7` to `s9 = 10` to
`12`, `s11 = 13`. -/
def C203 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF, Base env sp R0 m0 live τ D bF r M g lv ∧ Alc r ∧
    r .x18 = 1#64 ∧ r .x19 = 6#64 ∧ r .x20 = 9#64 ∧ r .x21 = 7#64 ∧ r .x23 = 10#64 ∧ r .x24 = 11#64 ∧
    r .x25 = 12#64 ∧ r .x26 = 8#64 ∧ r .x27 = 13#64 ∧ FlushesAtH M (sl sp 0x4c0) kf1 bF

/-! ## R1 and R2: the lane tables, the side and cell loops -/

/-- **An `Option<usize>` at `a`**: tag `0` for `none`; tag `1` and the value at `a + 8` for `some`. -/
def OptUsizeAtH (M : MachineState) (a : Word) : Option Nat → Prop
  | none => M.getMem a = 0#64
  | some v => M.getMem a = 1#64 ∧ M.getMem (a + 8#64) = BitVec.ofNat 64 v

/-- **`keccak_cell_lanes(false)` and `(true)`** (R1): cell `c`'s pair at `sp + 0x120 + 32 c` and
`sp + 0x2c0 + 32 c`, each `Option` 16 bytes. -/
def LaneTabs (sp : Word) (M : MachineState) : Prop :=
  ∀ c < keccakCellsRust,
    OptUsizeAtH M (sl sp (0x120 + 32 * c)) (keccakCellLanesRust false c).1 ∧
    OptUsizeAtH M (sl sp (0x130 + 32 * c)) (keccakCellLanesRust false c).2 ∧
    OptUsizeAtH M (sl sp (0x2c0 + 32 * c)) (keccakCellLanesRust true c).1 ∧
    OptUsizeAtH M (sl sp (0x2d0 + 32 * c)) (keccakCellLanesRust true c).2

/-- **Side `s`'s tuple** `(side, lanes, flag, missing)` at `sp + 0x470 + 40 s`. -/
def SideTup (sp : Word) (M : MachineState) (s : Nat) : Prop :=
  M.getMem (sl sp (0x470 + 40 * s)) = BitVec.ofNat 64 (kSide s).1 ∧
    M.getMem (sl sp (0x478 + 40 * s)) = BitVec.ofNat 64 (kSide s).2.1 ∧
    M.getMem (sl sp (0x480 + 40 * s)) = BitVec.ofNat 64 (kSide s).2.2.1 ∧
    OptUsizeAtH M (sl sp (0x488 + 40 * s)) (kSide s).2.2.2

/-- **The side's slots** (labels 351 to 364): the next side `s + 1` at `0x18`, the count base `0x41 + 13 s` at
`0x20`, `s` at `0x28`, the `limb` closure's environment (`&lanes` at `0x30`, `lanes` at `0x568`, `flag` at `0x580`,
`missing` at `0x60`). -/
def SideSlots (sp : Word) (M : MachineState) (s : Nat) : Prop :=
  M.getMem (sl sp 0x18) = BitVec.ofNat 64 (s + 1) ∧
    M.getMem (sl sp 0x20) = BitVec.ofNat 64 (keccakCntRust + keccakCellsRust * s) ∧
    M.getMem (sl sp 0x28) = BitVec.ofNat 64 s ∧ M.getMem (sl sp 0x30) = sl sp 0x568 ∧
    M.getMem (sl sp 0x568) = BitVec.ofNat 64 (kSide s).2.1 ∧
    M.getMem (sl sp 0x580) = BitVec.ofNat 64 (kSide s).2.2.1 ∧ OptUsizeAtH M (sl sp 0x60) (kSide s).2.2.2

/-- The loop's constant registers: `s2 = 1`, `s8 = 2`, `s9 = 8`, `s11 = sp + 0x520` (the second `values` slot). -/
def LoopRegs (sp : Word) (r : Reg → Word) : Prop :=
  Alc r ∧ r .x18 = 1#64 ∧ r .x24 = 2#64 ∧ r .x25 = 8#64 ∧ r .x27 = sl sp 0x520

/-- **The side loop's head** (label 340): side `s < 2` next in `a0`, the first `s` sides' cells folded into the
`Flushes` at `sp + 0x4c0`, the lane tables, the tuples of the sides left. -/
def HS (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat) (s : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  s < 2 ∧ ∃ bF, Base env sp R0 m0 live τ D bF r M g lv ∧ LoopRegs sp r ∧ r .x10 = BitVec.ofNat 64 s ∧
    FlushesAtH M (sl sp 0x4c0) (kfSide s) bF ∧ LaneTabs sp M ∧ ∀ t, s ≤ t → t < 2 → SideTup sp M t

/-- **The cell loop's head** (label 369): cell `c < 13` of side `s < 2` next in `s3`, the cells before it folded,
the side's slots, the lane tables, the tuples of the later sides. -/
def HC (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat) (s c : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  s < 2 ∧ c < keccakCellsRust ∧ ∃ bF, Base env sp R0 m0 live τ D bF r M g lv ∧ LoopRegs sp r ∧
    r .x19 = BitVec.ofNat 64 c ∧ FlushesAtH M (sl sp 0x4c0) (kfCell s c) bF ∧ SideSlots sp M s ∧ LaneTabs sp M ∧
    ∀ t, s < t → t < 2 → SideTup sp M t

/-- **A cell's end** (label 366, the back-edges 1153 and 1165): cell `c` of side `s` folded, `c` still in `s3`. -/
def HD (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat) (s c : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  s < 2 ∧ c < keccakCellsRust ∧ ∃ bF, Base env sp R0 m0 live τ D bF r M g lv ∧ LoopRegs sp r ∧
    r .x19 = BitVec.ofNat 64 c ∧ FlushesAtH M (sl sp 0x4c0) (kfCell s (c + 1)) bF ∧ SideSlots sp M s ∧
    LaneTabs sp M ∧ ∀ t, s < t → t < 2 → SideTup sp M t

/-! ## Inside a cell (T6 to T14) -/

/-- **A one-term `Form` whose header is not written yet**: its terms' buffer (one term, 40 bytes) at `p`, owning
`bs`, the buffer's block first, then the monomial's. -/
def TermBufH (M : MachineState) (p : Word) (f : Form) (bs : List Hole) : Prop :=
  ∃ t b bt, f.terms = [t] ∧ bs = b :: bt ∧ b.addr = p.toNat ∧ b.size = alignSize 40 ∧ TermAtH M p t bt

/-- **What every cut inside cell `c` of side `s` says**: `HC`'s facts with the first `n` cells folded and the
temporaries' blocks `Bt` live beside the `Flushes`' (no loop register but `s0`, `s1`, `s2 = 1` and `s3 = c`). -/
def Cell (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (s c n : Nat) (Bt : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  s < 2 ∧ c < keccakCellsRust ∧ ∃ bF, Base env sp R0 m0 live τ D (bF ++ Bt) r M g lv ∧ Alc r ∧
    r .x18 = 1#64 ∧ r .x19 = BitVec.ofNat 64 c ∧ FlushesAtH M (sl sp 0x4c0) (kfCell s n) bF ∧ SideSlots sp M s ∧
    LaneTabs sp M ∧ ∀ t, s < t → t < 2 → SideTup sp M t

/-- **The cell's `values: [Form; 2]`** at `sp + 0x508`, owning `bv`. -/
def Vals (sp : Word) (M : MachineState) (s c : Nat) (bv : List Hole) : Prop :=
  ∃ b0 b1, FormAtH M (sl sp 0x508) ((kLimbs s c).getD 0 {}) b0 ∧ FormAtH M (sl sp 0x520) ((kLimbs s c).getD 1 {}) b1 ∧
    bv = b0 ++ b1

/-- **After the two `limb` calls** (label 410, T6's end and the start of the arms T7, T10, T12; the dispatch 411
to 415 is in each arm's part): the `values`, the count in `s10`. -/
def CV (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat) (s c : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bv, Cell env sp R0 m0 live τ D s c c bv r M g lv ∧ LoopRegs sp r ∧ r .x26 = BitVec.ofNat 64 (kCount s c) ∧
    Vals sp M s c bv

/-- **Side 0's address built** (label 955, T7's end): `keccakAddressRust c` at `sp + 0xc0`. -/
def CA0 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat) (c : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bv ba, Cell env sp R0 m0 live τ D 0 c c (bv ++ ba) r M g lv ∧ LoopRegs sp r ∧
    r .x26 = BitVec.ofNat 64 (kCount 0 c) ∧ Vals sp M 0 c bv ∧ FormAtH M (sl sp 0xc0) (keccakAddressRust c) ba

/-- **After side 0's `counted`** (label 1036, T8's end): cell `c` folded; `memory`'s prefix left to drop, the
`constant(GEN)` at `sp + 0x538` (its terms' buffer also in `s6`, of capacity 1: T9a frees it as 40 bytes) and the
address at `sp + 0x550`; `s9 = 8`. -/
def CC0 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat) (c : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bv bk ba, Cell env sp R0 m0 live τ D 0 c (c + 1) (bv ++ bk ++ ba) r M g lv ∧ r .x25 = 8#64 ∧
    r .x27 = sl sp 0x520 ∧ Vals sp M 0 c bv ∧ FormAtH M (sl sp 0x538) (constantRust gen) bk ∧
    M.getMem (sl sp 0x538) = 1#64 ∧ r .x22 = M.getMem (sl sp 0x540) ∧
    FormAtH M (sl sp 0x550) (keccakAddressRust c) ba

/-- **After side 1's `counted`** (label 574 for cell 0, T10's end; label 859 for the cells past 0, T14's end):
cell `c` folded; the prefix left to drop, `constant(GEN)` at `sp + 0x538` (its terms' buffer in `s7`) and the
address at `sp + 0x550` (in `s6`), both of capacity 1 (T11 frees each terms' buffer as 40 bytes); past cell 0,
`s8 = 2` and `s9 = 8`. -/
def CC1 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat) (c : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bv bk ba, Cell env sp R0 m0 live τ D 1 c (c + 1) (bv ++ bk ++ ba) r M g lv ∧ r .x27 = sl sp 0x520 ∧
    (c ≠ 0 → r .x24 = 2#64 ∧ r .x25 = 8#64) ∧ Vals sp M 1 c bv ∧ FormAtH M (sl sp 0x538) (constantRust gen) bk ∧
    M.getMem (sl sp 0x538) = 1#64 ∧ r .x23 = M.getMem (sl sp 0x540) ∧ FormAtH M (sl sp 0x550) (kAddr 1 c) ba ∧
    M.getMem (sl sp 0x550) = 1#64 ∧ r .x22 = M.getMem (sl sp 0x558)

/-- **Side 1 past cell 0, `col(count, 0)` built** (label 681, T12's end): the address's terms' buffer in `s6`
(no header yet), `col(count, 0)` at `sp + 0xf0`, the flag in `s4`, the count in `s10`. -/
def CM0 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat) (c : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  0 < c ∧ ∃ bv ba bc, Cell env sp R0 m0 live τ D 1 c c (bv ++ ba ++ bc) r M g lv ∧
    r .x20 = BitVec.ofNat 64 (kFlag c) ∧ r .x26 = BitVec.ofNat 64 (kCount 1 c) ∧ Vals sp M 1 c bv ∧
    TermBufH M (r .x22) (kAddr 1 c) ba ∧ FormAtH M (sl sp 0xf0) (colRust (kCount 1 c) 0) bc

/-- **After the first `+` of the counter** (label 738, T13's first half): `col(count, 0) + prod(flag, count, 1)`
at `sp + 0xf0`, the right operand still at `sp + 0x538` (its terms' buffer in `s7`, of capacity 1: T13b frees it as
40 bytes), `min` and `max` of the flag and the count in `s5` and `s4`. -/
def CM1 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat) (c : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  0 < c ∧ ∃ bv ba bc br, Cell env sp R0 m0 live τ D 1 c c (bv ++ ba ++ bc ++ br) r M g lv ∧
    r .x20 = BitVec.ofNat 64 (max (kFlag c) (kCount 1 c)) ∧ r .x21 = BitVec.ofNat 64 (min (kFlag c) (kCount 1 c)) ∧
    r .x26 = BitVec.ofNat 64 (kCount 1 c) ∧ Vals sp M 1 c bv ∧ TermBufH M (r .x22) (kAddr 1 c) ba ∧
    FormAtH M (sl sp 0xf0) (addRust (colRust (kCount 1 c) 0) (prodRust (kFlag c) (kCount 1 c) 1)) bc ∧
    FormAtH M (sl sp 0x538) (prodRust (kFlag c) (kCount 1 c) 1) br ∧ M.getMem (sl sp 0x538) = 1#64 ∧
    r .x23 = M.getMem (sl sp 0x540)

/-- **After the second `+`** (label 806, T13's end): the counter `kCounter 1 c` at `sp + 0xf0`, the right operand
`prod(flag, count, 0)` still at `sp + 0x538` (its terms' buffer in `s7`, of capacity 1: T14 frees it as 40 bytes);
the loop registers back. -/
def CM2 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat) (c : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  0 < c ∧ ∃ bv ba bc br, Cell env sp R0 m0 live τ D 1 c c (bv ++ ba ++ bc ++ br) r M g lv ∧ LoopRegs sp r ∧
    r .x26 = BitVec.ofNat 64 (kCount 1 c) ∧ Vals sp M 1 c bv ∧ TermBufH M (r .x22) (kAddr 1 c) ba ∧
    FormAtH M (sl sp 0xf0) (kCounter 1 c) bc ∧ FormAtH M (sl sp 0x538) (prodRust (kFlag c) (kCount 1 c) 0) br ∧
    M.getMem (sl sp 0x538) = 1#64 ∧ r .x23 = M.getMem (sl sp 0x540)

/-- **The prefix dropped** (label 1093: T9's first half on side 0, T11's end on side 1): only the `values` left
to drop; the loop registers. -/
def HV (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat) (s c : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bv, Cell env sp R0 m0 live τ D s c (c + 1) bv r M g lv ∧ LoopRegs sp r ∧ Vals sp M s c bv

/-- **The loops' exit** (label 1166, T15's entry): `flushes_keccak()`'s value at `sp + 0x4c0`. -/
def CX (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF, Base env sp R0 m0 live τ D bF r M g lv ∧ Alc r ∧ FlushesAtH M (sl sp 0x4c0) flushesKeccakRust bF

/-! ## After the loops (T15 on) -/

/-- **A buffer of `E`s whose `Vec` header is not written yet** (a `table` padding before `vec![..]` takes it):
`es.length` elements at `p`, owning `bs`, the one block of `BufH`. -/
def EBufH (M : MachineState) (p : Word) (es : List (Word × Word)) (bs : List Hole) : Prop :=
  p.toNat + GenF.Layouts.E.byteSize * es.length < 2 ^ 64 ∧ BufH p (GenF.Layouts.E.byteSize * es.length) bs ∧
    ∀ k (h : k < es.length), EAtH M (p + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k)) es[k]

/-- **`KECCAK`'s table built** (label 1292, T15's end): its `Flushes` moved to `sp + 0x30`, its padding row
`keccakPaddingRust` (zeros, `keccak_f` of the zero state at `KECCAK_OUT`) in the buffer at `s3`. -/
def CP (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF bp, Base env sp R0 m0 live τ D (bF ++ bp) r M g lv ∧ Alc r ∧
    FlushesAtH M (sl sp 0x30) flushesKeccakRust bF ∧ EBufH M (r .x19) (keccakPaddingRust.map Model.limbs) bp

/-! ## The other tables' Model prefixes (`flushes_set`, `flushes_deref`, `flushes_jump`) -/

/-- Table `k` of `tablesRust` (`XOR`, `MUL`, `SET`, `DEREF`, `JUMP`, `KECCAK`). -/
def tab (k : Nat) : TableRust := tablesRust.getD k default

/-- `flushes_set`'s operands. -/
def sOps : List Form :=
  [colRust SetCol.o 0, colRust (SetCol.k.getD 0 0) 0, colRust (SetCol.k.getD 1 0) 0, constantRust 0, constantRust 0]

/-- `flushes_set` after `state_step`. -/
def sF0 : Flushes := FlushesRust.stateStep {} SetCol.pc SetCol.fp

/-- `flushes_set` after `bytecode`. -/
def sF1 : Flushes := FlushesRust.bytecode sF0 SetCol.pc SetCol.cntBc 2 sOps

/-- `flushes_deref`'s `gated(lane)`. -/
def dGated (lane : Nat) : List Form :=
  [colRust lane 0, prodRust DerefCol.fPc lane 0, prodRust DerefCol.fFp lane 0]

/-- The summands of `store[0]`. -/
def dS0 : List Form :=
  dGated (DerefCol.v3.getD 0 0) ++ [prodRust DerefCol.fPc DerefCol.pc 2, prodRust DerefCol.fFp DerefCol.fp 0]

/-- The summands of `store[1]`. -/
def dS1 : List Form := dGated (DerefCol.v3.getD 1 0)

/-- Where the code builds `dS0`'s summands (frame offsets). -/
def dPos0 : List Nat := [0x120, 0x138, 0x150, 0x508, 0x520]

/-- `flushes_deref`'s `store`. -/
def dStore : List Form := [formSumRust dS0, formSumRust dS1]

/-- `flushes_deref`'s operands. -/
def dOps : List Form :=
  [colRust DerefCol.o1 0, colRust DerefCol.o2 0, colRust DerefCol.o3 0, colRust DerefCol.fPc 0,
    colRust DerefCol.fFp 0]

/-- `flushes_deref` after `state_step`. -/
def dF0 : Flushes := FlushesRust.stateStep {} DerefCol.pc DerefCol.fp

/-- `flushes_deref` after `bytecode`. -/
def dF1 : Flushes := FlushesRust.bytecode dF0 DerefCol.pc DerefCol.cntBc 3 dOps

/-- `flushes_jump`'s `next_pc`. -/
def jNpc : Form :=
  addRust (addRust (prodRust JumpCol.b JumpCol.vPc 0) (prodRust JumpCol.b JumpCol.pc 1)) (colRust JumpCol.pc 1)

/-- `flushes_jump`'s `next_fp`. -/
def jNfp : Form :=
  addRust (addRust (prodRust JumpCol.b JumpCol.vFp 0) (prodRust JumpCol.b JumpCol.fp 0)) (colRust JumpCol.fp 0)

/-- `flushes_jump`'s operands. -/
def jOps : List Form :=
  [colRust JumpCol.oC 0, colRust JumpCol.oD 0, colRust JumpCol.oF 0, constantRust 0, constantRust 0]

/-- `flushes_jump` after `state_derived`. -/
def jF0 : Flushes := FlushesRust.stateDerived {} JumpCol.pc JumpCol.fp jNpc jNfp

/-- `flushes_jump` after `bytecode` and the first `memory_cols`. -/
def jF2 : Flushes :=
  FlushesRust.memoryCols (FlushesRust.bytecode jF0 JumpCol.pc JumpCol.cntBc 4 jOps)
    (prodRust JumpCol.fp JumpCol.oC 0) JumpCol.cntC [JumpCol.vCond]

theorem sF1_full : FlushesRust.memoryCols sF1 (prodRust SetCol.fp SetCol.o 0) SetCol.cnt SetCol.k = flushesSetRust :=
  rfl

theorem dF1_full :
    FlushesRust.memoryCols
      (FlushesRust.memory (FlushesRust.memoryCols dF1 (prodRust DerefCol.fp DerefCol.o1 0) DerefCol.cntPtr
        [DerefCol.ptr]) (prodRust DerefCol.ptr DerefCol.o2 0) DerefCol.cntTarget dStore)
      (prodRust DerefCol.fp DerefCol.o3 0) DerefCol.cntLocal DerefCol.v3 = flushesDerefRust := rfl

theorem jF2_full :
    FlushesRust.memoryCols (FlushesRust.memoryCols jF2 (prodRust JumpCol.fp JumpCol.oD 0) JumpCol.cntD [JumpCol.vPc])
      (prodRust JumpCol.fp JumpCol.oF 0) JumpCol.cntF [JumpCol.vFp] = flushesJumpRust := rfl

/-! ## The finished tables (T16 to T32) -/

/-- **A finished table** but its `Vec` headers: its flushes at `fa`, its padding row in the buffer at `pa`. -/
def TabAt (M : MachineState) (fa pa : Word) (t : TableRust) (bs : List Hole) : Prop :=
  ∃ b1 b2, FlushesAtH M fa t.flushes b1 ∧ EBufH M pa (t.padding.map Model.limbs) b2 ∧ bs = b1 ++ b2

/-- **Kept from label 1305 to the end**: the result's buffer (`0x1e0` bytes, nothing in it yet) at `s5`, its block
first in `bs`, and `KECCAK`'s table (flushes at `sp + 0x30`, padding at `s3`). -/
def Kept (sp : Word) (r : Reg → Word) (M : MachineState) (bs : List Hole) : Prop :=
  ∃ b bk, b.addr = (r .x21).toNat ∧ b.size = alignSize 0x1e0 ∧ (r .x21).toNat % 8 = 0 ∧
    TabAt M (sl sp 0x30) (r .x19) (tab 5) bk ∧ bs = b :: bk

/-- **`XOR`, `MUL`, `SET` finished** (from label 1560): flushes at `sp + 0x60`, `0x90`, `0xc0`, the paddings'
pointers at `sp + 0x28`, `0x20`, `0x18`. -/
def Fin3 (sp : Word) (M : MachineState) (bs : List Hole) : Prop :=
  ∃ b0 b1 b2, TabAt M (sl sp 0x60) (M.getMem (sl sp 0x28)) (tab 0) b0 ∧
    TabAt M (sl sp 0x90) (M.getMem (sl sp 0x20)) (tab 1) b1 ∧
    TabAt M (sl sp 0xc0) (M.getMem (sl sp 0x18)) (tab 2) b2 ∧ bs = b0 ++ b1 ++ b2

/-- **An operands' buffer, nothing in it yet**: one block of `alignSize 0x78` bytes at `p` (five `Form`s). -/
def OpBuf (p : Word) (b : Hole) : Prop := b.addr = p.toNat ∧ b.size = alignSize 0x78 ∧ p.toNat % 8 = 0

/-- **After both `flushes_arith`** (label 1386, T16's end): `XOR`'s and `MUL`'s tables, their paddings in `s8`,
`s9`; `Flushes::default()` at `sp + 0x120` (`SET`'s); `s7 = sp + 0x520`. -/
def CF (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK b0 b1, Base env sp R0 m0 live τ D (bK ++ b0 ++ b1) r M g lv ∧ Alc r ∧ r .x23 = sl sp 0x520 ∧
    Kept sp r M bK ∧ TabAt M (sl sp 0x60) (r .x24) (tab 0) b0 ∧ TabAt M (sl sp 0x90) (r .x25) (tab 1) b1 ∧
    FlushesAtH M (sl sp 0x120) {} []

/-- **`SET`'s `state_step` and three operands** (label 1430, T17's end): `sF0` at `sp + 0x120`, the operands'
buffer at `s4`, `col(O, 0)`, `col(K[0], 0)`, `col(K[1], 0)` at `sp + 0x4c0`, `0x508`, `0x538`. -/
def CS1 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK b0 b1 bF ob c0 c1 c2, Base env sp R0 m0 live τ D (bK ++ b0 ++ b1 ++ bF ++ [ob] ++ c0 ++ c1 ++ c2) r M g lv ∧
    Alc r ∧ r .x23 = sl sp 0x520 ∧ Kept sp r M bK ∧ TabAt M (sl sp 0x60) (r .x24) (tab 0) b0 ∧
    TabAt M (sl sp 0x90) (r .x25) (tab 1) b1 ∧ FlushesAtH M (sl sp 0x120) sF0 bF ∧ OpBuf (r .x20) ob ∧
    FormAtH M (sl sp 0x4c0) (sOps.getD 0 {}) c0 ∧ FormAtH M (sl sp 0x508) (sOps.getD 1 {}) c1 ∧
    FormAtH M (sl sp 0x538) (sOps.getD 2 {}) c2

/-- **`SET`'s table built** (label 1564, T18's end): `Fin3`; `s2 = 8`, `s7 = sp + 0x520`. -/
def CS2 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT, Base env sp R0 m0 live τ D (bK ++ bT) r M g lv ∧ Alc r ∧ r .x18 = 8#64 ∧ r .x23 = sl sp 0x520 ∧
    Kept sp r M bK ∧ Fin3 sp M bT

/-- **`store[0]`'s sum after `k` summands** (`k = 1`, `3`, `5`: labels 1647, 1756, 1864; T19's to T21's ends): the
accumulator at `sp + 0x460`, the summands left at their `dPos0` slots; `s8 = sp + 0x478` (the operand's slot). -/
def CD0 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat) (k : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  (k = 1 ∨ k = 3 ∨ k = 5) ∧ ∃ (bK bT bA : List Hole) (ebs : List (List Hole)),
    Base env sp R0 m0 live τ D (bK ++ bT ++ bA ++ ebs.flatten) r M g lv ∧ Alc r ∧ r .x24 = sl sp 0x478 ∧
    (k = 1 → r .x25 = sl sp 0x150 ∧ r .x26 = sl sp 0x138) ∧
    (k = 3 → r .x22 = sl sp 0x520) ∧ Kept sp r M bK ∧ Fin3 sp M bT ∧
    FormAtH M (sl sp 0x460) (formSumRust (dS0.take k)) bA ∧ ebs.length = 5 - k ∧
    ∀ j (h : j < ebs.length), FormAtH M (sl sp (dPos0.getD (k + j) 0)) (dS0.getD (k + j) {}) ebs[j]

/-- **A `Form` whose `terms` header `(cap, ptr, len)` is in registers**: `VecAtH`'s facts with the header given. -/
def FormRegH (M : MachineState) (cap ptr len : Word) (f : Form) (bs : List Hole) : Prop :=
  ∃ (c : Nat) (buf : List Hole) (ebs : List (List Hole)), cap = BitVec.ofNat 64 c ∧
    len = BitVec.ofNat 64 f.terms.length ∧ f.terms.length ≤ c ∧ c < 2 ^ 64 ∧
    ptr.toNat + GenF.Layouts.VecUsizeE.byteSize * c < 2 ^ 64 ∧ BufH ptr (GenF.Layouts.VecUsizeE.byteSize * c) buf ∧
    ebs.length = f.terms.length ∧
    (∀ k (h : k < f.terms.length) (h' : k < ebs.length),
      TermAtH M (ptr + BitVec.ofNat 64 (GenF.Layouts.VecUsizeE.byteSize * k)) f.terms[k] ebs[k]) ∧
    bs = buf ++ ebs.flatten

/-- **`store[1]`'s first summand added** (label 1937, T22's end): `store[0]` in `s11`, `s4`, `s6` (`cap`, `ptr`,
`len`), the accumulator at `sp + 0x538`, `prod(F_PC, V3[1], 0)` and `prod(F_FP, V3[1], 0)` at `sp + 0x478` (`s8`)
and `0x490` (`s9`). -/
def CD1 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b0 bA e1 e2, Base env sp R0 m0 live τ D (bK ++ bT ++ b0 ++ bA ++ e1 ++ e2) r M g lv ∧ Alc r ∧
    r .x24 = sl sp 0x478 ∧ r .x25 = sl sp 0x490 ∧ Kept sp r M bK ∧ Fin3 sp M bT ∧
    FormRegH M (r .x27) (r .x20) (r .x22) (formSumRust dS0) b0 ∧
    FormAtH M (sl sp 0x538) (formSumRust (dS1.take 1)) bA ∧ FormAtH M (sl sp 0x478) (dS1.getD 1 {}) e1 ∧
    FormAtH M (sl sp 0x490) (dS1.getD 2 {}) e2

/-- **`store` at `sp + 0x4c0`** (two `Form`s), its headers also in `s11`, `s4`, `s6` and `s9`, `s2`, `s10` (the
copies the drop at 2200 reads). -/
def StoreAt (sp : Word) (r : Reg → Word) (M : MachineState) (bs : List Hole) : Prop :=
  ∃ b0 b1, FormAtH M (sl sp 0x4c0) (dStore.getD 0 {}) b0 ∧ FormAtH M (sl sp 0x4d8) (dStore.getD 1 {}) b1 ∧
    bs = b0 ++ b1 ∧ r .x27 = M.getMem (sl sp 0x4c0) ∧ r .x20 = M.getMem (sl sp 0x4c8) ∧
    r .x22 = M.getMem (sl sp 0x4d0) ∧ r .x25 = M.getMem (sl sp 0x4d8) ∧ r .x18 = M.getMem (sl sp 0x4e0) ∧
    r .x26 = M.getMem (sl sp 0x4e8)

/-- **`DEREF`'s flushes `f` at `a`, `store` beside them** (labels 2076, 2148, 2200: T24's to T26's ends, with
`f = dF0` at `sp + 0x538`, `dF1` at `sp + 0x538`, `flushesDerefRust` at `sp + 0xf0`). -/
def CD2 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat) (a : Nat)
    (f : Flushes) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT bS bF, Base env sp R0 m0 live τ D (bK ++ bT ++ bS ++ bF) r M g lv ∧ Alc r ∧ Kept sp r M bK ∧
    Fin3 sp M bT ∧ StoreAt sp r M bS ∧ FlushesAtH M (sl sp a) f bF

/-- **`DEREF`'s table built** (label 2303, T27's end): its flushes at `sp + 0x538`, its padding at `s2`;
`Flushes::default()` at `sp + 0x120` (`JUMP`'s). -/
def CD5 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3, Base env sp R0 m0 live τ D (bK ++ bT ++ b3) r M g lv ∧ Alc r ∧ Kept sp r M bK ∧ Fin3 sp M bT ∧
    TabAt M (sl sp 0x538) (r .x18) (tab 3) b3 ∧ FlushesAtH M (sl sp 0x120) {} []

/-- **`next_pc`'s first `+`** (label 2357, T28's end): `prod(B, V_PC, 0) + prod(B, PC, 1)` at `sp + 0x568`. -/
def CJ1 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 bn, Base env sp R0 m0 live τ D (bK ++ bT ++ b3 ++ bn) r M g lv ∧ Alc r ∧ Kept sp r M bK ∧
    Fin3 sp M bT ∧ TabAt M (sl sp 0x538) (r .x18) (tab 3) b3 ∧ FlushesAtH M (sl sp 0x120) {} [] ∧
    FormAtH M (sl sp 0x568) (addRust (prodRust JumpCol.b JumpCol.vPc 0) (prodRust JumpCol.b JumpCol.pc 1)) bn

/-- **`next_pc` built, `next_fp`'s first `+`** (label 2458, T29's end): `jNpc` at `sp + 0x568`,
`prod(B, V_FP, 0) + prod(B, FP, 0)` at `sp + 0x580`. -/
def CJ2 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 bn bf, Base env sp R0 m0 live τ D (bK ++ bT ++ b3 ++ bn ++ bf) r M g lv ∧ Alc r ∧ Kept sp r M bK ∧
    Fin3 sp M bT ∧ TabAt M (sl sp 0x538) (r .x18) (tab 3) b3 ∧ FlushesAtH M (sl sp 0x120) {} [] ∧
    FormAtH M (sl sp 0x568) jNpc bn ∧
    FormAtH M (sl sp 0x580) (addRust (prodRust JumpCol.b JumpCol.vFp 0) (prodRust JumpCol.b JumpCol.fp 0)) bf

/-- **`JUMP`'s `state_derived` and three operands** (label 2538, T30's end): `jF0` at `sp + 0x120`, the operands'
buffer at `s6`, `col(O_C, 0)`, `col(O_D, 0)`, `col(O_F, 0)` at `sp + 0xf0`, `0x4c0`, `0x508`. -/
def CJ3 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 bF ob c0 c1 c2, Base env sp R0 m0 live τ D (bK ++ bT ++ b3 ++ bF ++ [ob] ++ c0 ++ c1 ++ c2) r M g lv ∧
    Alc r ∧ Kept sp r M bK ∧ Fin3 sp M bT ∧ TabAt M (sl sp 0x538) (r .x18) (tab 3) b3 ∧
    FlushesAtH M (sl sp 0x120) jF0 bF ∧ OpBuf (r .x22) ob ∧ FormAtH M (sl sp 0xf0) (jOps.getD 0 {}) c0 ∧
    FormAtH M (sl sp 0x4c0) (jOps.getD 1 {}) c1 ∧ FormAtH M (sl sp 0x508) (jOps.getD 2 {}) c2

/-- The opcodes the epilogue stores: `MUL`'s `1` in `s9`, `SET`'s `2` in `s10`, `JUMP`'s `4` in `s6`, `KECCAK`'s
`5` in `s4`. -/
def Ops (r : Reg → Word) : Prop := r .x25 = 1#64 ∧ r .x26 = 2#64 ∧ r .x22 = 4#64 ∧ r .x20 = 5#64

/-- **`JUMP` after `bytecode` and the first `memory_cols`** (label 2627, T31a's end): `jF2` at `sp + 0x120`. -/
def CJ4 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 bF, Base env sp R0 m0 live τ D (bK ++ bT ++ b3 ++ bF) r M g lv ∧ Alc r ∧ Ops r ∧ Kept sp r M bK ∧
    Fin3 sp M bT ∧ TabAt M (sl sp 0x538) (r .x18) (tab 3) b3 ∧ FlushesAtH M (sl sp 0x120) jF2 bF

/-- **Every table built** (label 2686, T31b's end): `JUMP`'s flushes at `sp + 0x460`, its padding at `s0` (the
allocator's registers are dead); `DEREF`'s `3` in `s8`. -/
def CJ5 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 b4, Base env sp R0 m0 live τ D (bK ++ bT ++ b3 ++ b4) r M g lv ∧ Ops r ∧ r .x24 = 3#64 ∧
    Kept sp r M bK ∧ Fin3 sp M bT ∧ TabAt M (sl sp 0x538) (r .x18) (tab 3) b3 ∧
    TabAt M (sl sp 0x460) (r .x8) (tab 4) b4

/-- **The return** (label 2820, T32's end): `tablesRust` in the `Vec<Table>` at `sret`, owning the blocks built;
`sp`, `ra` and the callee-saved registers restored; memory written only where `StepW` allows or in `sret`'s header
(the contract's `Out`). -/
def CR (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bs, r .x2 = sp + 0x600#64 ∧ (∀ x ∈ [Reg.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27],
      r x = R0 x) ∧ HeapAt env live τ D bs M g lv ∧
    VecAtH GenF.Layouts.Table.byteSize TableAtH M (R0 .x10) tablesRust bs ∧
    FrameW (fun a => StepW env live (sp + 0x600#64) a ∨
      ((R0 .x10).toNat ≤ a.toNat ∧ a.toNat < (R0 .x10).toNat + GenF.Layouts.Vec.byteSize)) m0 M ∧
    env.Static M ∧ M.code = m0.code

end Rv64mc.ProofF.Layout.Tables
