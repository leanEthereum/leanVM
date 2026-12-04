/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.Cut

  **The cut predicates of `verifier::layout::build_layout`** (`Rv64mc.GenF.Verifier.Layout.BuildLayout`, 1,448
  instructions; `campaign/faithful/maps/build_layout.md`, section "Cut plan"), in order from the entry, for the parts
  of `Parts.lean`. Label `N` is instruction `2 N` of the body. Each cut names, at its label, the frame (`Frame.BaseG`
  over `lay`: `sp`, the saves, `sret`, the bytecode's address and the heights' size in their slots below `0x20`), the
  slots fixed after the guards (`Fix`), the registers and slots the rest of the function reads, the ghost heap (the
  entry's live set and the blocks built so far) and the Model's values built so far, prefixes of
  `Model.buildLayoutRust`'s computation: the heights (`hts`), the bus blocks of the first tables (`blk`, through
  `busBlocksRust` on `tablesRust.take t`) and of the current table's first flushes, the clone of the current
  coordinates so far, the kappas of the first tables (`kap`), the stacked blocks below a column
  (`stackedBlocksRust c`), the blocks' kappas so far, the offsets so far, the placements so far.

  The cuts: the guards' `Err` (`CEg`, 163), the heights' loop head (`HH`, 127), the heights done (`CH`, 181), the
  tables' loop head (`OT`, 235), the push loop's heads (`UF` flush 288, `UC` form 334, `UT` term 373), the pull
  loop's (`LF` 442, `LC` 489, `LT` 528), the count loop's head (`CC`, 606), the blocks done (`CX`, 750), the kappas'
  loop head (`KT`, 794), the kappas done (`KD`, 1003), the filter's heads (`FP` 929, `FS` 944), the index list done
  (`BI`, 961), the blocks' kappas loop head (`BK`, 983), before `stack_offsets` (`SO`, 993), the offsets' loop head
  (`OF`, 1059), the offsets done (`FR`, 1076), the placements' loop head (`PL`, 1333), the placements done (`CW`,
  1376) and the epilogue (`CR`, 166, both results). The placements' `Err` exits (1211, 1387) and the niche check's
  (1386) are not cuts: under the guards every column has its placement (`Model.stackRust_spec`), so the parts close
  those branches by contradiction (the map's "Err exits").

  ## Main definitions

  * `lgb`, `Guards`, `hts`, `fls`, `blk`, `bb`, `kap`, `nbk`, `bks`, `ofs`, `rsvCap`, `capAfter`, `vcap`, `pcap`
  * `BufW`, `UEl`, `OEl`, `PEl`, `Km`, `lay`, `Fix`, `Hts`, `Tl`, `Vecs0`
  * `CEg`, `HH`, `CH`, `OT`, `UF`, `UC`, `UT`, `LF`, `LC`, `LT`, `CC`, `CX`, `KT`, `KD`, `FP`, `FS`, `BI`, `BK`,
    `SO`, `OF`, `FR`, `PL`, `CW`, `CR`
-/

import Rv64mcFaithful.ProofF.Layout.Frame.Base
import Rv64mcFaithful.ProofF.Shared.Contracts.Layout
import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear
import Rv64mc.GenF.Tmpl.Verifier.Layout.BuildLayout

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl tab)

/-! ## The Model's prefixes of `build_layout` -/

/-- `log_bytecode`: the bytecode's `log2_strict` less `BUS_BITS` (`0` off the guards). -/
def lgb (n : Nat) : Nat := (log2StrictRust (BitVec.ofNat 64 n)).getD 0 - 4

/-- **The guards pass**: `buildLayoutRust`'s `log2_strict` succeeds and its condition holds. -/
def Guards (n : Nat) (lm : Word) (rows : List Word) : Prop :=
  ∃ L, log2StrictRust (BitVec.ofNat 64 n) = some L ∧ 1#64 ≤ lm ∧ lm ≤ 30#64 ∧
    (rows.all fun r => r ≤ 1#64 <<< 30) = true ∧ 4 ≤ L ∧ L ≤ 34

/-- The tables' log heights, `buildLayoutRust`'s `heights`. -/
def hts (rows : List Word) : List Nat :=
  (rows.zip tableLogFloorsRust).map fun (r, f) => max (log2CeilRust r) f

/-- Table `t`'s push (`sd = false`) or pull (`sd = true`) coordinates. -/
def fls (sd : Bool) (t : Nat) : List (List Form) := if sd then (tab t).flushes.pull else (tab t).flushes.push

/-- The bus blocks (push, pull, count) of the first `t` tables. -/
def blk (rows : List Word) (t : Nat) : List BusBlock × List BusBlock × List BusBlock :=
  busBlocksRust (tablesRust.take t) (hts rows) rows

/-- Table `t`'s block on the coordinates `c`. -/
def bb (rows : List Word) (t : Nat) (c : List Form) : BusBlock :=
  { logRows := (hts rows).getD t 0, rows := (rows.getD t 0).toNat, coordinates := c, owner := (tab t).opcode }

/-- The kappas after the first `t` tables (`t = 0`: the five global columns'). -/
def kap (lm lb : Nat) (rows : List Word) (t : Nat) : List Nat :=
  columnKappasRust (tablesRust.take t) lm lb (hts rows)

/-- The number of stacked blocks (every column but the q_keccak slots and the output lanes, of 158). -/
def nbk : Nat := (stackedBlocksRust 158).length

/-- The stacked blocks' kappas, the sizes `stack_offsets` gets. -/
def bks (K : List Nat) : List Nat := (stackedBlocksRust K.length).map (K.getD · 0)

/-- The offsets after the first `i` stacked blocks are placed (`stack`'s fill loop). -/
def ofs (K : List Nat) (i : Nat) : List (Option (BitVec 64)) :=
  (((stackedBlocksRust K.length).zip (stackOffsetsRust (bks K)).1).take i).foldl
    (fun o (c, v) => o.set c (some v)) (List.replicate K.length none)

/-- A `reserve(len, n)`'s capacity from capacity `c` (`do_reserve_and_handle`'s where it is called). -/
def rsvCap (c l n : Nat) : Nat := if n ≤ c - l then c else max (max (2 * c) (l + n)) 4

/-- The capacity after `extend`s of the lengths `ns` from capacity `c` and length `l`. -/
def capAfter : Nat → Nat → List Nat → Nat
  | c, _, [] => c
  | c, l, n :: ns => capAfter (rsvCap c l n) (l + n) ns

/-- A bus block vector's capacity after the first `t` tables (`f` its blocks per table). -/
def vcap (f : TableRust → Nat) (t : Nat) : Nat := capAfter 0 0 ((tablesRust.take t).map f)

/-- A vector grown one element at a time from capacity `4`: its capacity at length `l` (fuel `f`). -/
def pcapF : Nat → Nat → Nat
  | 0, _ => 4
  | f + 1, l => if l ≤ 4 then 4 else 2 * pcapF f ((l + 1) / 2)

/-- The capacity of the index list and of the placements at length `l`. -/
def pcap (l : Nat) : Nat := pcapF 16 l

/-! ## Buffers and elements -/

/-- **A buffer of capacity `c` at `ptr` holding `xs` first**, owning `bs`: `VecAtH` without the header. -/
def BufW {α : Type} (sz : Nat) (El : MachineState → Word → α → List Hole → Prop) (M : MachineState) (ptr : Word)
    (c : Nat) (xs : List α) (bs : List Hole) : Prop :=
  ∃ (buf : List Hole) (ebs : List (List Hole)), xs.length ≤ c ∧ c < 2 ^ 64 ∧ ptr.toNat + sz * c < 2 ^ 64 ∧
    BufH ptr (sz * c) buf ∧ ebs.length = xs.length ∧
    (∀ k (h : k < xs.length) (h' : k < ebs.length), El M (ptr + BitVec.ofNat 64 (sz * k)) xs[k] ebs[k]) ∧
    bs = buf ++ ebs.flatten

/-- A `usize` element. -/
def UEl (M : MachineState) (a : Word) (n : Nat) (eb : List Hole) : Prop :=
  n < 2 ^ 64 ∧ M.getMem a = BitVec.ofNat 64 n ∧ eb = []

/-- An `Option<u64>` element (16 bytes: tag `0` or `1`, then the value). -/
def OEl (M : MachineState) (a : Word) (o : Option (BitVec 64)) (eb : List Hole) : Prop :=
  eb = [] ∧ match o with
    | none => M.getMem a = 0#64
    | some v => M.getMem a = 1#64 ∧ M.getMem (a + 8#64) = v

/-- An `Option<Placement>` element. -/
def PEl (M : MachineState) (a : Word) (o : Option PlacementRust) (eb : List Hole) : Prop :=
  OptPlacementAtH M a o ∧ eb = []

/-! ## The frame -/

/-- **The saves** of the prologue (labels 1 to 13): `ra` at `sp + 0x238`, then `s0`, `s1`, `s2` to `s11`. -/
def Saved (sp : Word) (R0 : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (sl sp 0x238) = R0 .x1 ∧ M.getMem (sl sp 0x230) = R0 .x8 ∧ M.getMem (sl sp 0x228) = R0 .x9 ∧
    M.getMem (sl sp 0x220) = R0 .x18 ∧ M.getMem (sl sp 0x218) = R0 .x19 ∧ M.getMem (sl sp 0x210) = R0 .x20 ∧
    M.getMem (sl sp 0x208) = R0 .x21 ∧ M.getMem (sl sp 0x200) = R0 .x22 ∧ M.getMem (sl sp 0x1f8) = R0 .x23 ∧
    M.getMem (sl sp 0x1f0) = R0 .x24 ∧ M.getMem (sl sp 0x1e8) = R0 .x25 ∧ M.getMem (sl sp 0x1e0) = R0 .x26 ∧
    M.getMem (sl sp 0x1d8) = R0 .x27

/-- **The frame invariant on memory** (from label 83 on): the saves, `sret` at `sp + 0x18`, the bytecode's address
at `sp + 0x10`, the heights' size (`8 * 6` bytes) at `sp + 0x8`. -/
def Km (sp : Word) (R0 : Reg → Word) (M : MachineState) : Prop :=
  Saved sp R0 M ∧ M.getMem (sl sp 0x18) = R0 .x10 ∧ M.getMem (sl sp 0x10) = R0 .x11 ∧ M.getMem (sl sp 0x8) = 0x30#64

/-- **`build_layout`'s frame** (`0x240` bytes): the scratch slots `[0x20, 0x1d8)`, `Km` on memory, nothing fixed in
registers (`sret` is a slot). -/
abbrev lay : Frame.Lay := ⟨0x240, 0x20, 0x1d8, Km, fun _ _ => True⟩

/-- The bytecode's length at entry. -/
abbrev nbc (m0 : MachineState) (R0 : Reg → Word) : Nat := bytecodeLenAt m0 (R0 .x11)

/-- **The slots fixed after the guards** (labels 54 to 84): the heights' capacity and the rows' length `6`, the
bytecode's log, `log_memory`, the rows' address; with the guards passed and six rows. -/
def Fix (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (rows : List Word) (M : MachineState) : Prop :=
  Guards (nbc m0 R0) (R0 .x12) rows ∧ rows.length = 6 ∧ M.getMem (sl sp 0x20) = 6#64 ∧
    M.getMem (sl sp 0x30) = BitVec.ofNat 64 (lgb (nbc m0 R0)) ∧ M.getMem (sl sp 0x38) = R0 .x12 ∧
    M.getMem (sl sp 0x48) = 6#64 ∧ M.getMem (sl sp 0x70) = R0 .x13

/-- **The heights' buffer** at `sp + 0x68`'s pointer: capacity `6`, the first `k` heights, owning `bh`. -/
def Hts (sp : Word) (M : MachineState) (rows : List Word) (k : Nat) (bh : List Hole) : Prop :=
  BufW 8 UEl M (M.getMem (sl sp 0x68)) 6 ((hts rows).take k) bh

/-- **After `tables`** (label 189 on): its value at `sp + 0x100` owning `bT`, the counts `6` at `sp + 0x28`,
`0x40`, `0x50`, the tables' pointer at `sp + 0x60`, the allocator's static at `sp + 0xf8`. -/
def Tl (sp : Word) (M : MachineState) (bT : List Hole) : Prop :=
  VecAtH GenF.Layouts.Table.byteSize TableAtH M (sl sp 0x100) tablesRust bT ∧ M.getMem (sl sp 0x28) = 6#64 ∧
    M.getMem (sl sp 0x40) = 6#64 ∧ M.getMem (sl sp 0x50) = 6#64 ∧
    M.getMem (sl sp 0x60) = M.getMem (sl sp 0x108) ∧ M.getMem (sl sp 0xf8) = 0xa0002008#64

/-- Table `t`'s address in the tables' buffer. -/
abbrev tP (sp : Word) (M : MachineState) (t : Nat) : Word := M.getMem (sl sp 0x108) + BitVec.ofNat 64 (80 * t)

/-- The address of the `Vec<Form>` of table `t`'s flush `j` (`sd`: pull). -/
abbrev flP (sp : Word) (M : MachineState) (sd : Bool) (t j : Nat) : Word :=
  M.getMem (tP sp M t + BitVec.ofNat 64 (if sd then 0x38 else 0x20)) + BitVec.ofNat 64 (24 * j)

/-- The address of form `k` of the `Vec<Form>` at `h`. -/
abbrev fmP (M : MachineState) (h : Word) (k : Nat) : Word := M.getMem (h + 8#64) + BitVec.ofNat 64 (24 * k)

/-- The address of term `q` of the form at `f`. -/
abbrev tmP (M : MachineState) (f : Word) (q : Nat) : Word := M.getMem (f + 8#64) + BitVec.ofNat 64 (40 * q)

/-- **What every cut after the heights says**: `BaseG`, `Fix`, the heights' buffer complete. -/
def Hd (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D : Nat) (B bh : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap)
    (lv : List Hole) : Prop :=
  Frame.BaseG lay env sp R0 m0 live τ D (bh ++ B) r M g lv ∧ Fix sp R0 m0 rows M ∧ Hts sp M rows 6 bh

/-- **The three bus block vectors** with their capacities `cu`, `cl`, `cc` and blocks: push's header at
`sp + 0x118` (its capacity and pointer also at `sp + 0x58`, `0x88`), pull's at `0x130` (its length in the slot
only where `pl` says), count's at `0x148`. -/
def Vecs (sp : Word) (M : MachineState) (cu cl cc : Nat) (u l c : List BusBlock) (bu bl bc : List Hole) : Prop :=
  M.getMem (sl sp 0x118) = BitVec.ofNat 64 cu ∧ M.getMem (sl sp 0x58) = BitVec.ofNat 64 cu ∧
    M.getMem (sl sp 0x88) = M.getMem (sl sp 0x120) ∧
    BufW GenF.Layouts.BusBlock.byteSize BusBlockAtH M (M.getMem (sl sp 0x120)) cu u bu ∧
    M.getMem (sl sp 0x130) = BitVec.ofNat 64 cl ∧
    BufW GenF.Layouts.BusBlock.byteSize BusBlockAtH M (M.getMem (sl sp 0x138)) cl l bl ∧
    M.getMem (sl sp 0x148) = BitVec.ofNat 64 cc ∧
    BufW GenF.Layouts.BusBlock.byteSize BusBlockAtH M (M.getMem (sl sp 0x150)) cc c bc

/-- **What every cut inside the tables' loop says** at table `t`: `Hd`, `Tl`, the vectors (`Vecs`), the
allocator's `HoleList` at `sp + 0xf0`, and table `t`'s rows and height at `sp + 0xc0`, `0xc8` and address at
`0xd0` (from label 254 on; `t < 6`). -/
def TLp (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D t : Nat) (cu cl cc : Nat) (u l c : List BusBlock) (Bt : List Hole) (r : Reg → Word)
    (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  t < 6 ∧ ∃ bh bT bu bl bc, Hd env sp R0 m0 live τ rows D (bT ++ bu ++ bl ++ bc ++ Bt) bh r M g lv ∧ Tl sp M bT ∧
    Vecs sp M cu cl cc u l c bu bl bc ∧ M.getMem (sl sp 0xf0) = 0xa0002010#64 ∧
    M.getMem (sl sp 0xc0) = rows.getD t 0 ∧ M.getMem (sl sp 0xc8) = BitVec.ofNat 64 ((hts rows).getD t 0) ∧
    M.getMem (sl sp 0xd0) = tP sp M t

/-! ## The guards and the heights -/

/-- **The guards' `Err`** (label 163, from the five failing guards at 33, 35, 39, 47, 53): nothing allocated, the
saves written, `sret` still in `a0`, the error code in `a1` a `VerifierError` variant (`1` from `log2_strict` at 34,
`15` from 162), the Model's `none`. -/
def CEg (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  r .x2 = sp ∧ Saved sp R0 M ∧ r .x10 = R0 .x10 ∧ (r .x11).toNat < errVariants ∧ HeapAt env live τ 0 [] M g lv ∧
    FrameW (StepW env live (sp + 0x240#64)) m0 M ∧ env.Static M ∧ M.code = m0.code ∧
    buildLayoutRust (nbc m0 R0) (R0 .x12) rows = none

/-- **The heights' loop head** (label 127) at row `k < 6`: the first `k` heights stored; the rows' and the floors'
iterators (`a7`, `a0`), the buffer's cursor and end (`t0`, `a2`), `a1 = 64`, the popcount's masks `a3` to `a6`,
`s0 = 8` (`Vec::new`'s dangling pointer), the allocator's static in `s4`; the floors `[0, 0, 0, 0, 0, 9]` at
`sp + 0x180`. -/
def HH (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D k : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  k < 6 ∧ ∃ bh, Frame.BaseG lay env sp R0 m0 live τ D bh r M g lv ∧ Fix sp R0 m0 rows M ∧ Hts sp M rows k bh ∧
    r .x17 = R0 .x13 + BitVec.ofNat 64 (8 * k) ∧ r .x10 = sl sp (0x180 + 8 * k) ∧
    r .x5 = M.getMem (sl sp 0x68) + BitVec.ofNat 64 (8 * k) ∧ r .x12 = M.getMem (sl sp 0x68) + 0x30#64 ∧
    r .x11 = 64#64 ∧ r .x13 = 0x5555555555555555#64 ∧ r .x14 = 0x3333333333333333#64 ∧
    r .x15 = 0x0f0f0f0f0f0f0f0f#64 ∧ r .x16 = 0x0101010101010101#64 ∧ r .x8 = 8#64 ∧ r .x20 = 0xa0002008#64 ∧
    M.getMem (sl sp 0x180) = 0#64 ∧ M.getMem (sl sp 0x188) = 0#64 ∧ M.getMem (sl sp 0x190) = 0#64 ∧
    M.getMem (sl sp 0x198) = 0#64 ∧ M.getMem (sl sp 0x1a0) = 0#64 ∧ M.getMem (sl sp 0x1a8) = 9#64

/-- **The heights done** (label 181): the buffer full; `s0 = 8`, the allocator's static in `s4`. -/
def CH (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bh, Hd env sp R0 m0 live τ rows D [] bh r M g lv ∧ r .x8 = 8#64 ∧ r .x20 = 0xa0002008#64

/-! ## The tables' loop -/

/-- **The tables' loop head** (label 235) at table `t < 6`: the blocks of the first `t` tables in the three
vectors at their capacities so far; `a0 = t`, pull's length in `a4` (and at `sp + 0x140`), push's at `sp + 0x128`
and `0xb8`, count's at `0x158`; the allocator's static and `HoleList` in `s4`, `s5`. -/
def OT (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D t : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  t < 6 ∧ ∃ bh bT bu bl bc, Hd env sp R0 m0 live τ rows D (bT ++ bu ++ bl ++ bc) bh r M g lv ∧ Tl sp M bT ∧
    Vecs sp M (vcap (·.flushes.push.length) t) (vcap (·.flushes.pull.length) t) (vcap (·.countColumns.length) t)
      (blk rows t).1 (blk rows t).2.1 (blk rows t).2.2 bu bl bc ∧
    M.getMem (sl sp 0xf0) = 0xa0002010#64 ∧ r .x10 = BitVec.ofNat 64 t ∧
    r .x14 = BitVec.ofNat 64 (blk rows t).2.1.length ∧
    M.getMem (sl sp 0x140) = BitVec.ofNat 64 (blk rows t).2.1.length ∧
    M.getMem (sl sp 0x128) = BitVec.ofNat 64 (blk rows t).1.length ∧
    M.getMem (sl sp 0xb8) = BitVec.ofNat 64 (blk rows t).1.length ∧
    M.getMem (sl sp 0x158) = BitVec.ofNat 64 (blk rows t).2.2.length ∧
    r .x20 = 0xa0002008#64 ∧ r .x21 = 0xa0002010#64

/-- **Push's flush loop head** (label 288) at flush `j` of table `t`: push holds the first `t` tables' blocks and
table `t`'s first `j` (its capacity reserved for the table, its length at `sp + 0xb8`), pull and count as at `OT`
(pull's length at `sp + 0x140`); `a4 = j`, `s0` and `sp + 0x98` the table's push count, its flushes' pointer at
`sp + 0xa0`, `t` at `sp + 0x78`; `s4`, `s5` as at `OT`. -/
def UF (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D t j : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  j < (fls false t).length ∧
    TLp env sp R0 m0 live τ rows D t (vcap (·.flushes.push.length) (t + 1)) (vcap (·.flushes.pull.length) t)
      (vcap (·.countColumns.length) t) ((blk rows t).1 ++ ((fls false t).take j).map (bb rows t)) (blk rows t).2.1
      (blk rows t).2.2 [] r M g lv ∧
    M.getMem (sl sp 0xb8) = BitVec.ofNat 64 ((blk rows t).1.length + j) ∧
    M.getMem (sl sp 0x140) = BitVec.ofNat 64 (blk rows t).2.1.length ∧
    M.getMem (sl sp 0x158) = BitVec.ofNat 64 (blk rows t).2.2.length ∧
    r .x14 = BitVec.ofNat 64 j ∧ r .x8 = BitVec.ofNat 64 (fls false t).length ∧
    M.getMem (sl sp 0x98) = BitVec.ofNat 64 (fls false t).length ∧
    M.getMem (sl sp 0xa0) = M.getMem (tP sp M t + 0x20#64) ∧ M.getMem (sl sp 0x78) = BitVec.ofNat 64 t ∧
    r .x20 = 0xa0002008#64 ∧ r .x21 = 0xa0002010#64

/-- The coordinates of push's (`sd = false`) or pull's flush `j` of table `t`. -/
abbrev cds (sd : Bool) (t j : Nat) : List Form := (fls sd t).getD j []

/-- **Push's form loop head** (label 334) at form `k < nf` of flush `j` (the loop leaves from its body, at 333, so
no state at `k = nf` reaches the head): `UF`'s facts but its registers, the clone's forms' buffer (capacity `nf`, the
first `k` forms) at `s8` and `sp + 0xd8`, the source's form `k` at `s3`, its end at `sp + 0xe0`, `s6 = k`,
`s0 = nf - k`, `nf` at `sp + 0xa8`, `j` at `sp + 0xb0`. -/
def UC (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D t j k : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  j < (fls false t).length ∧ k < (cds false t j).length ∧ ∃ bF,
    TLp env sp R0 m0 live τ rows D t (vcap (·.flushes.push.length) (t + 1)) (vcap (·.flushes.pull.length) t)
      (vcap (·.countColumns.length) t) ((blk rows t).1 ++ ((fls false t).take j).map (bb rows t)) (blk rows t).2.1
      (blk rows t).2.2 bF r M g lv ∧
    BufW GenF.Layouts.Form.byteSize FormAtH M (r .x24) (cds false t j).length ((cds false t j).take k) bF ∧
    M.getMem (sl sp 0xd8) = r .x24 ∧ r .x19 = fmP M (flP sp M false t j) k ∧
    M.getMem (sl sp 0xe0) = fmP M (flP sp M false t j) (cds false t j).length ∧ r .x22 = BitVec.ofNat 64 k ∧
    r .x8 = BitVec.ofNat 64 ((cds false t j).length - k) ∧
    M.getMem (sl sp 0xa8) = BitVec.ofNat 64 (cds false t j).length ∧ M.getMem (sl sp 0xb0) = BitVec.ofNat 64 j ∧
    M.getMem (sl sp 0xb8) = BitVec.ofNat 64 ((blk rows t).1.length + j) ∧
    M.getMem (sl sp 0x140) = BitVec.ofNat 64 (blk rows t).2.1.length ∧
    M.getMem (sl sp 0x158) = BitVec.ofNat 64 (blk rows t).2.2.length ∧
    M.getMem (sl sp 0x98) = BitVec.ofNat 64 (fls false t).length ∧
    M.getMem (sl sp 0xa0) = M.getMem (tP sp M t + 0x20#64) ∧ M.getMem (sl sp 0x78) = BitVec.ofNat 64 t

/-- The terms of form `k` of push's or pull's flush `j` of table `t`. -/
abbrev tms (sd : Bool) (t j k : Nat) : List (List Nat × LeanVM.Parameters.E) := ((cds sd t j).getD k {}).terms

/-- **Push's term loop head** (label 373) at term `q < nt` of form `k < nf` (the loop leaves from its body, at 372):
`UC`'s facts (its registers `s0`, `s3`, `s6`, `s8` kept), the clone's terms' buffer (capacity `nt`, the first `q`
terms) at `sp + 0xe8`, its cursor `s8 = buffer + 16 + 40 q`, the source's term `q` at `s2`, `s1 = nt - q`,
`s7 = 40 (nt - q)`, `s4 = nt`. -/
def UT (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D t j k q : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  j < (fls false t).length ∧ k < (cds false t j).length ∧ q < (tms false t j k).length ∧ ∃ bF bQ,
    TLp env sp R0 m0 live τ rows D t (vcap (·.flushes.push.length) (t + 1)) (vcap (·.flushes.pull.length) t)
      (vcap (·.countColumns.length) t) ((blk rows t).1 ++ ((fls false t).take j).map (bb rows t)) (blk rows t).2.1
      (blk rows t).2.2 (bF ++ bQ) r M g lv ∧
    BufW GenF.Layouts.Form.byteSize FormAtH M (M.getMem (sl sp 0xd8)) (cds false t j).length
      ((cds false t j).take k) bF ∧
    BufW GenF.Layouts.VecUsizeE.byteSize TermAtH M (M.getMem (sl sp 0xe8)) (tms false t j k).length
      ((tms false t j k).take q) bQ ∧
    r .x24 = M.getMem (sl sp 0xe8) + BitVec.ofNat 64 (16 + 40 * q) ∧
    r .x18 = tmP M (fmP M (flP sp M false t j) k) q ∧ r .x9 = BitVec.ofNat 64 ((tms false t j k).length - q) ∧
    r .x23 = BitVec.ofNat 64 (40 * ((tms false t j k).length - q)) ∧
    r .x20 = BitVec.ofNat 64 (tms false t j k).length ∧ r .x19 = fmP M (flP sp M false t j) k ∧
    M.getMem (sl sp 0xe0) = fmP M (flP sp M false t j) (cds false t j).length ∧ r .x22 = BitVec.ofNat 64 k ∧
    r .x8 = BitVec.ofNat 64 ((cds false t j).length - k) ∧
    M.getMem (sl sp 0xa8) = BitVec.ofNat 64 (cds false t j).length ∧ M.getMem (sl sp 0xb0) = BitVec.ofNat 64 j ∧
    M.getMem (sl sp 0xb8) = BitVec.ofNat 64 ((blk rows t).1.length + j) ∧
    M.getMem (sl sp 0x140) = BitVec.ofNat 64 (blk rows t).2.1.length ∧
    M.getMem (sl sp 0x158) = BitVec.ofNat 64 (blk rows t).2.2.length ∧
    M.getMem (sl sp 0x98) = BitVec.ofNat 64 (fls false t).length ∧
    M.getMem (sl sp 0xa0) = M.getMem (tP sp M t + 0x20#64) ∧ M.getMem (sl sp 0x78) = BitVec.ofNat 64 t

/-- **Pull's flush loop head** (label 442) at flush `j` of table `t`: push complete for table `t` (its length at
`sp + 0x128` and `0xb8`), pull with the first `j` blocks of table `t` (its capacity reserved, its pointer also at
`sp + 0x90`, its length in `a4`), count as at `OT`; `a3 = j`, `s0` and `sp + 0x80` the table's pull count, its
flushes' pointer at `sp + 0x98`; `s4`, `s5` as at `OT`. -/
def LF (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D t j : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  j < (fls true t).length ∧
    TLp env sp R0 m0 live τ rows D t (vcap (·.flushes.push.length) (t + 1)) (vcap (·.flushes.pull.length) (t + 1))
      (vcap (·.countColumns.length) t) (blk rows (t + 1)).1
      ((blk rows t).2.1 ++ ((fls true t).take j).map (bb rows t)) (blk rows t).2.2 [] r M g lv ∧
    M.getMem (sl sp 0x128) = BitVec.ofNat 64 (blk rows (t + 1)).1.length ∧
    M.getMem (sl sp 0xb8) = BitVec.ofNat 64 (blk rows (t + 1)).1.length ∧
    M.getMem (sl sp 0x90) = M.getMem (sl sp 0x138) ∧
    r .x14 = BitVec.ofNat 64 ((blk rows t).2.1.length + j) ∧
    M.getMem (sl sp 0x158) = BitVec.ofNat 64 (blk rows t).2.2.length ∧
    r .x13 = BitVec.ofNat 64 j ∧ r .x8 = BitVec.ofNat 64 (fls true t).length ∧
    M.getMem (sl sp 0x80) = BitVec.ofNat 64 (fls true t).length ∧
    M.getMem (sl sp 0x98) = M.getMem (tP sp M t + 0x38#64) ∧ M.getMem (sl sp 0x78) = BitVec.ofNat 64 t ∧
    r .x20 = 0xa0002008#64 ∧ r .x21 = 0xa0002010#64

/-- **Pull's form loop head** (label 489) at form `k < nf` of flush `j` (left from the body, at 488): as `UC` for
pull: the clone's forms' buffer at `sp + 0xd8`, the source's form `k` at `s1`, its end at `sp + 0xe0`, `s6 = k`,
`s0 = nf - k`, `nf` at `sp + 0xa0`, `j` at `sp + 0xa8`, pull's length at `sp + 0xb0`. -/
def LC (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D t j k : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  j < (fls true t).length ∧ k < (cds true t j).length ∧ ∃ bF,
    TLp env sp R0 m0 live τ rows D t (vcap (·.flushes.push.length) (t + 1)) (vcap (·.flushes.pull.length) (t + 1))
      (vcap (·.countColumns.length) t) (blk rows (t + 1)).1
      ((blk rows t).2.1 ++ ((fls true t).take j).map (bb rows t)) (blk rows t).2.2 bF r M g lv ∧
    BufW GenF.Layouts.Form.byteSize FormAtH M (M.getMem (sl sp 0xd8)) (cds true t j).length
      ((cds true t j).take k) bF ∧
    r .x9 = fmP M (flP sp M true t j) k ∧
    M.getMem (sl sp 0xe0) = fmP M (flP sp M true t j) (cds true t j).length ∧ r .x22 = BitVec.ofNat 64 k ∧
    r .x8 = BitVec.ofNat 64 ((cds true t j).length - k) ∧
    M.getMem (sl sp 0xa0) = BitVec.ofNat 64 (cds true t j).length ∧ M.getMem (sl sp 0xa8) = BitVec.ofNat 64 j ∧
    M.getMem (sl sp 0xb0) = BitVec.ofNat 64 ((blk rows t).2.1.length + j) ∧
    M.getMem (sl sp 0x128) = BitVec.ofNat 64 (blk rows (t + 1)).1.length ∧
    M.getMem (sl sp 0xb8) = BitVec.ofNat 64 (blk rows (t + 1)).1.length ∧
    M.getMem (sl sp 0x90) = M.getMem (sl sp 0x138) ∧
    M.getMem (sl sp 0x158) = BitVec.ofNat 64 (blk rows t).2.2.length ∧
    M.getMem (sl sp 0x80) = BitVec.ofNat 64 (fls true t).length ∧
    M.getMem (sl sp 0x98) = M.getMem (tP sp M t + 0x38#64) ∧ M.getMem (sl sp 0x78) = BitVec.ofNat 64 t

/-- **Pull's term loop head** (label 528) at term `q < nt` of form `k < nf` (left from the body, at 527): as `UT` for
pull: the clone's terms' buffer at `sp + 0xe8`, its cursor `s5 = buffer + 16 + 40 q`, the source's term `q` at `s7`,
`s4 = nt - q`, `s9 = 40 (nt - q)`, `s3 = nt`; `LC`'s `s0`, `s1`, `s6` kept. -/
def LT (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D t j k q : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  j < (fls true t).length ∧ k < (cds true t j).length ∧ q < (tms true t j k).length ∧ ∃ bF bQ,
    TLp env sp R0 m0 live τ rows D t (vcap (·.flushes.push.length) (t + 1)) (vcap (·.flushes.pull.length) (t + 1))
      (vcap (·.countColumns.length) t) (blk rows (t + 1)).1
      ((blk rows t).2.1 ++ ((fls true t).take j).map (bb rows t)) (blk rows t).2.2 (bF ++ bQ) r M g lv ∧
    BufW GenF.Layouts.Form.byteSize FormAtH M (M.getMem (sl sp 0xd8)) (cds true t j).length
      ((cds true t j).take k) bF ∧
    BufW GenF.Layouts.VecUsizeE.byteSize TermAtH M (M.getMem (sl sp 0xe8)) (tms true t j k).length
      ((tms true t j k).take q) bQ ∧
    r .x21 = M.getMem (sl sp 0xe8) + BitVec.ofNat 64 (16 + 40 * q) ∧
    r .x23 = tmP M (fmP M (flP sp M true t j) k) q ∧ r .x20 = BitVec.ofNat 64 ((tms true t j k).length - q) ∧
    r .x25 = BitVec.ofNat 64 (40 * ((tms true t j k).length - q)) ∧
    r .x19 = BitVec.ofNat 64 (tms true t j k).length ∧ r .x9 = fmP M (flP sp M true t j) k ∧
    M.getMem (sl sp 0xe0) = fmP M (flP sp M true t j) (cds true t j).length ∧ r .x22 = BitVec.ofNat 64 k ∧
    r .x8 = BitVec.ofNat 64 ((cds true t j).length - k) ∧
    M.getMem (sl sp 0xa0) = BitVec.ofNat 64 (cds true t j).length ∧ M.getMem (sl sp 0xa8) = BitVec.ofNat 64 j ∧
    M.getMem (sl sp 0xb0) = BitVec.ofNat 64 ((blk rows t).2.1.length + j) ∧
    M.getMem (sl sp 0x128) = BitVec.ofNat 64 (blk rows (t + 1)).1.length ∧
    M.getMem (sl sp 0xb8) = BitVec.ofNat 64 (blk rows (t + 1)).1.length ∧
    M.getMem (sl sp 0x90) = M.getMem (sl sp 0x138) ∧
    M.getMem (sl sp 0x158) = BitVec.ofNat 64 (blk rows t).2.2.length ∧
    M.getMem (sl sp 0x80) = BitVec.ofNat 64 (fls true t).length ∧
    M.getMem (sl sp 0x98) = M.getMem (tP sp M t + 0x38#64) ∧ M.getMem (sl sp 0x78) = BitVec.ofNat 64 t

/-- Table `t`'s count block on its column `l`. -/
abbrev cbb (rows : List Word) (t l : Nat) : BusBlock := bb rows t [colRust l 0]

/-- **The count loop head** (label 606) at count column `c` of table `t`: push and pull complete for table `t`
(their lengths at `sp + 0x128`, `0xb8` and `0x140`, pull's also in `s7`), count with table `t`'s first `c` blocks
(its capacity reserved, its length in `s9`, the next block's `coordinates` field `+ 0x18` in `s0`); the count
columns left from `s1` (`s8` of them) as static data, `s1` column `c` of the slice whose pointer `COUNT_COLUMNS`
(at `0xa00010c0`) holds for the table's opcode; `t + 1` at `sp + 0x78`; `s4`, `s5` as at `OT`. -/
def CC (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D t c : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  c < (tab t).countColumns.length ∧
    TLp env sp R0 m0 live τ rows D t (vcap (·.flushes.push.length) (t + 1)) (vcap (·.flushes.pull.length) (t + 1))
      (vcap (·.countColumns.length) (t + 1)) (blk rows (t + 1)).1 (blk rows (t + 1)).2.1
      ((blk rows t).2.2 ++ ((tab t).countColumns.take c).map (cbb rows t)) [] r M g lv ∧
    M.getMem (sl sp 0x128) = BitVec.ofNat 64 (blk rows (t + 1)).1.length ∧
    M.getMem (sl sp 0xb8) = BitVec.ofNat 64 (blk rows (t + 1)).1.length ∧
    M.getMem (sl sp 0x140) = BitVec.ofNat 64 (blk rows (t + 1)).2.1.length ∧
    r .x23 = BitVec.ofNat 64 (blk rows (t + 1)).2.1.length ∧
    r .x25 = BitVec.ofNat 64 ((blk rows t).2.2.length + c) ∧
    r .x8 = M.getMem (sl sp 0x150) + BitVec.ofNat 64 (48 * ((blk rows t).2.2.length + c) + 0x18) ∧
    r .x24 = BitVec.ofNat 64 ((tab t).countColumns.length - c) ∧
    (∃ p, (0xa00010c0#64 + BitVec.ofNat 64 (16 * (tab t).opcode), p) ∈ env.data ∧
      r .x9 = p + BitVec.ofNat 64 (8 * c) ∧ ∀ i, c + i < (tab t).countColumns.length →
        (r .x9 + BitVec.ofNat 64 (8 * i), BitVec.ofNat 64 ((tab t).countColumns.getD (c + i) 0)) ∈ env.data) ∧
    M.getMem (sl sp 0x78) = BitVec.ofNat 64 (t + 1) ∧ r .x20 = 0xa0002008#64 ∧ r .x21 = 0xa0002010#64

/-! ## The kappas -/

/-- **The blocks done** (label 750): the three vectors complete (their headers at `sp + 0x118`, `0x130`, `0x148`
with their lengths); the allocator's static in `s4`. -/
def CX (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bh bT bu bl bc, Hd env sp R0 m0 live τ rows D (bT ++ bu ++ bl ++ bc) bh r M g lv ∧ Tl sp M bT ∧
    Vecs sp M (vcap (·.flushes.push.length) 6) (vcap (·.flushes.pull.length) 6) (vcap (·.countColumns.length) 6)
      (blk rows 6).1 (blk rows 6).2.1 (blk rows 6).2.2 bu bl bc ∧
    M.getMem (sl sp 0x128) = BitVec.ofNat 64 (blk rows 6).1.length ∧
    M.getMem (sl sp 0x140) = BitVec.ofNat 64 (blk rows 6).2.1.length ∧
    M.getMem (sl sp 0x158) = BitVec.ofNat 64 (blk rows 6).2.2.length ∧ r .x20 = 0xa0002008#64

/-- The kappas' Model arguments at the entry: `log_memory` and `log_bytecode`. -/
abbrev kapE (R0 : Reg → Word) (m0 : MachineState) (rows : List Word) (t : Nat) : List Nat :=
  kap (R0 .x12).toNat (lgb (nbc m0 R0)) rows t

/-- **What every cut after the blocks says**: `Hd`, `Tl`, the three vectors complete (`Vecs` and their lengths),
`keccak.log_steps` (table 5's height) at `sp + 0xf0`. -/
def Post0 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D : Nat) (Bt : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) :
    Prop :=
  ∃ bh bT bu bl bc, Hd env sp R0 m0 live τ rows D (bT ++ bu ++ bl ++ bc ++ Bt) bh r M g lv ∧ Tl sp M bT ∧
    Vecs sp M (vcap (·.flushes.push.length) 6) (vcap (·.flushes.pull.length) 6) (vcap (·.countColumns.length) 6)
      (blk rows 6).1 (blk rows 6).2.1 (blk rows 6).2.2 bu bl bc ∧
    M.getMem (sl sp 0x128) = BitVec.ofNat 64 (blk rows 6).1.length ∧
    M.getMem (sl sp 0x140) = BitVec.ofNat 64 (blk rows 6).2.1.length ∧
    M.getMem (sl sp 0x158) = BitVec.ofNat 64 (blk rows 6).2.2.length ∧
    M.getMem (sl sp 0xf0) = BitVec.ofNat 64 ((hts rows).getD 5 0)

/-- **The kappas' loop head** (label 794) at table `t < 6`: the kappas of the first `t` tables (header at
`sp + 0x1c0`, capacity `capAfter 5 5` of the widths so far, pointer in `s5`, length in `s6`); table `t`'s address in
`a0`, the tables' end in `s0`, `TABLE_WIDTHS` (static data at `0xa0001258`) from `s1`, `s2 = isize::MAX & !7`
(the overflow bound), the allocator's `HoleList` in `s10`. -/
def KT (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D t : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  t < 6 ∧ ∃ bK, Post0 env sp R0 m0 live τ rows D bK r M g lv ∧
    M.getMem (sl sp 0x1c0) = BitVec.ofNat 64 (capAfter 5 5 ((tablesRust.take t).map (·.width))) ∧
    M.getMem (sl sp 0x1c8) = r .x21 ∧
    BufW 8 UEl M (r .x21) (capAfter 5 5 ((tablesRust.take t).map (·.width))) (kapE R0 m0 rows t) bK ∧
    r .x22 = BitVec.ofNat 64 (kapE R0 m0 rows t).length ∧ M.getMem (sl sp 0x1d0) = r .x22 ∧
    r .x10 = tP sp M t ∧ r .x8 = tP sp M 6 ∧
    r .x9 = 0xa0001258#64 ∧
    (∀ i, i < 6 → (r .x9 + BitVec.ofNat 64 (8 * i), BitVec.ofNat 64 (tableWidthsRust.getD i 0)) ∈ env.data) ∧
    r .x18 = 0x7ffffffffffffff8#64 ∧ r .x26 = 0xa0002010#64

/-- **The kappas done** (label 1003): all `158` kappas (capacity at `sp + 0x1c0`, pointer `s5`, length `s6`); `s4`
the rows' length `6`; the allocator's `HoleList` in `s10`. -/
def KD (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK, Post0 env sp R0 m0 live τ rows D bK r M g lv ∧
    M.getMem (sl sp 0x1c0) = BitVec.ofNat 64 (capAfter 5 5 (tablesRust.map (·.width))) ∧
    BufW 8 UEl M (r .x21) (capAfter 5 5 (tablesRust.map (·.width))) (kapE R0 m0 rows 6) bK ∧
    r .x22 = BitVec.ofNat 64 (kapE R0 m0 rows 6).length ∧ r .x20 = 6#64 ∧ r .x26 = 0xa0002010#64

/-- **What every cut after the kappas says**: `Post0` with the kappas complete (pointer `s5`, length `s6 = 158`);
`s4 = 6` (`Bt` the blocks built after the kappas). Their capacity (`s3` until label 1027, then `sp + 0xd0`) and the
allocator's `HoleList` (`s10` until label 966, then `s8`) are stated by each cut. -/
def Post1 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D : Nat) (Bt : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) :
    Prop :=
  ∃ bK, Post0 env sp R0 m0 live τ rows D (bK ++ Bt) r M g lv ∧
    BufW 8 UEl M (r .x21) (capAfter 5 5 (tablesRust.map (·.width))) (kapE R0 m0 rows 6) bK ∧
    r .x22 = BitVec.ofNat 64 (kapE R0 m0 rows 6).length ∧ r .x20 = 6#64

/-- The index list's filter: column `c` has a block of its own. -/
abbrev ownCol (c : Nat) : Bool := (qkeccakSlotRust c).isNone && !isOutputLaneRust c

/-- **The filter's head on its pushing side** (label 929) at column `1 ≤ c ≤ 158`: the index list (header at
`sp + 0x1c0`, `sp + 0x1c8` and `a0` its pointer, length `s9`) holds the stacked blocks below `c` at capacity
`pcap`; `s1 = c`, `s0 = 66`, `a1 = 158`. -/
def FP (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D c : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  1 ≤ c ∧ c ≤ 158 ∧ ∃ bI, Post1 env sp R0 m0 live τ rows D bI r M g lv ∧
    M.getMem (sl sp 0x1c0) = BitVec.ofNat 64 (pcap (stackedBlocksRust c).length) ∧
    M.getMem (sl sp 0x1c8) = r .x10 ∧
    BufW 8 UEl M (r .x10) (pcap (stackedBlocksRust c).length) (stackedBlocksRust c) bI ∧
    r .x25 = BitVec.ofNat 64 (stackedBlocksRust c).length ∧ r .x9 = BitVec.ofNat 64 c ∧ r .x8 = 66#64 ∧
    r .x11 = 158#64 ∧ r .x19 = BitVec.ofNat 64 (capAfter 5 5 (tablesRust.map (·.width))) ∧ r .x26 = 0xa0002010#64

/-- **The filter's skipping loop head** (label 944) at column `66 ≤ c < 158`: as `FP`. -/
def FS (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D c : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  66 ≤ c ∧ c < 158 ∧ ∃ bI, Post1 env sp R0 m0 live τ rows D bI r M g lv ∧
    M.getMem (sl sp 0x1c0) = BitVec.ofNat 64 (pcap (stackedBlocksRust c).length) ∧
    M.getMem (sl sp 0x1c8) = r .x10 ∧
    BufW 8 UEl M (r .x10) (pcap (stackedBlocksRust c).length) (stackedBlocksRust c) bI ∧
    r .x25 = BitVec.ofNat 64 (stackedBlocksRust c).length ∧ r .x9 = BitVec.ofNat 64 c ∧ r .x8 = 66#64 ∧
    r .x11 = 158#64 ∧ r .x19 = BitVec.ofNat 64 (capAfter 5 5 (tablesRust.map (·.width))) ∧ r .x26 = 0xa0002010#64

/-- **The index list done** (label 961): `stackedBlocksRust 158` (header at `sp + 0x1c0`, `0x1c8`, length `s9`). -/
def BI (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bI, Post1 env sp R0 m0 live τ rows D bI r M g lv ∧
    M.getMem (sl sp 0x1c0) = BitVec.ofNat 64 (pcap nbk) ∧
    BufW 8 UEl M (M.getMem (sl sp 0x1c8)) (pcap nbk) (stackedBlocksRust 158) bI ∧ r .x25 = BitVec.ofNat 64 nbk ∧
    r .x19 = BitVec.ofNat 64 (capAfter 5 5 (tablesRust.map (·.width))) ∧ r .x26 = 0xa0002010#64

/-- **The blocks' kappas loop head** (label 983) at block `i < nbk`: the index list (capacity `s0`, pointer `s11`,
end `s2`, length `s9`), the blocks' kappas' buffer (`s10`, capacity `nbk`) with the first `i`; the cursors
`a1 = s11 + 8 i`, `a2 = s10 + 8 i`, `a3 = nbk - i`; the allocator's `HoleList` also in `s8`. -/
def BK (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D i : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  i < nbk ∧ ∃ bI bB, Post1 env sp R0 m0 live τ rows D (bI ++ bB) r M g lv ∧
    r .x8 = BitVec.ofNat 64 (pcap nbk) ∧ BufW 8 UEl M (r .x27) (pcap nbk) (stackedBlocksRust 158) bI ∧
    r .x18 = r .x27 + BitVec.ofNat 64 (8 * nbk) ∧ r .x25 = BitVec.ofNat 64 nbk ∧
    BufW 8 UEl M (r .x26) nbk ((bks (kapE R0 m0 rows 6)).take i) bB ∧
    r .x11 = r .x27 + BitVec.ofNat 64 (8 * i) ∧ r .x12 = r .x26 + BitVec.ofNat 64 (8 * i) ∧
    r .x13 = BitVec.ofNat 64 (nbk - i) ∧ r .x24 = 0xa0002010#64 ∧
    r .x19 = BitVec.ofNat 64 (capAfter 5 5 (tablesRust.map (·.width)))

/-- **Before `stack_offsets`** (label 993): `BK`'s facts with the blocks' kappas complete, no cursor. -/
def SO (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bI bB, Post1 env sp R0 m0 live τ rows D (bI ++ bB) r M g lv ∧
    r .x8 = BitVec.ofNat 64 (pcap nbk) ∧ BufW 8 UEl M (r .x27) (pcap nbk) (stackedBlocksRust 158) bI ∧
    r .x18 = r .x27 + BitVec.ofNat 64 (8 * nbk) ∧ r .x25 = BitVec.ofNat 64 nbk ∧
    BufW 8 UEl M (r .x26) nbk (bks (kapE R0 m0 rows 6)) bB ∧ r .x24 = 0xa0002010#64 ∧
    r .x19 = BitVec.ofNat 64 (capAfter 5 5 (tablesRust.map (·.width)))

/-- **The offsets' loop head** (label 1059) at block `i < nbk`: `SO`'s buffers; `stack_offsets`' result (offsets'
capacity `s1`, some `cs ≥ nbk`, since `StackOffsetsPost` leaves it existential; pointer `sp + 0xc8`, total log
`sp + 0xe0`); the kappas' capacity moved to `sp + 0xd0`; the offsets' buffer (`s3`, `158` entries of 16 bytes,
their size `s7` and `sp + 0xd8`) with the first `i` blocks placed; the cursors `a1 = s11 + 8 + 8 i`,
`a3 = sp + 0xc8's pointer + 8 i`, `a5 = 8 (nbk - i) - 8`, `a2 = 1`; `s4 = 6`, the flag at `sp + 0xe8` (`0`: the
kappas exist). -/
def OF (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D i : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  i < nbk ∧ ∃ bI bB bS bO, Post1 env sp R0 m0 live τ rows D (bI ++ bB ++ bS ++ bO) r M g lv ∧
    r .x8 = BitVec.ofNat 64 (pcap nbk) ∧ BufW 8 UEl M (r .x27) (pcap nbk) (stackedBlocksRust 158) bI ∧
    r .x18 = r .x27 + BitVec.ofNat 64 (8 * nbk) ∧ r .x25 = BitVec.ofNat 64 nbk ∧
    BufW 8 UEl M (r .x26) nbk (bks (kapE R0 m0 rows 6)) bB ∧ r .x24 = 0xa0002010#64 ∧
    (∃ cs, nbk ≤ cs ∧ r .x9 = BitVec.ofNat 64 cs ∧
      BufW 8 (fun M a w eb => M.getMem a = w ∧ eb = []) M (M.getMem (sl sp 0xc8)) cs
        (stackOffsetsRust (bks (kapE R0 m0 rows 6))).1 bS) ∧
    M.getMem (sl sp 0xe0) = BitVec.ofNat 64 (stackOffsetsRust (bks (kapE R0 m0 rows 6))).2 ∧
    M.getMem (sl sp 0xd0) = BitVec.ofNat 64 (capAfter 5 5 (tablesRust.map (·.width))) ∧
    r .x23 = BitVec.ofNat 64 (16 * 158) ∧ M.getMem (sl sp 0xd8) = r .x23 ∧
    BufW 16 OEl M (r .x19) 158 (ofs (kapE R0 m0 rows 6) i) bO ∧ M.getMem (sl sp 0xe8) = 0#64 ∧
    r .x11 = r .x27 + BitVec.ofNat 64 (8 + 8 * i) ∧
    r .x13 = M.getMem (sl sp 0xc8) + BitVec.ofNat 64 (8 * i) ∧ r .x15 = BitVec.ofNat 64 (8 * (nbk - i) - 8) ∧
    r .x12 = 1#64

/-- **The offsets done** (label 1076): `OF`'s facts with every block placed (`ofs … nbk = (stackRust …).1`), no
cursor; the kappas' pointer still in `s5`. -/
def FR (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bI bB bS bO, Post1 env sp R0 m0 live τ rows D (bI ++ bB ++ bS ++ bO) r M g lv ∧
    r .x8 = BitVec.ofNat 64 (pcap nbk) ∧ BufW 8 UEl M (r .x27) (pcap nbk) (stackedBlocksRust 158) bI ∧
    r .x25 = BitVec.ofNat 64 nbk ∧ BufW 8 UEl M (r .x26) nbk (bks (kapE R0 m0 rows 6)) bB ∧
    r .x24 = 0xa0002010#64 ∧
    (∃ cs, nbk ≤ cs ∧ r .x9 = BitVec.ofNat 64 cs ∧
      BufW 8 (fun M a w eb => M.getMem a = w ∧ eb = []) M (M.getMem (sl sp 0xc8)) cs
        (stackOffsetsRust (bks (kapE R0 m0 rows 6))).1 bS) ∧
    M.getMem (sl sp 0xe0) = BitVec.ofNat 64 (stackOffsetsRust (bks (kapE R0 m0 rows 6))).2 ∧
    M.getMem (sl sp 0xd0) = BitVec.ofNat 64 (capAfter 5 5 (tablesRust.map (·.width))) ∧
    r .x23 = BitVec.ofNat 64 (16 * 158) ∧ M.getMem (sl sp 0xd8) = r .x23 ∧
    BufW 16 OEl M (r .x19) 158 (ofs (kapE R0 m0 rows 6) nbk) bO ∧ M.getMem (sl sp 0xe8) = 0#64

/-! ## The placements -/

/-- The placements of the first `c` columns, where every one so far has its own (`some`). -/
abbrev pls (K : List Nat) (c : Nat) : Option (List (Option PlacementRust)) :=
  (K.zipIdx.take c).mapM (placementRust (stackRust K).1)

/-- **What every cut on the placements says**: `Post0` with the kappas (capacity at `sp + 0xd0`, pointer `s5`,
length `s6 = 158`) and the offsets (`s3`, their size at `sp + 0xd8`) kept, the other temporaries freed; the stack's
log `max 16 total` at `sp + 0xe0`, the allocator's `HoleList` at `sp + 0xc8` and static at `sp + 0xf8`; `t1` the
`sret`. -/
def Pl0 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D : Nat) (Bt : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) :
    Prop :=
  ∃ bK bO, Post0 env sp R0 m0 live τ rows D (bK ++ bO ++ Bt) r M g lv ∧
    M.getMem (sl sp 0xd0) = BitVec.ofNat 64 (capAfter 5 5 (tablesRust.map (·.width))) ∧
    BufW 8 UEl M (r .x21) (capAfter 5 5 (tablesRust.map (·.width))) (kapE R0 m0 rows 6) bK ∧
    r .x22 = 158#64 ∧ M.getMem (sl sp 0xd8) = BitVec.ofNat 64 (16 * 158) ∧
    BufW 16 OEl M (r .x19) 158 (stackRust (kapE R0 m0 rows 6)).1 bO ∧
    M.getMem (sl sp 0xe0) = BitVec.ofNat 64 (stackRust (kapE R0 m0 rows 6)).2 ∧
    M.getMem (sl sp 0xc8) = 0xa0002010#64 ∧ r .x6 = R0 .x10 ∧ M.getMem (sl sp 0xe8) = 0#64

/-- **The placements' loop head** (label 1333) at column `1 ≤ c < 158`: the first `c` placements (header at
`sp + 0x160`, its pointer also in `a0`, its length `c` at `sp + 0x170`) at capacity `pcap c`; `s7 = c + 1`,
`s10 = c - 1`, `s2 = 24 (c - 1)`, `s1 = 8 (158 - c)`, the kappa's cursor `s11 = s5 + 8 c`, the offset's
`s8 = s3 + 16 c + 8`; the constants `a4 = 0x41`, `a5 = 0x18`, `a6 = 0x4e`, `a7 = 0x19`, `t0 = 4`; `s4 = 6`. -/
def PL (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D c : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  1 ≤ c ∧ c < 158 ∧ ∃ bP ps, Pl0 env sp R0 m0 live τ rows D bP r M g lv ∧
    pls (kapE R0 m0 rows 6) c = some ps ∧ M.getMem (sl sp 0x160) = BitVec.ofNat 64 (pcap c) ∧
    M.getMem (sl sp 0x168) = r .x10 ∧ M.getMem (sl sp 0x170) = BitVec.ofNat 64 c ∧
    BufW 24 PEl M (r .x10) (pcap c) ps bP ∧
    r .x23 = BitVec.ofNat 64 (c + 1) ∧ r .x26 = BitVec.ofNat 64 (c - 1) ∧ r .x18 = BitVec.ofNat 64 (24 * (c - 1)) ∧
    r .x9 = BitVec.ofNat 64 (8 * (158 - c)) ∧ r .x27 = r .x21 + BitVec.ofNat 64 (8 * c) ∧
    r .x24 = r .x19 + BitVec.ofNat 64 (16 * c + 8) ∧ r .x14 = 0x41#64 ∧ r .x15 = 0x18#64 ∧ r .x16 = 0x4e#64 ∧
    r .x17 = 0x19#64 ∧ r .x5 = 4#64 ∧ r .x20 = 6#64

/-- **The placements done** (label 1376): all `158` (header at `sp + 0x160`, `0x168`), `s7 = 159`. -/
def CW (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bP ps, Pl0 env sp R0 m0 live τ rows D bP r M g lv ∧ pls (kapE R0 m0 rows 6) 158 = some ps ∧
    M.getMem (sl sp 0x160) = BitVec.ofNat 64 (pcap 158) ∧ BufW 24 PEl M (M.getMem (sl sp 0x168)) (pcap 158) ps bP ∧
    r .x23 = 159#64

/-- **The epilogue** (label 166, both results): the saves at their slots, the result at `sret` (`Ok` with the
`Layout` owning `B`, or `Err`'s tag and a `VerifierError` variant after it, with nothing built), the ghost heap over
`B`, the memory written only where `StepW` allows or in the result's 192 bytes. -/
def CR (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (rows : List Word) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ B, r .x2 = sp ∧ Saved sp R0 M ∧ HeapAt env live τ D B M g lv ∧
    ((∃ l, buildLayoutRust (nbc m0 R0) (R0 .x12) rows = some l ∧ M.getMem (R0 .x10) ≠ buildLayoutErrTag ∧
        LayoutAtH M (R0 .x10) l (R0 .x11) B) ∨
      (buildLayoutRust (nbc m0 R0) (R0 .x12) rows = none ∧ M.getMem (R0 .x10) = buildLayoutErrTag ∧
        ErrWordOk M (R0 .x10 + 8#64) ∧ B = [])) ∧
    FrameW (fun a => StepW env live (sp + 0x240#64) a ∨
      ((R0 .x10).toNat ≤ a.toNat ∧ a.toNat < (R0 .x10).toNat + GenF.Layouts.Layout.byteSize)) m0 M ∧
    env.Static M ∧ M.code = m0.code

end Rv64mc.ProofF.Layout.BuildLayout
