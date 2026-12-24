module

public import ProverAsm.Model.Layout.Verifier.Tables

/-!
# `tables`' phase B: `flushes_keccak`'s model, step by step

Phase B builds `flushesKeccakRs` in five parts: `state_step(pc, fp)` and `bytecode` (`flBB`), then three loops, each
a `memory` or `memory_if_any` per cell: the thirteen message and capacity cells (`msgStep`, `flMsg`), the four value
slot cells (`slotStep`, `flSlot`) and the thirteen output cells (`outStep`, `flOut`). A loop's cut holds the
`Flushes` of the fold's prefix: `flMsg n` after `n` cells. `flOut_eq`: the last prefix is the model's whole.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open ProverAsm.Model.Layout.Verifier

@[expose] public section

/-- `flushes_keccak`'s columns, as its three `cols` and the inlined `cols(KECCAK_HEAD, ["o_x0", "o_x1"])` return
them: `pc`, `fp`, `F`, `fill`; `o_m0` to `o_m3`; `o_tail`, `o_b8`, `o_cap`, `o_out`; `o_x0`, `o_x1`. -/
def clB : List Nat :=
  cols keccakHeadRs ["pc", "fp", "F", "fill", "o_m0", "o_m1", "o_m2", "o_m3", "o_tail", "o_b8", "o_cap", "o_out",
    "o_x0", "o_x1"]

theorem clB_eq : clB = [0, 1, 2, 15, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by decide

/-- `bytecode`'s operands: `col(o, 0)` for `o_m0` to `o_m3`, `o_tail`, `o_b8`, `o_cap`, `o_out`, `o_x0`, `o_x1`,
then `col(F, 0)`. -/
def opsB : List FormRs :=
  (cols keccakHeadRs ["o_m0", "o_m1", "o_m2", "o_m3"] ++
      [colIndex keccakHeadRs "o_tail", colIndex keccakHeadRs "o_b8", colIndex keccakHeadRs "o_cap",
        colIndex keccakHeadRs "o_out"] ++ cols keccakHeadRs ["o_x0", "o_x1"]).map (col · 0) ++
    [col (colIndex keccakHeadRs "F") 0]

/-- The `Flushes` after `state_step(pc, fp)` and `bytecode(pc, KECCAK_CNT_BC, OP_KECCAK, operands)`. -/
def flBB : FlushesRs :=
  (({} : FlushesRs).stateStep (colIndex keccakHeadRs "pc") (colIndex keccakHeadRs "fp")).bytecode
    (colIndex keccakHeadRs "pc") keccakCntBcRs opKeccakRs opsB

/-- Cell `cell`'s address: `prod(fp, o_m[cell], 0)`, `prod(fp, o_tail, cell - 4)`, `prod(fp, o_b8, 0)`, or
`prod(fp, o_cap, cell - 9)`. -/
def addrB (cell : Nat) : FormRs :=
  let fp := colIndex keccakHeadRs "fp"
  if cell < 4 then prod fp ((cols keccakHeadRs ["o_m0", "o_m1", "o_m2", "o_m3"]).getD cell 0) 0
  else if cell < 8 then prod fp (colIndex keccakHeadRs "o_tail") (cell - 4)
  else if cell = 8 then prod fp (colIndex keccakHeadRs "o_b8") 0
  else prod fp (colIndex keccakHeadRs "o_cap") (cell - keccakReadsRs)

/-- The first loop's body: message or capacity cell `cell` read, its two limbs `limb`'s. -/
def msgStep (f : FlushesRs) (cell : Nat) : FlushesRs :=
  let limb := keccakLimbRs cell (keccakInwRs + keccakFlagInOddRs) (keccakInwRs + keccakFlagValRs)
    (colIndex keccakHeadRs "fill")
  let (e, o) := ((keccakCellLanesRs false).getD cell (none, none), (keccakCellLanesRs true).getD cell (none, none))
  f.memory (addrB cell) (keccakCntRs + cell) #v[limb e.1 o.1 false, limb e.2 o.2 true, constant 0]

/-- The `Flushes` after the first loop's first `n` cells. -/
def flMsg (n : Nat) : FlushesRs := (List.range n).foldl msgStep flBB

/-- The second loop's body: value slot cell `k` read. -/
def slotStep (f : FlushesRs) (k : Nat) : FlushesRs :=
  let limbs := (keccakSlotLimbsRs k).map fun
    | some c => prod (keccakInwRs + keccakFlagValRs) c 0
    | none => constant 0
  let address := prod (colIndex keccakHeadRs "fp") ((cols keccakHeadRs ["o_x0", "o_x1"]).getD (k / 2) 0) (k % 2)
  f.memory address (keccakCntRs + keccakStateCellsRs + k)
    #v[limbs.getD 0 default, limbs.getD 1 default, constant 0]

/-- The `Flushes` after the second loop's first `n` cells. -/
def flSlot (n : Nat) : FlushesRs := (List.range n).foldl slotStep (flMsg keccakStateCellsRs)

/-- The third loop's body: output cell `cell` written, its limbs `placed`'s, under `memory` for cells 0 and 1 and
`memory_if_any` for the others. -/
def outStep (f : FlushesRs) (cell : Nat) : FlushesRs :=
  let flag := fun k ↦ keccakInwRs + k
  let state := flag keccakFlagStateRs
  let place := (List.range 8).map fun c ↦ flag (keccakFlagPlaceRs + c)
  let out := fun w ↦ keccakOutRs + w
  let lane := fun l : Option Nat ↦ l.map out
  let three := state :: ((List.range 8).filter fun c ↦ placedCellsRs (2 * c) = 3).map fun c ↦ place.getD c 0
  let base := keccakCntRs + keccakReadCellsRs
  let (e, o) := ((keccakCellLanesRs false).getD cell (none, none), (keccakCellLanesRs true).getD cell (none, none))
  let lo := layoutLimbRs (lane e.1) (lane o.1) (flag keccakFlagOutOddRs) none
  let hi := layoutLimbRs (lane e.2) (lane o.2) (flag keccakFlagOutOddRs) none
  let address := prod (colIndex keccakHeadRs "fp") (colIndex keccakHeadRs "o_out") cell
  let lo := keccakPlacedRs place lo (2 * cell)
  let hi := keccakPlacedRs place hi (2 * cell + 1)
  if cell < 2 then f.memory address (base + cell) #v[lo, hi, constant 0]
  else if cell = 2 then f.memoryIfAny three address (base + cell) #v[lo, hi, constant 0]
  else f.memoryIfAny [state] address (base + cell) #v[lo, hi, constant 0]

/-- The `Flushes` after the third loop's first `n` cells. -/
def flOut (n : Nat) : FlushesRs := (List.range n).foldl outStep (flSlot keccakSlotCellsRs)

theorem flMsg_succ (n : Nat) : flMsg (n + 1) = msgStep (flMsg n) n := by
  simp only [flMsg, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem flSlot_succ (n : Nat) : flSlot (n + 1) = slotStep (flSlot n) n := by
  simp only [flSlot, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem flOut_succ (n : Nat) : flOut (n + 1) = outStep (flOut n) n := by
  simp only [flOut, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **The third loop's last prefix is `flushes_keccak`'s `Flushes`.** -/
theorem flOut_eq : flOut keccakStateCellsRs = flushesKeccakRs := rfl

end

end ProverAsm.Bus.X64.LayoutTables.Tables
