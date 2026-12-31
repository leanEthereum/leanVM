/-
  LeanVM.Guest.B1.Da.CellRef

  `da_verify_cell`'s reference function: what its commands give, and its honest run.
-/

module

public import LeanVM.Guest.Ref.Link
public import LeanVM.Guest.Ref.Keccak
public import LeanVM.Guest.B1.LeanPcs.NodeCells
public import Spec.Schemes.LeanDa
public import LeanVM.Guest.B1.Da.Interface
import LeanVM.Guest.B1.Digest.Chain
import LeanVM.Guest.B1.LeanPcs.Leaf
import LeanVM.Guest.B1.Opening.QueriesLeaf
import LeanVM.Guest.LitRef
import LeanVM.ToMathlib.List
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# `da_verify_cell`, from its source

`cellRef` is `da_verify_cell(lvals)` of `LeanVM/Guest/Program/` read line by line
(`LeanVM.Guest.Ref.Lang`): the hinted symbols are the names `sym e`; the loop's reads of the
weights are commands and its arithmetic the returned term `dotTm`; `keccak_cells` over the symbols with
SHAKE256's padding is a chain of sixteen `KECCAK`s over `cellMsg` (`Ref.absorbCmds`), its states the names
`state j`, the halves of the symbols two blocks share `half j`, its output `out c`.
`cellRef_sat` is what its commands give, `cellRef_honest` its honest run: the returns are
`cellRets`, the symbols' SHAKE256-320 digest in the odd layout and their dot product with the
weights. `CellLink.lean` ties the compiled function to it.
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.Ref
open LeanVM.Protocol.KeccakHash LeanVM.Core.Value.Keccak LeanVM.Guest.B1.Digest LeanVM.Guest.B1.LeanPcs
open _root_.LeanPcs (Digest320 digest320Of)

@[expose] public section

/-- The names of `da_verify_cell`. -/
inductive CellName where
  /-- The argument, the weights' pointer. -/
  | lvals
  /-- `sym[e]`, hinted. -/
  | sym (e : ℕ)
  /-- `lvals[GEN ** e]`. -/
  | w (e : ℕ)
  /-- Cell `j % 13` of the state block `j / 13` of the hash writes. -/
  | state (j : ℕ)
  /-- A half of the shared symbol `j / 2`, the low one first. -/
  | half (j : ℕ)
  /-- Cell `c` of the state after the hash. -/
  | out (c : ℕ)
  deriving DecidableEq

instance : Coded CellName where
  code
    | .lvals => 0
    | .sym e => 5 * e + 1
    | .w e => 5 * e + 2
    | .state j => 5 * j + 3
    | .half j => 5 * j + 4
    | .out c => 5 * c + 5

/-- `s` after `n` symbols; the compiler folds `0 + x`. -/
def dotTm : ℕ → Tm CellName
  | 0 => .const 0
  | 1 => .mul (.v (.w 0)) (.v (.sym 0))
  | n + 1 => .add (dotTm n) (.mul (.v (.w n)) (.v (.sym n)))

/-! ## The hash -/

/-- The cells the guest writes after the symbols: SHAKE256's padding, one block's end. -/
def cellPad : List E := [padLo, 0, 0, 0, 0, 0, 0, closeHi]

/-- The message's cells: the symbols, then the padding. -/
def cellMsg : List (Tm CellName) :=
  (List.range (guest_const% DA_CELL)).map (.v <| .sym ·) ++ cellPad.map Tm.const

/-- The hash's blocks: `16` bytes a symbol, then the padding's first byte. -/
def cellBlocks : ℕ := (16 * guest_const% DA_CELL + 136) / 136

/-- The thirteen cells the hash writes. -/
def cellOuts : List (Tm CellName) := (List.range 13).map fun c => .v (.out c)

/-- The hash's commands. -/
def cellHash : List (Cmd CellName) :=
  absorbCmds (fun j => .v (.state j)) (fun j => .v (.half j)) [] cellMsg lit% cellBlocks cellOuts
    (.state .odd)

/-- **`da_verify_cell(lvals)`.** -/
def cellRef : Func CellName where
  params := [.lvals]
  body := unroll 0 (guest_const% DA_CELL) (fun e => [.load (.v (.w e)) (.v .lvals) e]) ++ cellHash
  rets := [.v (.out 0), .v (.out 1), .v (.out 2), dotTm (guest_const% DA_CELL)]

theorem eval_dotTm (ρ : CellName → E) :
    ∀ n, (dotTm n).eval ρ = ((List.range n).map fun e => ρ (.w e) * ρ (.sym e)).sum
  | 0 => by simp [dotTm, Tm.eval]
  | 1 => by simp [dotTm, Tm.eval]
  | n + 2 => by
    show (dotTm (n + 1)).eval ρ + _ = _
    rw [eval_dotTm ρ (n + 1), List.range_succ (n := n + 1)]
    simp [Tm.eval]

/-- The symbols, on the names. -/
def symsOf (ρ : CellName → E) : List E :=
  (List.range (guest_const% DA_CELL)).map fun e => ρ (.sym e)

/-- The weights, on the names. -/
def wsOf (ρ : CellName → E) : List E :=
  (List.range (guest_const% DA_CELL)).map fun e => ρ (.w e)

/-- The dot product `dotTm` returns, on the names. -/
private theorem dot_eval (ρ : CellName → E) :
    (dotTm (guest_const% DA_CELL)).eval ρ = ((List.range LeanDa.cellSymbols).map fun e ↦
      (wsOf ρ).getD e 0 * (symsOf ρ).getD e 0).sum := by
  rw [eval_dotTm]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  simp [wsOf, symsOf, List.getD_eq_getElem?_getD, List.mem_range.mp he]

/-- The message's words under `ρ`. -/
private theorem eval_cellMsg (ρ : CellName → E) : cellMsg.map (Tm.eval ρ) = symsOf ρ ++ cellPad := by
  simp [cellMsg, symsOf, Tm.eval, Function.comp_def]

/-- The symbols two blocks share are names. -/
private theorem cellMsg_vars : SplitVars cellMsg lit% cellBlocks := fun j hj w => by
  rw [cellMsg, List.getD_append _ _ _ _ (by simp; omega), List.getD_map_range _ (by omega)]
  exact nofun

/-- The state after a cell's hash. -/
private def cellState (syms : List E) : KeccakState :=
  absorbChunks lit% cellBlocks zeroState (cellsBytes (syms ++ cellPad))

/-- The cell's digest is that of the state after the last block. -/
private theorem digest_cells {syms : List E} (hsl : syms.length = guest_const% DA_CELL) :
    digestOdd (LeanDa.shakeOver keccakF1600 (cellsBytes syms)) =
      [cellsOfState (cellState syms) true 0, cellsOfState (cellState syms) true 1,
        cellsOfState (cellState syms) true 2] := by
  have hbytes : cellsBytes syms = (syms.flatMap fun c => [c.limb 0, c.limb 1]).flatMap K.toBytes := by
    rw [cellsBytes_limbs]
  have hlen : (syms.flatMap fun c => [c.limb 0, c.limb 1]).length = 2 * guest_const% DA_CELL := by
    simp [List.length_flatMap, hsl]
  have h := leafDigest_cells (pad := cellPad) hbytes (by rw [hlen]; decide) (by rw [hlen]) (by decide)
  rw [hlen] at h
  rw [show LeanDa.shakeOver keccakF1600 (cellsBytes syms) =
    leafDigest (syms.flatMap fun c => [c.limb 0, c.limb 1]) by rw [leafDigest, ← hbytes]; rfl, h]
  exact digestOdd_digest320Of_cells _

/-- **What the commands give**, on the names: the weights read at `lvals`, and the returned words
are the symbols' digest and their dot product with the weights. -/
theorem cellRef_sat {rd : Reader} {ρ : CellName → E} (h : Cmd.SatList rd ρ cellRef.body) :
    ReadsAt rd (ρ .lvals) (wsOf ρ) ∧ (∀ c ∈ symsOf ρ, c.limb 2 = 0) ∧
      cellRef.rets.map (Tm.eval ρ) = cellRets (symsOf ρ) (wsOf ρ) := by
  rw [cellRef, Cmd.satList_append, Cmd.satList_unroll] at h
  have hsl : (symsOf ρ).length = guest_const% DA_CELL := by simp [symsOf]
  have hch := absorbCmds_chainR cellMsg_vars h.2
  rw [eval_cellMsg, List.map_nil] at hch
  refine ⟨fun k hk => ?_, fun c hc => ?_, ?_⟩
  · simpa [Cmd.SatList, Cmd.Sat, Tm.eval, wsOf] using
      h.1 k (Nat.zero_le _) (by simpa [wsOf] using hk)
  · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hc
    have := hch.tops InitR.nil (i := m) (by omega)
    rwa [List.getD_append _ _ _ _ hm, List.getD_eq_getElem _ _ hm] at this
  · have hout := (hch.writes InitR.nil (by decide)).cell_all (odd := true) (absorbFlags_last _ (by decide))
    have h0 : ρ (.out 0) = cellsOfState (cellState (symsOf ρ)) true 0 := hout 0
    have h1 : ρ (.out 1) = cellsOfState (cellState (symsOf ρ)) true 1 := hout 1
    have h2 : ρ (.out 2) = cellsOfState (cellState (symsOf ρ)) true 2 := hout 2
    rw [cellRets, digest_cells hsl, ← h0, ← h1, ← h2]
    simp only [cellRef, List.map_cons, List.map_nil, Tm.eval, dot_eval, List.cons_append,
      List.nil_append]

/-- **An honest run of `da_verify_cell`'s reference function**: for `128` symbols and the `128`
weights read at `lv`, a valuation of the names satisfies the commands with the argument `lv`,
returning the symbols' digest and their dot product with the weights, each symbol at its name. -/
theorem cellRef_honest {rd : Reader} {lv : E} {syms ws : List E}
    (hsl : syms.length = LeanDa.cellSymbols) (hst : ∀ c ∈ syms, c.limb 2 = 0) (hr : ReadsAt rd lv ws)
    (hwl : ws.length = LeanDa.cellSymbols) :
    ∃ ρ : CellName → E, cellRef.params.map ρ = [lv] ∧ Cmd.SatList rd ρ cellRef.body ∧
      cellRef.rets.map (Tm.eval ρ) = cellRets syms ws ∧ ∀ j, ρ (.sym j) = syms.getD j 0 := by
  simp only [LeanDa.cellSymbols] at hsl hwl
  have htop : ∀ i, ((syms ++ cellPad).getD i 0).limb 2 = 0 := fun i => by
    rw [List.getD_eq_getElem?_getD]
    cases h : (syms ++ cellPad)[i]? with
    | none => exact limb_zero 2
    | some a =>
      rcases List.mem_append.mp (List.mem_of_getElem? h) with hm | hm
      · exact hst a hm
      · simp only [cellPad, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  -- the honest chain, its output the state's cells in the odd layout
  have hch : ChainR [] (syms ++ cellPad) lit% cellBlocks (.state .odd)
      (List.ofFn (cellsOfState (cellState syms) true)) := by
    refine ChainR.of_writes (by decide) InitR.nil htop (fun h => absurd h (by decide)) (by simp [KeccakWrite.words])
      ((keccakWrites_state (o := .odd) (absorbFlags_last _ (by decide))).mpr fun c => ?_)
    rw [getD_ofFn13, show KeccakOutLayout.odd.layout = cellLayout true from rfl, stateWord_cells]
    rfl
  obtain ⟨f, g, hf⟩ := absorbCmds_of_chainR (rd := rd) (st := []) (tk := fun j => .v (.state j))
    (sp := fun j => .v (.half j)) (out := cellOuts) cellMsg_vars hch
  let ρ : CellName → E := fun
    | .lvals => lv
    | .sym e => syms.getD e 0
    | .w e => ws.getD e 0
    | .state j => f j
    | .half j => g j
    | .out c => (List.ofFn (cellsOfState (cellState syms) true)).getD c 0
  have hs : symsOf ρ = syms := List.ext_getElem (by simp [symsOf, hsl]) fun i _ h => by
    simp [symsOf, ρ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  have hw : wsOf ρ = ws := List.ext_getElem (by simp [wsOf, hwl]) fun i _ h => by
    simp [wsOf, ρ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  refine ⟨ρ, rfl, ?_, ?_, fun _ => rfl⟩
  · rw [cellRef, Cmd.satList_append, Cmd.satList_unroll]
    refine ⟨fun i _ hi => ⟨?_, trivial⟩, hf ρ rfl (by rw [eval_cellMsg, hs]) ?_ (fun _ => rfl) fun _ => rfl⟩
    · simpa [Cmd.Sat, Tm.eval, ρ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
        (show i < ws.length by omega)] using hr i (by omega)
    · rw [cellOuts, List.map_map]
      exact List.ext_getElem (by simp) fun i _ h => by
        simp only [List.getElem_map, List.getElem_range, Function.comp_apply, Tm.eval, ρ]
        exact List.getD_eq_getElem _ _ h
  · rw [cellRets, digest_cells hsl]
    simp only [cellRef, List.map_cons, List.map_nil, Tm.eval, dot_eval, List.cons_append, List.nil_append, hs, hw]
    rfl

end
end LeanVM.Guest.B1.Da
