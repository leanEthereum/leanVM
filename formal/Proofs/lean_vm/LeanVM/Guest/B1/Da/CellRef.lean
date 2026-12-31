/-
  LeanVM.Guest.B1.Da.CellRef

  `da_verify_cell`'s reference function: what its commands give, and its honest run.
-/

module

public import LeanVM.Guest.Ref.Link
public import LeanVM.Guest.Ref.Keccak
public import LeanVM.Guest.B1.LeanPcs.LeafT
public import Spec.Schemes.LeanDa
public import LeanVM.Guest.B1.Da.Interface
import LeanVM.Guest.B1.LeanPcs.HashChain
import LeanVM.Guest.B1.LeanPcs.Leaf
import LeanVM.Guest.B1.Opening.QueriesLeaf
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# `da_verify_cell`, from its source

`cellRef` is `da_verify_cell(lvals)` of `LeanVM/Guest/Program/` read line by line
(`LeanVM.Guest.Ref.Lang`): the hinted symbols are the names `sym e`; the loop's reads of the
weights are commands and its arithmetic the returned term `dotTm`; `spongeBlocks` over the symbols
and SHAKE256's padding is sixteen `KECCAK`s, the states they write the names `state j`.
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
  deriving DecidableEq

instance : Coded CellName where
  code
    | .lvals => 0
    | .sym e => 4 * e + 1
    | .w e => 4 * e + 2
    | .state j => 4 * j + 3

/-- `s` after `n` symbols; the compiler folds `0 + x`. -/
def dotTm : ℕ → Tm CellName
  | 0 => .const 0
  | 1 => .mul (.v (.w 0)) (.v (.sym 0))
  | n + 1 => .add (dotTm n) (.mul (.v (.w n)) (.v (.sym n)))

/-! ## The hash's blocks -/

/-- The cells the guest writes after the symbols: SHAKE256's padding, one block's end. -/
def cellPad : List E := [padLo, 0, 0, 0, 0, 0, 0, closeHi]

/-- The message's cells: the symbols, then the padding. -/
def cellMsg : List (Tm CellName) :=
  (List.range (guest_const% DA_CELL)).map (.v <| .sym ·) ++ cellPad.map Tm.const

/-- Rate cell `c < 9` of block `k`: the message's cell, added to the state's after the first block.
The compiler folds no zero here. -/
def cellRate (k c : ℕ) : Tm CellName :=
  if k = 0 then cellMsg.getD c (.const 0)
  else .add (.v (.state (13 * (k - 1) + c))) (cellMsg.getD (17 * k / 2 + c) (.const 0))

/-- Capacity cell `c < 4` of block `k`: zero, then the state's. -/
def cellCap (k c : ℕ) : Tm CellName :=
  if k = 0 then .const 0 else .v (.state (13 * (k - 1) + (9 + c)))

/-- The seventeen cells block `k` reads. -/
def cellIns (k : ℕ) : List (Tm CellName) :=
  (List.range 9).map (cellRate k) ++ (List.range 4).map (cellCap k) ++ List.replicate 4 (.const 0)

/-- The thirteen state cells block `k` writes. -/
def cellOuts (k : ℕ) : List (Tm CellName) := (List.range 13).map fun c => .v (.state (13 * k + c))

/-- Block `k`'s `KECCAK`. -/
def cellBlock (k : ℕ) : Cmd CellName :=
  .keccak (cellIns k) (cellOuts k) (spFlags (guest_const% DA_CELL_BLOCKS) k)

/-- **`da_verify_cell(lvals)`.** -/
def cellRef : Func CellName where
  params := [.lvals]
  body := unroll 0 (guest_const% DA_CELL) (fun e => [.load (.v (.w e)) (.v .lvals) e]) ++
    unroll 0 (guest_const% DA_CELL_BLOCKS) (fun k => [cellBlock k])
  rets := [.v (.state (13 * (guest_const% DA_CELL_BLOCKS - 1))), .v (.state (13 * (guest_const% DA_CELL_BLOCKS - 1) + 1)),
    .v (.state (13 * (guest_const% DA_CELL_BLOCKS - 1) + 2)), dotTm (guest_const% DA_CELL)]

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
private theorem eval_cellMsg (ρ : CellName → E) (i : ℕ) :
    (cellMsg.getD i (.const 0)).eval ρ = (symsOf ρ ++ cellPad).getD i 0 := by
  rw [eval_getD]
  simp [cellMsg, symsOf, Tm.eval, Function.comp_def]

/-- A block's read words under `ρ`. -/
private theorem eval_cellIns (ρ : CellName → E) (k : ℕ) :
    (cellIns k).map (Tm.eval ρ) =
      blockWords (fun c => (cellRate k c).eval ρ) fun c => (cellCap k c).eval ρ := by
  simp [cellIns, blockWords, Function.comp_def, Tm.eval]

/-- A block holds exactly when the state cells it writes are those of the state after it, its
block's message cells with zero top limbs: given the cells the block before it wrote. -/
private theorem cellBlock_iff {ρ : CellName → E} {k : ℕ} {P : List E}
    (hP : P = symsOf ρ ++ cellPad)
    (hprev : ∀ c < 13, k ≠ 0 → ρ (.state (13 * (k - 1) + c)) =
      cellN (oqLeafS P (k - 1)) (inLayout k) c) :
    KeccakWords ((cellIns k).map (Tm.eval ρ)) ((cellOuts k).map (Tm.eval ρ))
        (spFlags (guest_const% DA_CELL_BLOCKS) k) ↔
      (∀ i < 9, (P.getD (17 * k / 2 + i) 0).limb 2 = 0) ∧
        ∀ c < 13, ρ (.state (13 * k + c)) = cellN (oqLeafS P k) (spOutOdd (guest_const% DA_CELL_BLOCKS) k) c := by
  have hget : ∀ i, (P.drop (17 * k / 2)).getD i 0 = P.getD (17 * k / 2 + i) 0 := fun i => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hS : ∀ c < 13, cellN (chainPrev zeroState (oqLeafS P) k) (inLayout k) c =
      if k = 0 then 0 else ρ (.state (13 * (k - 1) + c)) := fun c hc => by
    by_cases h0 : k = 0
    · subst h0
      have := cellsOfState_zero (inLayout 0) ⟨c, hc⟩
      simpa [chainPrev, ← cellN_fin] using this
    · rw [ite_eq_right h0, hprev c hc h0]
      simp [chainPrev, h0]
  have hout : (cellOuts k).map (Tm.eval ρ) =
      (List.range 13).map fun c => ρ (.state (13 * k + c)) := by
    simp [cellOuts, Function.comp_def, Tm.eval]
  have hrate : ∀ c < 9, (cellRate k c).eval ρ =
      cellN (chainPrev zeroState (oqLeafS P) k) (inLayout k) c +
        (P.drop (17 * k / 2)).getD c 0 := fun c hc => by
    rw [hget, hS c (by omega), cellRate]
    by_cases h0 : k = 0
    · rw [ite_eq_left h0, ite_eq_left h0, eval_cellMsg, ← hP, zero_add, h0, Nat.mul_zero, Nat.zero_div,
        Nat.zero_add]
    · rw [ite_eq_right h0, ite_eq_right h0, Tm.eval, eval_cellMsg, ← hP]
      rfl
  have hcap : ∀ c < 4, (cellCap k c).eval ρ =
      cellN (chainPrev zeroState (oqLeafS P) k) (inLayout k) (9 + c) := fun c hc => by
    rw [hS _ (by omega), cellCap]
    by_cases h0 : k = 0 <;> simp [h0, Tm.eval]
  rw [eval_cellIns,
    keccakWords_block (flags := spFlags (guest_const% DA_CELL_BLOCKS) k) rfl (S := chainPrev zeroState (oqLeafS P) k)
      (blk := P.drop (17 * k / 2)) hrate hcap, hout,
    keccakWrites_range (flags := spFlags (guest_const% DA_CELL_BLOCKS) k) rfl rfl]
  have hlen : keccakOutCount (spFlags (guest_const% DA_CELL_BLOCKS) k) = 13 := rfl
  simp only [List.length_map, List.length_range, hlen, true_and, hget]
  rw [show (spFlags (guest_const% DA_CELL_BLOCKS) k).odd = inLayout k from rfl, ← oqLeafS_eq]
  rfl

/-- The layout a block writes its state in is the next block's. -/
private theorem spOutOdd_prev {k : ℕ} (hk : k < guest_const% DA_CELL_BLOCKS) (h0 : k ≠ 0) :
    spOutOdd (guest_const% DA_CELL_BLOCKS) (k - 1) = inLayout k := by
  rw [spOutOdd, ite_eq_right (by omega), Nat.sub_add_cancel (by omega)]

/-- The cell's digest is the state after the last block. -/
private theorem digest_cells {syms : List E} (hsl : syms.length = guest_const% DA_CELL) :
    LeanDa.shakeOver keccakF1600 (cellsBytes syms) =
      digest320Of (oqLeafS (syms ++ cellPad) (guest_const% DA_CELL_BLOCKS - 1)) := by
  have hbytes : cellsBytes syms = (syms.flatMap fun c => [c.limb 0, c.limb 1]).flatMap K.toBytes := by
    rw [cellsBytes_limbs]
  have hlen : (syms.flatMap fun c => [c.limb 0, c.limb 1]).length = 2 * guest_const% DA_CELL := by
    simp [List.length_flatMap, hsl]
  have h := leafDigest_cells (pad := cellPad) hbytes (by rw [hlen]; decide) (by rw [hlen]) (by decide)
  rw [hlen] at h
  rw [show LeanDa.shakeOver keccakF1600 (cellsBytes syms) =
    leafDigest (syms.flatMap fun c => [c.limb 0, c.limb 1]) by rw [leafDigest, ← hbytes]; rfl, h,
    chain_last (fun k _ ↦ oqLeafS_eq (syms ++ cellPad) k) (by decide : 0 < guest_const% DA_CELL_BLOCKS)]

/-- The three cells the last block writes first are the digest's. -/
private theorem digest_out {syms : List E} (hsl : syms.length = guest_const% DA_CELL) {a b c : E}
    (h : ∀ j < 3, [a, b, c].getD j 0 =
      cellN (oqLeafS (syms ++ cellPad) (guest_const% DA_CELL_BLOCKS - 1)) (spOutOdd (guest_const% DA_CELL_BLOCKS) (guest_const% DA_CELL_BLOCKS - 1)) j) :
    [a, b, c] = digestOdd (LeanDa.shakeOver keccakF1600 (cellsBytes syms)) := by
  have hd : ∀ j < 3, [a, b, c].getD j 0 =
      (digestOdd (digest320Of (oqLeafS (syms ++ cellPad) (guest_const% DA_CELL_BLOCKS - 1)))).getD j 0 := fun j hj => by
    rw [h j hj, ← digestOdd_digest320Of _ ⟨j, by omega⟩ hj]
    exact cellN_fin _ _ ⟨j, by omega⟩
  have h0 := hd 0 (by omega)
  have h1 := hd 1 (by omega)
  have h2 := hd 2 (by omega)
  rw [digest_cells hsl]
  simp only [digestOdd, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2
  rw [h0, h1, h2]
  rfl

/-- **What the commands give**, on the names: the weights read at `lvals`, and the returned words
are the symbols' digest and their dot product with the weights. -/
theorem cellRef_sat {rd : Reader} {ρ : CellName → E} (h : Cmd.SatList rd ρ cellRef.body) :
    ReadsAt rd (ρ .lvals) (wsOf ρ) ∧ (∀ c ∈ symsOf ρ, c.limb 2 = 0) ∧
      cellRef.rets.map (Tm.eval ρ) = cellRets (symsOf ρ) (wsOf ρ) := by
  rw [cellRef, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_unroll] at h
  have hsl : (symsOf ρ).length = guest_const% DA_CELL := by simp [symsOf]
  have hblk : ∀ k < guest_const% DA_CELL_BLOCKS, KeccakWords ((cellIns k).map (Tm.eval ρ)) ((cellOuts k).map (Tm.eval ρ))
      (spFlags (guest_const% DA_CELL_BLOCKS) k) := fun k hk => (h.2 k (Nat.zero_le _) hk).1
  have hstate : ∀ k < guest_const% DA_CELL_BLOCKS, (∀ i < 9, ((symsOf ρ ++ cellPad).getD (17 * k / 2 + i) 0).limb 2 = 0) ∧
      ∀ c < 13, ρ (.state (13 * k + c)) =
        cellN (oqLeafS (symsOf ρ ++ cellPad) k) (spOutOdd (guest_const% DA_CELL_BLOCKS) k) c := by
    intro k
    induction k with
    | zero =>
      exact fun hk => (cellBlock_iff rfl fun _ _ h0 => absurd rfl h0).mp (hblk 0 hk)
    | succ k ih =>
      intro hk
      refine (cellBlock_iff rfl fun c hc h0 => ?_).mp (hblk (k + 1) hk)
      rw [← spOutOdd_prev hk h0]
      exact (ih (by omega)).2 c hc
  refine ⟨fun k hk => ?_, fun c hc => ?_, ?_⟩
  · simpa [Cmd.SatList, Cmd.Sat, Tm.eval, wsOf] using
      h.1 k (Nat.zero_le _) (by simpa [wsOf] using hk)
  · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hc
    have := (hstate (2 * m / 17) (by omega)).1 (m - 17 * (2 * m / 17) / 2) (by omega)
    rwa [show 17 * (2 * m / 17) / 2 + (m - 17 * (2 * m / 17) / 2) = m by omega,
      List.getD_append _ _ _ _ hm, List.getD_eq_getElem _ _ hm] at this
  · have hd := digest_out hsl (a := ρ (.state (13 * (guest_const% DA_CELL_BLOCKS - 1)))) (b := ρ (.state (13 * (guest_const% DA_CELL_BLOCKS - 1) + 1)))
      (c := ρ (.state (13 * (guest_const% DA_CELL_BLOCKS - 1) + 2))) fun j hj => by
        have := (hstate (guest_const% DA_CELL_BLOCKS - 1) (by omega)).2 j (by omega)
        rcases j with _ | _ | _ | j
        · exact this
        · exact this
        · exact this
        · omega
    rw [cellRets, ← hd]
    simp only [cellRef, List.map_cons, List.map_nil, Tm.eval, dot_eval, List.cons_append,
      List.nil_append]

/-- The names' words, from the argument, the symbols and the weights. -/
private def cellVal (lv : E) (syms ws : List E) : CellName → E
  | .lvals => lv
  | .sym e => syms.getD e 0
  | .w e => ws.getD e 0
  | .state j => cellN (oqLeafS (syms ++ cellPad) (j / 13)) (spOutOdd (guest_const% DA_CELL_BLOCKS) (j / 13)) (j % 13)

private theorem cellVal_state (lv : E) (syms ws : List E) {k c : ℕ} (hc : c < 13) :
    cellVal lv syms ws (.state (13 * k + c)) =
      cellN (oqLeafS (syms ++ cellPad) k) (spOutOdd (guest_const% DA_CELL_BLOCKS) k) c := by
  rw [cellVal, show (13 * k + c) / 13 = k by omega, show (13 * k + c) % 13 = c by omega]

/-- **An honest run of `da_verify_cell`'s reference function**: for `128` symbols and the `128`
weights read at `lv`, a valuation of the names satisfies the commands with the argument `lv`,
returning the symbols' digest and their dot product with the weights, each symbol at its name. -/
theorem cellRef_honest {rd : Reader} {lv : E} {syms ws : List E}
    (hsl : syms.length = LeanDa.cellSymbols) (hst : ∀ c ∈ syms, c.limb 2 = 0) (hr : ReadsAt rd lv ws)
    (hwl : ws.length = LeanDa.cellSymbols) :
    ∃ ρ : CellName → E, cellRef.params.map ρ = [lv] ∧ Cmd.SatList rd ρ cellRef.body ∧
      cellRef.rets.map (Tm.eval ρ) = cellRets syms ws ∧ ∀ j, ρ (.sym j) = syms.getD j 0 := by
  simp only [LeanDa.cellSymbols] at hsl hwl
  have hs : symsOf (cellVal lv syms ws) = syms :=
    List.ext_getElem (by simp [symsOf, hsl]) fun i _ h => by
      simp [symsOf, cellVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  have htop : ∀ i, ((syms ++ cellPad).getD i 0).limb 2 = 0 := fun i => by
    rw [List.getD_eq_getElem?_getD]
    cases h : (syms ++ cellPad)[i]? with
    | none => exact limb_zero 2
    | some a =>
      rcases List.mem_append.mp (List.mem_of_getElem? h) with hm | hm
      · exact hst a hm
      · simp only [cellPad, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨cellVal lv syms ws, rfl, ?_, ?_, fun _ => rfl⟩
  · rw [cellRef, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_unroll]
    refine ⟨fun i _ hi => ⟨?_, trivial⟩, fun k _ hk => ⟨?_, trivial⟩⟩
    · simpa [Cmd.Sat, Tm.eval, cellVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
        (show i < ws.length by omega)] using hr i (by omega)
    · refine (cellBlock_iff (ρ := cellVal lv syms ws) (by rw [hs]) fun c hc h0 => ?_).mpr
        ⟨fun i _ => htop _, fun c hc => cellVal_state lv syms ws hc⟩
      rw [cellVal_state lv syms ws hc, spOutOdd_prev hk h0]
  · have hd := digest_out hsl (a := cellVal lv syms ws (.state (13 * (guest_const% DA_CELL_BLOCKS - 1))))
      (b := cellVal lv syms ws (.state (13 * (guest_const% DA_CELL_BLOCKS - 1) + 1)))
      (c := cellVal lv syms ws (.state (13 * (guest_const% DA_CELL_BLOCKS - 1) + 2))) fun j hj => by
        rcases j with _ | _ | _ | j
        · exact cellVal_state lv syms ws (k := guest_const% DA_CELL_BLOCKS - 1) (c := 0) (by omega)
        · exact cellVal_state lv syms ws (k := guest_const% DA_CELL_BLOCKS - 1) (c := 1) (by omega)
        · exact cellVal_state lv syms ws (k := guest_const% DA_CELL_BLOCKS - 1) (c := 2) (by omega)
        · omega
    have hw : ∀ e, ws.getD e 0 = cellVal lv syms ws (.w e) := fun _ => rfl
    rw [cellRets, ← hd]
    simp only [cellRef, List.map_cons, List.map_nil, Tm.eval, eval_dotTm, List.cons_append,
      List.nil_append, LeanDa.cellSymbols, hw]
    rfl

end
end LeanVM.Guest.B1.Da
