module

public import ProverAsm.Model.Witness.Columns.Targets
public import ProverAsm.Model.Witness.Columns.Stages
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs

/-!
# The values `build` writes

What each stage writes against the columns of `colsOf`: the committed states against `q_keccak`
(`stateSlotsAt_eq`), a memory cell's values against the memory's columns (`cellValues_eq`), and a
bytecode counter against `bytecodeFinalCounters`; then the run's data that `build` reads, related
to the rows (`RunAgrees`), and the options `build` reads back (`mapM_eq_some`).
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Columns

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Prover

/-- **The run's data `build` reads, against the rows**: the memory image's cells hold the image's
words and count their reads (`g^count` is the cell's counter), within the powers `build`
tabulates; each bytecode slot's count likewise; and the `KECCAK` steps' blocks are the input states
of the `KECCAK` rows. -/
structure RunAgrees {κ : Nat} (img : MemoryImage κ) (acc : Rows) (r : Run) : Prop where
  memLen : r.mem.len = 2 ^ κ
  memWord : ∀ i : Fin (2 ^ κ), (r.mem.cell i).word = img i
  memCount : ∀ i < 2 ^ κ, (r.mem.cell i).count < r.span ∧ g ^ (r.mem.cell i).count = acc.mem.getD i 0
  bcCount : ∀ i < acc.bc.size,
    r.bytecodeCount.getD i 0 < r.span ∧ g ^ r.bytecodeCount.getD i 0 = acc.bc.getD i 0
  keccakRows : r.keccakRows = (acc.tabs.getD 5 #[]).size
  blocksSize : r.blocks.size = r.keccakRows
  blocks : ∀ x < r.keccakRows, r.blocks.getD x zeroState = inState (acc.tabs.getD 5 #[]) x

theorem getD_gPowers {n k : Nat} (hk : k < n) : (gPowers n).getD k 0 = g ^ k := by
  simp [gPowers, Array.getD_eq_getD_getElem?, hk]

theorem laneK_inState (R : Array (Array K)) (x : Nat) {k : Nat} (hk : k < 25) :
    laneK (inState R x) k = cellAt R x (keccakIn + k) := by
  simp [laneK, inState, Keccak.lane, Array.getD_eq_getD_getElem?, hk]

theorem laneK_zeroState (k : Nat) : laneK zeroState k = 0 := by
  unfold laneK zeroState Keccak.lane
  rw [Array.getD_eq_getD_getElem?]
  by_cases hk : k < 25 <;> simp [hk] <;> rfl

theorem cellAt_ge {R : Array (Array K)} {x : Nat} (hx : R.size ≤ x) (i : Nat) : cellAt R x i = 0 := by
  simp [cellAt, Array.getElem?_eq_none hx]

/-- **The committed states** are `q_keccak`'s state slots. -/
theorem stateSlotsAt_eq (R : Array (Array K)) (h : Nat) (blocks : Array KeccakState)
    (hsize : blocks.size = R.size) (hb : ∀ x < R.size, blocks.getD x zeroState = inState R x)
    {x : Nat} (hx : x < 2 ^ h) {k : Nat} (hk : k < qkeccakSlots) :
    (stateSlotsAt blocks x)[k] = (qkeccakColumn R h (midStates R h)).getD (k * 2 ^ h + x) 0 := by
  rw [qkeccakSlots_eq] at hk
  rw [getD_qkeccakColumn R h _ (by omega) hx, getD_midStates R h x hx]
  simp only [stateSlotsAt, Vector.getElem_ofFn, keccakDepth_eq, show k < 50 from hk, ↓reduceIte]
  by_cases hxs : x < R.size
  · rw [hb x hxs]
    simp only [hxs, ↓reduceIte]
    split_ifs with h25
    · exact laneK_inState R x h25
    · rfl
  · have hz : blocks.getD x zeroState = zeroState := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (show blocks.size ≤ x by omega)]
    rw [hz]
    simp only [hxs, ↓reduceIte]
    split_ifs with h25
    · rw [laneK_zeroState, cellAt_ge (by omega)]
    · rfl

/-- **The committed states are `write_committed`'s column**: a column `col` of lanes whose slot `s`
of step `x` is lane `s mod 25` of step `x`'s input after `depth · (s / 25)` rounds (the conclusion
of the Keccak reduction's `writeCommitted_col`, at `slots = 50`, `depth = 12`) holds, as words,
`stateSlotsAt`, the values `Blocks::place` writes. -/
theorem stateSlotsAt_of_col (inputs : Array KeccakState) (n slots depth : Nat) (col : Nat → UInt64)
    (hslots : slots = qkeccakSlots) (hdepth : depth = keccakDepth)
    (hcol : ∀ {s x : Nat}, s < slots → x < n → col (s * n + x) =
      Keccak.lane (roundsOf 0 (depth * (s / 25)) (inputs[x]?.getD zeroState)) (s % 25))
    {x : Nat} (hx : x < n) {k : Nat} (hk : k < qkeccakSlots) :
    K.ofLane (col (k * n + x)) = (stateSlotsAt inputs x)[k] := by
  subst hslots hdepth
  rw [hcol hk hx, keccakDepth_eq]
  rw [qkeccakSlots_eq] at hk
  simp only [stateSlotsAt, Vector.getElem_ofFn, Array.getD_eq_getD_getElem?]
  split_ifs with h25
  · rw [show k / 25 = 0 by omega, show k % 25 = k by omega]
    rfl
  · rw [show k / 25 = 1 by omega, show k % 25 = k - 25 by omega]
    rfl

/-- A memory cell's values are the memory's columns' words. -/
theorem cellValues_eq {κ : Nat} (img : MemoryImage κ) (acc : Rows) (r : Run)
    (hr : RunAgrees img acc r) (logs : List Nat) {i : Nat} (hi : i < 2 ^ κ) {c : Nat} (hc : c < 4) :
    memValue (gPowers r.span) r.mem i c hc = ((colsOf img acc logs).getD c #[]).getD i 0 := by
  rw [colsOf_getD img acc logs (by omega)]
  have hcell : cellIn (r.mem.page (i >>> pageLog)) i = r.mem.cell i := rfl
  have hw := hr.memWord ⟨i, hi⟩
  obtain ⟨hlt, hg⟩ := hr.memCount i hi
  unfold memValue cellValues columnAt
  rw [hcell]
  interval_cases c
  · simp [Array.getD_eq_getD_getElem?, hi, hw]
  · simp [Array.getD_eq_getD_getElem?, hi, hw]
  · simp [Array.getD_eq_getD_getElem?, hi, hw]
  · simp only [Vector.getElem_mk, List.getElem_toArray]
    simp only [show ¬ (3 : Nat) = 0 by decide, show ¬ (3 : Nat) = 1 by decide,
      show ¬ (3 : Nat) = 2 by decide, ↓reduceIte]
    rw [getD_gPowers hlt, hg]
    rfl

/-- A list mapped by a function that succeeds everywhere. -/
theorem list_mapM_eq_some {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ (l : List α), (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a (by simp), list_mapM_eq_some f g l (fun x hx ↦ h x (by simp [hx]))]
    rfl

/-- **An array mapped by a function that succeeds everywhere.** -/
theorem mapM_eq_some {α β : Type} (A : Array α) (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ A, f x = some (g x)) : A.mapM f = some (A.map g) := by
  rw [Array.mapM_eq_mapM_toList, list_mapM_eq_some f g _ (fun x hx ↦ h x (by simpa using hx))]
  apply congrArg some
  apply Array.ext'
  simp

end ProverAsm.Model.Witness.Columns

end
