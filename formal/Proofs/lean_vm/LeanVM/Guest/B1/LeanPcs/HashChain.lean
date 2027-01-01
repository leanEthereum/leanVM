/-
  LeanVM.Guest.B1.LeanPcs.HashChain

  A chain of whole blocks from any state, and the record it leaves.
-/

module

public import LeanVM.Guest.B1.Digest.RecRef
public import LeanVM.ToMathlib.List
import LeanVM.Core.Value.Tower
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Whole blocks from any state

leanPCS's hashes carry their state through records, a pair of blocks a record, so their frames are read from the state a
record holds, whatever it is (`RecState.of_chain`, on `ChainR.stateFrom`), and its cells by number (`cellN`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- Blocks absorbed in two runs, the second reading the bytes after the first's. -/
theorem absorbChunks_add (n m : ℕ) (S : KeccakState) (bs : List UInt8) :
    absorbChunks (n + m) S bs = absorbChunks m (absorbChunks n S bs) (bs.drop (rate * n)) := by
  induction n generalizing S bs with
  | zero => simp [absorbChunks]
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by ring, absorbChunks, ih, absorbChunks, List.drop_drop]
    congr 2
    ring

/-- The bytes of the first cells. -/
theorem cellsBytes_take (cs : List E) (m : ℕ) :
    cellsBytes (cs.take m) = (cellsBytes cs).take (16 * m) := by
  induction cs generalizing m with
  | nil => simp
  | cons c cs ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [List.take_succ_cons, cellsBytes_cons, ih, cellsBytes_cons,
        show 16 * (m + 1) = 16 + 16 * m by ring, ← length_cellBytes c, List.take_length_add_append]

/-- A run's words from `a`, `b` of them, are a run at `p · g^a`. -/
theorem readsAt_sub {rd : Reader} {p : E} {xs : List E} (h : ReadsAt rd p xs) (a b : ℕ) :
    ReadsAt rd (p * gen ^ a) ((xs.drop a).take b) := fun k hk => by
  rw [List.length_take, List.length_drop] at hk
  rw [loadHolds_mul_gen_pow, List.getElem_take, List.getElem_drop]
  exact h (a + k) (by omega)

/-- A record of thirteen words holding a state is that state's record. -/
theorem RecAt.recState {rd : Reader} {p : E} {ws : List E} {S : KeccakState} (h : RecAt rd p ws)
    (hS : InitR ws S) : RecState rd p S := by
  rw [RecState, ← InitR.eq_stateCells h.1 hS]
  exact h

/-- **A record written by a chain of whole blocks from a record's state holds the state after
them.** -/
theorem RecState.of_chain {rd : Reader} {p q : E} {S0 : KeccakState} {init cells out : List E}
    {B : ℕ} (hS : RecState rd p S0) (hi : RecAt rd p init) (hB : 0 < B)
    (h : ChainR init cells B 0 out) (ho : RecAt rd q out) :
    RecState rd q (absorbChunks B S0 (cellsBytes cells)) :=
  ho.recState (h.stateFrom (hS.initR hi) hB)

/-- **One block in layout `0` reads its cell `8` as eight bytes.** -/
theorem ChainR.half_one {init P : List E} {last : KeccakOutputLayout} {out : List E} {S0 : KeccakState}
    (h0 : InitR init S0) (h : ChainR init P 1 last out) : (P.getD 8 0).limb 1 = 0 := by
  obtain ⟨_, _, _, hc⟩ := h.keccakChain h0
  simpa [chainWord] using (wordHolds_eight_iff.mp (hc.word8_holds Nat.one_pos rfl)).2

/-! ## A state's cells, by number -/

/-- Cell `c` of the state `S` in the layout `odd`, zero past the thirteenth. -/
def cellN (S : KeccakState) (odd : Bool) (c : ℕ) : E :=
  if h : c < 13 then cellsOfState S odd ⟨c, h⟩ else 0

/-- `cellN` at a cell number of the layout. -/
theorem cellN_fin (S : KeccakState) (odd : Bool) (c : Fin 13) :
    cellN S odd c = cellsOfState S odd c := by
  unfold cellN
  split
  · rfl
  · exact absurd c.isLt ‹_›

/-- A state's cells have zero top limbs. -/
theorem limb2_cellN (S : KeccakState) (odd : Bool) (c : ℕ) : (cellN S odd c).limb 2 = 0 := by
  unfold cellN
  split
  · rfl
  · exact limb_zero 2

/-- A state's thirteen words, in layout `0`. -/
theorem getD_stateCells (S : KeccakState) {c : ℕ} (hc : c < 13) : (Digest.stateCells S).getD c 0 = cellN S false c :=
  (getD_ofFn13 _ ⟨c, hc⟩).trans (cellN_fin S false ⟨c, hc⟩).symm

/-- **A record's cell reads its state's.** -/
theorem RecState.load {rd : Reader} {p : E} {S : KeccakState} (h : RecState rd p S) {i : ℕ}
    (hi : i < 13) : LoadHolds rd p i (cellN S false i) := by
  rw [← getD_stateCells S hi, List.getD_eq_getElem _ _ (by rw [length_stateCells]; exact hi)]
  exact h.2 i _

/-- **A word read at a record's cell is its state's.** -/
theorem RecState.load_eq {rd : Reader} {p : E} {S : KeccakState} (h : RecState rd p S) {i : ℕ}
    (hi : i < 13) {w : E} (hw : LoadHolds rd p i w) : w = cellN S false i :=
  loadHolds_unique hw (h.load hi)

end
end LeanVM.Guest.B1.Digest
