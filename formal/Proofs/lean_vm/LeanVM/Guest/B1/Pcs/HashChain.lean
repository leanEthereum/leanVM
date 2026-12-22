/-
  LeanVM.Guest.B1.Pcs.HashChain

  A chain of whole blocks from any state, and the record it leaves.
-/

module

public import LeanVM.Guest.B1.Digest.RecRef
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Whole blocks from any state

`ChainR.state` and `ChainR.honest_state` (`B1/Digest/Chain.lean`) read a chain of whole blocks from
the state after a prefix of bytes. leanPCS's hashes carry their state through records, a pair of
blocks a record, so their frames are read from the state a record holds, whatever it is:

* `ChainR.stateFrom`: a chain of `B` blocks without padding from the state `S0` writes
  `absorbChunks B S0` of its cells' bytes;
* `ChainR.of_stateFrom`: the cells of that state hold the chain;
* `RecState.of_chain`: the same on records;
* `absorbChunks_add`, `cellsBytes_take`, `readsAt_sub`: blocks absorbed in two runs, and a run's
  cells in the middle of a longer one.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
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

/-- **A chain of whole blocks without padding from the state `S0` writes the state after them.** -/
theorem ChainR.stateFrom {init cells out : List E} {S0 : KeccakState} {B : ℕ} (h0 : InitR init S0)
    (hB : 0 < B) (h : ChainR init cells B false out) :
    InitR out (absorbChunks B S0 (cellsBytes cells)) := by
  obtain ⟨ws, hw⟩ := h
  have hW := ChainR.writes h0 hw (B - 1) (by omega)
  rw [ite_eq_left (by omega)] at hW
  have hwc := chain_last (P := cells) (S0 := S0) (O := chainOut S0 cells)
    (fun k _ => chainOut_eq ..) hB
  have hall : (chainFlags false out.length B (B - 1)).state = true := by simp [chainFlags]
  have ho : (chainFlags false out.length B (B - 1)).outOdd = false := by
    simp [chainFlags, show B - 1 + 1 = B by omega]
  intro c
  rw [hW.cell_all rfl hall c, ho, hwc]

/-- **The cells of the state after whole blocks hold their chain** from the state `S0`. -/
theorem ChainR.of_stateFrom {init cells : List E} {S0 : KeccakState} {B : ℕ} (h0 : InitR init S0)
    (hc : ∀ c ∈ cells, c.limb 2 = 0) (hB : 0 < B) :
    ChainR init cells B false (stateCells (absorbChunks B S0 (cellsBytes cells))) := by
  have hwc := chain_last (P := cells) (S0 := S0) (O := chainOut S0 cells)
    (fun k _ => chainOut_eq ..) hB
  have hP : ∀ i, (cells.getD i 0).limb 2 = 0 := fun i => by
    rw [List.getD_eq_getElem?_getD]
    cases hx : cells[i]? with
    | none => exact limb_zero 2
    | some a => exact hc a (List.mem_of_getElem? hx)
  refine ChainR.of_writes h0 hP ?_ ?_
  · simp [length_stateCells, keccakOutCount, KeccakFlagBits.written, chainFlags]
  · have ho : (chainFlags false (stateCells (absorbChunks B S0 (cellsBytes cells))).length B
        (B - 1)).outOdd = false := by simp [chainFlags, show B - 1 + 1 = B by omega]
    unfold KeccakWrites
    rw [chainFlags_place, ho, hwc]
    exact fun c _ => getD_ofFn13 _ c

/-- The record of a state holds its cells. -/
theorem RecState.recAt {rd : Reader} {p : E} {S : KeccakState} (h : RecState rd p S) :
    RecAt rd p (stateCells S) := h

/-- A record of thirteen words holding a state is that state's record. -/
theorem RecAt.recState {rd : Reader} {p : E} {ws : List E} {S : KeccakState} (h : RecAt rd p ws)
    (hS : InitR ws S) : RecState rd p S := by
  rw [RecState, ← InitR.eq_stateCells h.1 hS]
  exact h

/-- **A record written by a chain of whole blocks from a record's state holds the state after
them.** -/
theorem RecState.of_chain {rd : Reader} {p q : E} {S0 : KeccakState} {init cells out : List E}
    {B : ℕ} (hS : RecState rd p S0) (hi : RecAt rd p init) (hB : 0 < B)
    (h : ChainR init cells B false out) (ho : RecAt rd q out) :
    RecState rd q (absorbChunks B S0 (cellsBytes cells)) :=
  ho.recState (h.stateFrom (hS.initR hi) hB)

end
end LeanVM.Guest.B1.Digest
