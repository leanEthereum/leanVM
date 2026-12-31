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

`ChainR.state` and `ChainR.honest_state` (`B1/Digest/Chain.lean`) read a chain of whole blocks from
the state after a prefix of bytes. leanPCS's hashes carry their state through records, a pair of
blocks a record, so their frames are read from the state a record holds, whatever it is
(`ChainR.stateFrom`, `RecState.of_chain`).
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

/-- **A chain that writes its state in the even layout writes the state after its words' bytes** from the state `S0`. -/
theorem ChainR.stateFrom {init cells out : List E} {S0 : KeccakState} {B : ℕ} (h0 : InitR init S0)
    (hB : 0 < B) (h : ChainR init cells B (.state .even) out) :
    InitR out (absorbChunks B S0 (cellsBytes cells)) := fun c =>
  (h.writes h0 hB).cell_all (odd := false) (absorbFlags_last _ hB) c

/-- **The cells of the state after a chain's words hold it** from the state `S0`: words with zero top limbs, the half word
of an even last block eight bytes. -/
theorem ChainR.of_stateFrom {init cells : List E} {S0 : KeccakState} {B : ℕ} (h0 : InitR init S0)
    (hc : ∀ c ∈ cells, c.limb 2 = 0) (hB : 0 < B)
    (h8 : (B - 1) % 2 = 0 → WordHolds 8 (cells.getD (17 * (B - 1) / 2 + 8) 0)) :
    ChainR init cells B (.state .even) (stateCells (absorbChunks B S0 (cellsBytes cells))) := by
  refine ChainR.of_writes hB h0 (fun i => ?_) h8 (length_stateCells _)
    ((keccakWrites_state (o := .even) (absorbFlags_last _ hB)).mpr fun c => ?_)
  · rw [List.getD_eq_getElem?_getD]
    cases hx : cells[i]? with
    | none => exact limb_zero 2
    | some a => exact hc a (List.mem_of_getElem? hx)
  · rw [show KeccakOutLayout.even.layout = cellLayout false from rfl, stateWord_cells]
    exact getD_ofFn13 _ c

/-- A record of thirteen words holding a state is that state's record. -/
theorem RecAt.recState {rd : Reader} {p : E} {ws : List E} {S : KeccakState} (h : RecAt rd p ws)
    (hS : InitR ws S) : RecState rd p S := by
  rw [RecState, ← InitR.eq_stateCells h.1 hS]
  exact h

/-- **A record written by a chain of whole blocks from a record's state holds the state after
them.** -/
theorem RecState.of_chain {rd : Reader} {p q : E} {S0 : KeccakState} {init cells out : List E}
    {B : ℕ} (hS : RecState rd p S0) (hi : RecAt rd p init) (hB : 0 < B)
    (h : ChainR init cells B (.state .even) out) (ho : RecAt rd q out) :
    RecState rd q (absorbChunks B S0 (cellsBytes cells)) :=
  ho.recState (h.stateFrom (hS.initR hi) hB)

/-- **One block in the even layout reads its cell `8` as eight bytes.** -/
theorem ChainR.half_one {init P : List E} {last : KeccakWrite} {out : List E} {S0 : KeccakState} (h0 : InitR init S0)
    (h : ChainR init P 1 last out) : (P.getD 8 0).limb 1 = 0 := by
  obtain ⟨ws, lo, hi, -, hw⟩ := h
  have := ((keccakHolds_cells (odd := false) rfl).mp (hw 0 Nat.one_pos).2.2).1.2
  change ((blockIns init P lo hi 1 ws 0).getD 8 0).limb 1 = 0 at this
  rw [getD_blockIns _ _ _ _ _ _ _ (by decide), limb_add, prevCell, ite_eq_left rfl, show init.getD 8 0 = _ from h0 8,
    show (cellsOfState S0 false 8).limb 1 = 0 from rfl, zero_add] at this
  simpa [chainWord] using this

/-- A word whose upper limbs are zero holds eight bytes. -/
theorem wordHolds_eight {x : E} (h2 : x.limb 2 = 0) (h1 : x.limb 1 = 0) : WordHolds 8 x := by
  have e := eq_ofLimbs_of_limb2 h2
  rw [h1] at e
  rw [e]
  exact wordHolds_lowHalf _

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

/-- A state's thirteen words, in the even layout. -/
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
