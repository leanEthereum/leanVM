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
  cells in the middle of a longer one;
* `cellN`, `RecState.load`, `RecState.load_eq`: a record's cells, by number;
* **`keccakWords_block`**: one `KECCAK` on rate words that are a state's cells plus a block's is
  `absorbBlock` of the block (`blockWords`); `keccakWrites_range`: the thirteen cells it writes.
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

/-! ## A state's cells, by number -/

/-- Cell `c` of the state `S` in the layout `odd`, zero past the thirteenth. -/
def cellN (S : KeccakState) (odd : Bool) (c : ℕ) : E :=
  if h : c < 13 then cellsOfState S odd ⟨c, h⟩ else 0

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

/-- **A record's cell reads its state's.** -/
theorem RecState.load {rd : Reader} {p : E} {S : KeccakState} (h : RecState rd p S) {i : ℕ}
    (hi : i < 13) : LoadHolds rd p i (cellN S false i) := by
  have hc : (Digest.stateCells S)[i]'(by rw [length_stateCells]; exact hi) = cellN S false i := by
    unfold Digest.stateCells
    rw [List.getElem_ofFn]
    exact (cellN_fin S false ⟨i, hi⟩).symm
  rw [← hc]
  exact h.2 i _

/-- **A word read at a record's cell is its state's.** -/
theorem RecState.load_eq {rd : Reader} {p : E} {S : KeccakState} (h : RecState rd p S) {i : ℕ}
    (hi : i < 13) {w : E} (hw : LoadHolds rd p i w) : w = cellN S false i :=
  loadHolds_unique hw (h.load hi)

/-- Entry `i` of a list given by a function of its index. -/
theorem getD_range_map (F : ℕ → E) {n i : ℕ} (hi : i < n) :
    ((List.range n).map F).getD i 0 = F i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-! ## One `KECCAK`, its rate and capacity words given -/

/-- A `KECCAK`'s seventeen read words: nine rate words `f`, four capacity words `g`, zero slots. -/
def blockWords (f g : ℕ → E) : List E :=
  (List.range 9).map f ++ (List.range 4).map g ++ List.replicate 4 0

theorem length_blockWords (f g : ℕ → E) : (blockWords f g).length = 17 := by
  simp [blockWords]

theorem getD_blockWords_rate (f g : ℕ → E) {c : ℕ} (hc : c < 9) :
    (blockWords f g).getD c 0 = f c := by
  rw [blockWords, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simpa using hc), ← List.getD_eq_getElem?_getD,
        getD_range_map f hc]

theorem getD_blockWords_cap (f g : ℕ → E) {c : ℕ} (h9 : 9 ≤ c) (hc : c < 13) :
    (blockWords f g).getD c 0 = g (c - 9) := by
  rw [blockWords, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hc),
    List.getElem?_append_right (by simpa using h9), List.length_map, List.length_range,
    ← List.getD_eq_getElem?_getD, getD_range_map g (by omega)]

theorem getD_blockWords_slot (f g : ℕ → E) {c : ℕ} (hc : 13 ≤ c) :
    (blockWords f g).getD c 0 = 0 := by
  rw [blockWords, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simpa using hc),
    List.getElem?_replicate]
  split <;> rfl

/-- **One `KECCAK` whose rate words are a state's cells plus a block's and whose capacity words
are the state's** absorbs the block: the block's cells have zero top limbs, and the output cells
are those of `absorbBlock`. -/
theorem keccakWords_block {flags : KeccakFlags} (hv : flags.val = false) {S : KeccakState}
    {blk : List E} {f g : ℕ → E}
    (hf : ∀ c < 9, f c = cellN S flags.odd c + blk.getD c 0)
    (hg : ∀ k < 4, g k = cellN S flags.odd (9 + k)) (outs : List E) :
    Ref.KeccakWords (blockWords f g) outs flags ↔
      outs.length = keccakOutCount flags ∧ (∀ i < 9, (blk.getD i 0).limb 2 = 0) ∧
        KeccakWrites flags (absorbBlock S (blockBytes flags.odd blk)) outs := by
  have hI : ∀ c : Fin 13, cells13 (blockWords f g) c =
      cellsOfState S flags.odd c + if c.val < 9 then blk.getD c 0 else 0 := fun c => by
    rw [cells13, ← cellN_fin]
    by_cases h9 : c.val < 9
    · rw [getD_blockWords_rate f g h9, hf c h9, ite_pos' h9]
    · rw [getD_blockWords_cap f g (by omega) c.isLt, hg _ (by omega), ite_neg' h9, add_zero,
        show 9 + (c.val - 9) = c.val by omega]
  constructor
  · rintro ⟨-, hl, hK⟩
    refine ⟨hl, fun i hi => ?_, hK.out_block hv hI⟩
    have ht := ((keccakHolds_noVal hv).mp hK).1 ⟨i, by omega⟩
    change ((blockWords f g).getD i 0).limb 2 = 0 at ht
    rwa [getD_blockWords_rate f g hi, hf i hi, limb_add, limb2_cellN, zero_add] at ht
  · rintro ⟨hl, ht, hw⟩
    refine ⟨length_blockWords f g, hl, KeccakHolds.of_block hv (fun c => ?_) (fun k => ?_) hI hw⟩
    · change ((blockWords f g).getD c.val 0).limb 2 = 0
      by_cases h9 : c.val < 9
      · rw [getD_blockWords_rate f g h9, hf c h9, limb_add, limb2_cellN, zero_add]
        exact ht c h9
      · by_cases h13 : c.val < 13
        · rw [getD_blockWords_cap f g (by omega) h13, hg _ (by omega)]
          exact limb2_cellN ..
        · rw [getD_blockWords_slot f g (by omega)]
          exact limb_zero 2
    · exact getD_blockWords_slot f g (by omega)

/-- **The thirteen cells a `KECCAK` writes under `state`**, given by a function of the cell. -/
theorem keccakWrites_range {flags : KeccakFlags} (hp : flags.place = none)
    (hs : flags.state = true) (O : KeccakState) (F : ℕ → E) :
    KeccakWrites flags O ((List.range 13).map F) ↔ ∀ c < 13, F c = cellN O flags.outOdd c := by
  rw [KeccakWrites, hp, written_of_state hp hs]
  constructor
  · intro h c hc
    have := h ⟨c, hc⟩ hc
    rwa [getD_range_map F hc, ← cellN_fin] at this
  · intro h c hc
    rw [getD_range_map F c.isLt, h c c.isLt, cellN_fin]

end
end LeanVM.Guest.B1.Digest
