/-
  LeanVM.Guest.B1.Opening.QueriesComplete2

  The completeness of a deeper row's leaf hash: its blocks hold at the honest values, and its digest
  is the row's.
-/

module

public import LeanVM.Guest.B1.Opening.QueriesHonest
public import LeanVM.Guest.B1.Opening.WalkMatch
import LeanVM.Guest.B1.Common.Basic
import Mathlib.Data.List.GetD

/-!
# A deeper row's leaf hash, completeness

At a free reader every `KECCAK` holds of any words, so the leaf hash holds at the honest values
(`oqLeaf_complete`, `oqLeaf_block`): its token run free, its last block's padding values set, its
digest the row's (`oqLeaf_digest`), which the walk's run starts from.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The row shapes' numbers. -/
theorem shape_nums {s : Oq} (hs : s.RowShape) :
    (s.base = 1 ∧ s.I = 64 ∧ s.ncells = 32 ∧ s.B = 4 ∧ s.chainLen = 10 ∧ s.lc = 33) ∨
    (s.base = 0 ∧ s.I = 16 ∧ s.ncells = 16 ∧ s.B = 2 ∧ s.chainLen = 6 ∧ s.lc = 16) := by
  rcases hs with ⟨hb, hI⟩ | ⟨hb, hI⟩
  · left; simp [Oq.ncells, Oq.B, Oq.chainLen, Oq.lastN, Oq.lastAt, Oq.lc, Oq.I, rate, hb, hI]
  · right; simp [Oq.ncells, Oq.B, Oq.chainLen, Oq.lastN, Oq.lastAt, Oq.lc, Oq.I, rate, hb, hI]

namespace QD

variable (d : QD) {rd : Reader} {σ : Val}

/-- The point lies before the fold's end. -/
theorem ch_lt_e : d.ch < d.e := by
  have hv : d.fo ≤ oqVal d.s d.fo := by simp only [oqVal, oqAcc, oqRO, d.oqRK_eq]; omega
  have hfo : d.ch ≤ d.fo := by rw [fo_eq]; omega
  show d.ch < oqVal d.s d.fo + 1
  omega

/-- The leaf hash's values lie in the query. -/
theorem leaf_lt_e {i : ℕ} (hi : i < d.s.chainLen) : d.b ≤ d.k1 + i ∧ d.k1 + i < d.e := by
  have h1 := d.ch_lt_e
  have h2 := d.ch_eq
  have h4 := d.k1_eq
  rw [leafVals_length] at h2
  omega

/-- The leaf's cells: `σ` at `b + m` is the row's cell `m`. -/
theorem pk_val (hv : d.Hv σ) {m : ℕ} (hm : m < d.s.ncells) : σ (.n (d.b + m)) = d.cell m := by
  have h1 := d.ch_lt_e
  have h2 := d.ch_eq
  have h4 := d.k1_eq
  rw [leafVals_length] at h2
  rw [rowVals_length] at h4
  have hI : d.s.ncells ≤ d.s.I := by
    unfold Oq.ncells; split
    · exact Nat.div_le_self _ _
    · exact le_rfl
  rw [hv _ (by omega) (by omega), val_row d (by omega)]

/-- The leaf hash's value `i`. -/
theorem leaf_val (hv : d.Hv σ) {i : ℕ} (hi : i < d.s.chainLen) :
    σ (.n (d.k1 + i)) = d.leafVals.getD i 0 := by
  obtain ⟨h1, h2⟩ := d.leaf_lt_e hi
  rw [hv _ h1 h2, val_leaf d hi]

/-- The last block's values, from the token run's end. -/
theorem last_val (hv : d.Hv σ) {i : ℕ} (hi : i < d.s.lastN) :
    σ (.n (d.k1 + d.s.B + 1 + i)) = d.lastVals.getD i 0 := by
  have hl := d.lastVals_length
  rw [show d.k1 + d.s.B + 1 + i = d.k1 + (d.s.B + 1 + i) by omega,
    d.leaf_val hv (by simp only [Oq.chainLen]; omega), leafVals,
    List.append_assoc, List.getD_append_right _ _ _ _ (by simp),
    List.length_replicate, Nat.add_sub_cancel_left, List.getD_append _ _ _ _ (by omega)]

/-- **The leaf hash's digest** at the honest values: the digest of the row. -/
theorem oqLeaf_digest (hv : d.Hv σ) :
    (σ (.n (oqDigAt d.s d.k1)), σ (.n (oqDigAt d.s d.k1 + 1))) = digestHalves d.leaf := by
  have hl := d.lastVals_length
  have e : ∀ c < 2, σ (.n (oqDigAt d.s d.k1 + c)) =
      [(digestHalves d.leaf).1, (digestHalves d.leaf).2].getD c 0 := fun c hc ↦ by
    rw [oqDigAt, show d.k1 + d.s.B + 1 + d.s.lastN + c = d.k1 + (d.s.B + 1 + d.s.lastN + c) by omega,
      d.leaf_val hv (by simp only [Oq.chainLen]; omega), leafVals,
      List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_append, List.length_replicate, hl]
    congr 1; omega
  have e0 := e 0 (by omega)
  have e1 := e 1 (by omega)
  simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ] at e0 e1
  rw [e0, e1]

/-- **The leaf hash holds at the honest values** on a free reader. -/
theorem oqLeaf_complete (hfree : rd.free = true) (hs : d.s.RowShape) (hv : d.Hv σ) :
    ∀ a, Stmt.atom a ∈ oqLeafT d.s (d.b + ·) d.k1 → a.Holds rd σ := by
  have hL := leafShape_of d.s hs
  have hl := d.lastVals_length
  have hk : ∀ {msgs outs : List V} {tok : V} {imm : ℕ} {fl : KeccakFlags}, msgs.length = 9 →
      outs.length ≤ 3 → (Atom.keccak msgs tok outs imm fl).Holds rd σ :=
    fun h1 h2 ↦ ⟨h1, h2, Or.inl hfree⟩
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨_, hb, ha⟩ := List.mem_flatten.mp ha
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hb
    simp only [oqBlockT, List.mem_singleton, Stmt.atom.injEq] at ha
    subst ha
    exact hk (by simp) (by simp)
  · unfold oqLastT at ha
    dsimp only at ha
    split at ha
    · rename_i h8
      have hN : d.s.lastN = 1 := by simp [Oq.lastN, h8]
      have hlv : d.lastVals = [oqW81 d.s] := by simp [lastVals, h8]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
      rcases ha with rfl | rfl
      · show σ _ = _
        have := d.last_val hv (i := 0) (by omega)
        rw [hlv, Nat.add_zero] at this
        exact this
      · exact hk (by simp) (by simp)
    · rename_i h8
      have hN : d.s.lastN = 3 := by simp [Oq.lastN, h8]
      have hlv : d.lastVals = [d.cell (d.s.lastAt + 6), word 1 0, oqW80 d.s] := by
        simp [lastVals, h8]
      have hlt : d.s.lastAt + 6 < d.s.ncells := by
        have h1 := hL.last
        have h2 : d.s.lc = d.s.lastAt + 8 := rfl
        omega
      have lv : ∀ i < 3, σ (.n (d.k1 + d.s.B + 1 + i)) =
          [d.cell (d.s.lastAt + 6), word 1 0, oqW80 d.s].getD i 0 := fun i hi ↦ by
        rw [d.last_val hv (by omega), hlv]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · show σ _ = σ _
        have := lv 0 (by omega)
        rw [Nat.add_zero] at this
        rw [this, d.pk_val hv hlt]
        rfl
      · exact lv 1 (by omega)
      · exact lv 2 (by omega)
      · exact hk (by simp) (by simp)

theorem oqLeafT_quiet (s : Oq) (pk : ℕ → ℕ) (kL : ℕ) : quietB (oqLeafT s pk kL) = true := by
  unfold oqLeafT oqLastT
  rw [quietB_append, quietB_flatten_map fun _ _ ↦ rfl]
  dsimp only
  split <;> rfl

/-- **The leaf hash, a block.** -/
theorem oqLeaf_block {Q : E → ℕ → Prop} (hfree : rd.free = true) (hs : d.s.RowShape)
    (hv : d.Hv σ) : BlockOkQ rd σ Q (oqLeafT d.s (d.b + ·) d.k1) :=
  blockOkQ_of_quiet (oqLeafT_quiet _ _ _) (d.oqLeaf_complete hfree hs hv)

end QD

end
end LeanVM.Guest.B1
