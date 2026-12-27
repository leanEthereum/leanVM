/-
  LeanVM.Guest.B1.LeanPcs.CapHonest

  A cap that passes the walk's checks, laid in memory level by level, passes `lean_pcs_cap`.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Cap
public import LeanVM.Guest.LeanPcs.Ties
import LeanVM.Core.Value.Bits

/-!
# The honest cap passes `lean_pcs_cap`

The statement's prover hints a level's cap level by level from the root (`Prover.leanPcsCapPushes`):
the node `i` of the level `c` below the root at the cells of the node `2^c + i`, and its flag, `1`
where a path passes through it. `CapMem` says that a cap `capK`, `flagK`, by level and index
(`LeanPcs.CapOk`'s numbering), lies in memory so.

* **`capSteps_of_capMem`**: where the cap passes `LeanPcs.CapOk` and its root is flagged, every
  node passes `lean_pcs_cap`'s check (`CapStep`);
* **`lean_pcs_cap_of_capMem`**: so `lean_pcs_cap`'s relation holds on it;
* **`lean_pcs_cap_of_walk`**: the instance at the cap the openings of a walk give (`labelOf`,
  `capFlag`, which the statement's `Prover.leanPcsCapNode` and `leanPcsCapFlag` are, `Guest/LeanPcs/Ties.lean`).
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open _root_.LeanPcs

@[expose] public section

/-- **A cap of `cd` levels lies in memory, level by level**, in a tree of `height` levels: for
`c ≤ cd` and `i < 2^c`, the node `capK (height - c) i` at the cells of the node `2^c + i`; below
the root, its flag's cell holds `1` where `flagK (height - c) i` and `0` where not; the root's flag
cell holds `1`. -/
structure CapMem (rd : Reader) (cap flags : E) (cd height : ℕ) (capK : ℕ → ℕ → Digest320)
    (flagK : ℕ → ℕ → Prop) : Prop where
  root : LoadHolds rd flags 1 1
  node : ∀ c ≤ cd, ∀ i < 2 ^ c, NodeAt rd (cap * gen ^ (3 * (2 ^ c + i))) (capK (height - c) i)
  flag : ∀ c, 1 ≤ c → c ≤ cd → ∀ i < 2 ^ c, ∃ f, LoadHolds rd flags (2 ^ c + i) f ∧
    (f = 0 ∨ f = 1) ∧ (f ≠ 0 ↔ flagK (height - c) i)

/-- A node's number from the root is a level and an index in it. -/
theorem exists_level_index {x cd : ℕ} (hx1 : 1 ≤ x) (hx : x < 2 ^ cd) :
    ∃ c i, c < cd ∧ i < 2 ^ c ∧ x = 2 ^ c + i := by
  have hle : 2 ^ x.log2 ≤ x := Nat.log2_self_le (by omega)
  have hlt : x < 2 ^ (x.log2 + 1) := Nat.lt_log2_self
  refine ⟨x.log2, x - 2 ^ x.log2, ?_, ?_, by omega⟩
  · exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hle hx)
  · rw [pow_succ] at hlt
    omega

private theorem isInK_bit {f : E} (h : f = 0 ∨ f = 1) : IsInK f := by
  rcases h with rfl | rfl
  · simpa using ofK_isInK 0
  · simpa using gen_pow_isInK 0

/-- **A cap in memory that passes the walk's checks passes `lean_pcs_cap`'s**, node by node. -/
theorem capSteps_of_capMem {rd : Reader} {cap flags : E} {cd height : ℕ} {root : Digest320}
    {capK : ℕ → ℕ → Digest320} {flagK : ℕ → ℕ → Prop} (hcd : cd ≤ height)
    (hok : CapOk treeHash root (height - cd) height capK flagK) (hroot : flagK height 0)
    (hm : CapMem rd cap flags cd height capK flagK) :
    ∀ x, 1 ≤ x → x < 2 ^ cd → CapStep rd cap flags x := by
  intro x hx1 hx
  obtain ⟨c, i, hc, hi, rfl⟩ := exists_level_index hx1 hx
  -- the node's flag, its cell's word and its level in `CapOk`'s numbering
  have hflag : ∃ f, LoadHolds rd flags (2 ^ c + i) f ∧ (f = 0 ∨ f = 1) ∧
      (f ≠ 0 ↔ flagK (height - c) i) := by
    rcases Nat.eq_zero_or_pos c with rfl | hc0
    · obtain rfl : i = 0 := by simpa using hi
      exact ⟨1, hm.root, Or.inr rfl, by simpa using hroot⟩
    · exact hm.flag c hc0 (by omega) i hi
  obtain ⟨f, hf, hbit, hfk⟩ := hflag
  have hk1 : height - cd ≤ height - c - 1 := by omega
  have hk2 : height - c - 1 < height := by omega
  have hk : height - c - 1 + 1 = height - c := by omega
  have hi' : i < 2 ^ (height - (height - c - 1 + 1)) := by
    rw [hk, show height - (height - c) = c by omega]
    exact hi
  have hkc : height - (c + 1) = height - c - 1 := by omega
  have e0 : 2 ^ (c + 1) + 2 * i = 2 * (2 ^ c + i) := by rw [pow_succ]; omega
  have e1 : 2 ^ (c + 1) + (2 * i + 1) = 2 * (2 ^ c + i) + 1 := by rw [pow_succ]; omega
  have hi2 : 2 * i + 1 < 2 ^ (c + 1) := by rw [pow_succ]; omega
  refine ⟨f, hf, isInK_bit hbit, fun hf0 ↦ ?_, fun hne ↦ ?_⟩
  · have hidle := hok.idle _ hk1 hk2 i hi' (by rw [hk]; exact fun h ↦ hfk.mpr h hf0)
    rw [← hkc] at hidle
    obtain ⟨f0, hl0, -, hz0⟩ := hm.flag (c + 1) (by omega) (by omega) (2 * i) (by omega)
    obtain ⟨f1, hl1, -, hz1⟩ := hm.flag (c + 1) (by omega) (by omega) (2 * i + 1) hi2
    rw [e0] at hl0
    rw [e1] at hl1
    have h0 : f0 = 0 := by_contra fun h ↦ hidle.1 (hz0.mp h)
    have h1 : f1 = 0 := by_contra fun h ↦ hidle.2 (hz1.mp h)
    exact ⟨h0 ▸ hl0, h1 ▸ hl1⟩
  · have hhash := hok.hashed _ hk1 hk2 i hi' (by rw [hk]; exact hfk.mp hne)
    rw [hk, ← hkc] at hhash
    have hn := hm.node c (by omega) i hi
    have hl := hm.node (c + 1) (by omega) (2 * i) (by omega)
    have hr := hm.node (c + 1) (by omega) (2 * i + 1) hi2
    rw [e0] at hl
    rw [e1] at hr
    rw [hhash] at hn
    exact ⟨_, _, hl, hr, hn⟩

/-- **`lean_pcs_cap` holds on a cap in memory that passes the walk's checks**, its root flagged. -/
theorem lean_pcs_cap_of_capMem {rd : Reader} {cap flags : E} {cd height : ℕ} {root : Digest320}
    {capK : ℕ → ℕ → Digest320} {flagK : ℕ → ℕ → Prop} (hcd : cd ≤ height)
    (hok : CapOk treeHash root (height - cd) height capK flagK) (hroot : flagK height 0)
    (hm : CapMem rd cap flags cd height capK flagK) :
    coreProgram.Rel rd fn_idx% «lean_pcs_cap» [cap, flags, gen ^ 2 ^ cd] [] :=
  lean_pcs_cap_complete Nat.one_le_two_pow (capSteps_of_capMem hcd hok hroot hm)

/-- **`lean_pcs_cap` holds on the cap a walk's openings give**, laid in memory level by level: the
labelling's nodes (`labelOf`), flagged where a path passes (`capFlag`). -/
theorem lean_pcs_cap_of_walk {rd : Reader} {cap flags : E} {cd height : ℕ} {root : Digest320}
    {ops : List Opening} (hcd : cd ≤ height) (hw : Walk treeHash root height ops)
    (hne : ops ≠ [])
    (hm : CapMem rd cap flags cd height (labelOf treeHash root height ops) (capFlag ops)) :
    coreProgram.Rel rd fn_idx% «lean_pcs_cap» [cap, flags, gen ^ 2 ^ cd] [] := by
  obtain ⟨o, tl, rfl⟩ := List.exists_cons_of_ne_nil hne
  exact lean_pcs_cap_of_capMem hcd (hw.capOk (height - cd))
    ⟨o, List.mem_cons_self, Nat.div_eq_of_lt (hw.lt o List.mem_cons_self)⟩ hm

end
end LeanVM.Guest.B1.LeanPcs
