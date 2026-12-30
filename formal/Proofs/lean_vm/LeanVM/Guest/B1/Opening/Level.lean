/-
  LeanVM.Guest.B1.Opening.Level

  A level's paths against its checked cap: the positions do not decrease, two neighbours at two
  positions agree where their paths meet, two at one position are one path with one fold, and
  every opening passes `openOneWithHash` against the level's root.
-/

module

public import LeanVM.Guest.B1.Opening.Witness
public import LeanVM.Guest.B1.Merkle.Climb
public import LeanVM.Protocol.OpenDecode
public import LeanVM.Guest.B1.Merkle.Meaning
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring

/-!
# A level's paths

`opening_queries`' meaning (`MeaningOpeningQueries`) ties each path to the one before it;
`verify_merkle_cap`'s (`MeaningVerifyMerkleCap`) hashes the cap's flagged nodes up to the root.
Together, of the openings `ws.map (toOpening rd cap cd (pd + cd))` (a path's siblings below the
cap, then the cap's, read off its cells):

* `lt_of_tied`: a path's position is above the one's before it;
* `capPinned_all`: every path lands on its cap leaf, a path parting below the cap or at the same
  position on the leaf of the one before it (`TiedAt.node_eq`: from the parting level up the two
  have the same nodes);
* `cap_anc`: up the cap from a flagged leaf, the cells of its ancestors are the climb's nodes,
  the root's the last;
* `pairAgrees_tied`: two neighbours agree (`PairAgrees`, `pairAgrees_of_tie`), parting below the
  cap by the tie, in the cap by its cells;
* **`level_opened`**: the positions do not decrease, two neighbours at two positions agree and two
  at one are one path with one fold, every opening passes `openOneWithHash` against the root, and
  each slot's record holds the position, the path's mark and the row's fold.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Whir (toOpening capSib capSibsOf)

@[expose] public section

variable {rd : Reader}

/-! ## Positions -/

theorem lt_of_div_lt {a b d : ℕ} (h : a / d < b / d) : a < b := by
  by_contra hn
  exact absurd (Nat.div_le_div_right (c := d) (not_lt.mp hn)) (not_le.mpr h)

/-- Two positions equal above bit `t`, which is `0` in the first and `1` in the second, are in
order. -/
theorem lt_of_parting {a b t : ℕ} (h1 : a / 2 ^ (t + 1) = b / 2 ^ (t + 1))
    (ha : a / 2 ^ t % 2 = 0) (hb : b / 2 ^ t % 2 = 1) : a < b := by
  have e : a / 2 ^ t / 2 = b / 2 ^ t / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ]
    exact h1
  exact lt_of_div_lt (d := 2 ^ t) (by omega)

/-- Two distinct cap leaves part at a level of the cap. -/
theorem exists_parting {p p' D : ℕ} (hp : p < 2 ^ D) (hp' : p' < 2 ^ D) (hne : p ≠ p') :
    ∃ j < D, p / 2 ^ (j + 1) = p' / 2 ^ (j + 1) ∧ p / 2 ^ j ≠ p' / 2 ^ j := by
  classical
  have hD : p / 2 ^ D = p' / 2 ^ D := by rw [Nat.div_eq_of_lt hp, Nat.div_eq_of_lt hp']
  have hex : ∃ j, p / 2 ^ j = p' / 2 ^ j := ⟨D, hD⟩
  have hm := Nat.find_spec hex
  have hmD : Nat.find hex ≤ D := Nat.find_min' hex hD
  have h0 : Nat.find hex ≠ 0 := fun h0 ↦ hne (by rw [h0, pow_zero, Nat.div_one, Nat.div_one] at hm; exact hm)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨j, by omega, ?_, Nat.find_min hex (by omega)⟩
  rw [← Nat.succ_eq_add_one, ← hj]
  exact hm

/-- **A path's position is above the one's before it.** -/
theorem lt_of_tied {pd : ℕ} {capL flagsL : E} {w w' : QW} (h : PathTied rd pd capL flagsL w w') :
    w.1 < w'.1 := by
  rcases h with ⟨h, -⟩ | ⟨t, -, h1, ha, hb, -⟩
  · exact lt_of_div_lt h
  · exact lt_of_parting h1 ha hb

/-! ## A path's nodes -/

/-- An opening's node at level `k` is its leaf's digest climbed `k` levels. -/
theorem ownAt_eq_climbNode (o : Opening) : ∀ k, k ≤ o.path.length →
    ownAt keccak256 o k = climbNode (merkleLeafDigest o.leaf) o.leafIndex o.path k
  | 0, _ => by rw [climbNode_zero]; rfl
  | k + 1, hk => by
    have hlt : k < o.path.length := hk
    rw [climbNode_succ hlt, ownAt, ownAt_eq_climbNode o k hlt.le]
    rfl

/-- Paths tied at level `t` have the same nodes above it. -/
theorem TiedAt.node_eq {pd t : ℕ} {w w' : QW} (h : TiedAt pd t w w') (ht : t < pd)
    (hl : w.2.2.length = pd) (hl' : w'.2.2.length = pd) :
    ∀ d, t + 1 + d ≤ pd → qwNode w' (t + 1 + d) = qwNode w (t + 1 + d) := by
  obtain ⟨h1, ha, hb, hs', hs, hab⟩ := h
  intro d
  induction d with
  | zero =>
    intro _
    unfold qwNode at hs' hs ⊢
    rw [Nat.add_zero, climbNode_succ (by omega), climbNode_succ (by omega), ite_pos' ha,
      ite_neg' (by omega), hs', hs]
  | succ d ih =>
    intro hd
    have e : w.1 / 2 ^ (t + 1 + d) = w'.1 / 2 ^ (t + 1 + d) := div_pow_of_le (by omega) h1
    have ih' := ih (by omega)
    unfold qwNode at ih' ⊢
    rw [← Nat.add_assoc, climbNode_succ (by omega), climbNode_succ (by omega), ih', e,
      hab (t + 1 + d) (by omega) (by omega)]

/-- A path parting from a path on its cap leaf, below the cap, lands on that leaf. -/
theorem capPinned_of_tiedAt {pd t : ℕ} {capL flagsL : E} {w w' : QW}
    (hc : CapPinned rd pd capL flagsL w) (h : TiedAt pd t w w') (ht : t < pd)
    (hl : w.2.2.length = pd) (hl' : w'.2.2.length = pd) : CapPinned rd pd capL flagsL w' := by
  have hn := h.node_eq ht hl hl' (pd - (t + 1)) (by omega)
  rw [show t + 1 + (pd - (t + 1)) = pd by omega] at hn
  have hq : w.1 / 2 ^ pd = w'.1 / 2 ^ pd := div_pow_of_le (show t + 1 ≤ pd from ht) h.1
  unfold CapPinned at hc ⊢
  rw [← hq, hn]
  exact hc

/-- A path at the position of a path on its cap leaf lands on that leaf. -/
theorem capPinned_of_sameAt {pd : ℕ} {capL flagsL : E} {w w' : QW}
    (hc : CapPinned rd pd capL flagsL w) (h : SameAt w w') : CapPinned rd pd capL flagsL w' := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold CapPinned qwNode at hc ⊢
  rw [h1, h2, h3]
  exact hc

/-- **Every path lands on its cap leaf**: the first, and each later one by its tie. -/
theorem capPinned_all {pd : ℕ} {capL flagsL : E} {ws : List QW} {P : QW → QW → Prop}
    (h0 : 0 < ws.length → CapPinned rd pd capL flagsL (ws.getD 0 default))
    (hlen : ∀ k < ws.length, (ws.getD k default).2.2.length = pd)
    (htie : ∀ k, k + 1 < ws.length →
      PathTied rd pd capL flagsL (ws.getD k default) (ws.getD (k + 1) default) ∨
        SameAt (ws.getD k default) (ws.getD (k + 1) default) ∧
          P (ws.getD k default) (ws.getD (k + 1) default)) :
    ∀ k < ws.length, CapPinned rd pd capL flagsL (ws.getD k default) := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro hk
    rcases htie k hk with (⟨-, hc⟩ | ⟨t, ht, h⟩) | ⟨h, -⟩
    · exact hc
    · exact capPinned_of_tiedAt (ih (by omega)) h ht (hlen k (by omega)) (hlen (k + 1) hk)
    · exact capPinned_of_sameAt (ih (by omega)) h

/-! ## Up the cap -/

theorem capSibsOf_length (rd : Reader) (cap : E) (D p : ℕ) : (capSibsOf rd cap D p).length = D := by
  simp [capSibsOf]

theorem capSibsOf_getD {cap : E} {D p j : ℕ} (hj : j < D) :
    (capSibsOf rd cap D p).getD j default =
      digestOfCells (memRead rd cap (2 * capSib D p j)) (memRead rd cap (2 * capSib D p j + 1)) := by
  simp [capSibsOf, List.getD_eq_getElem?_getD, hj]

theorem take_capSibsOf_succ {cap : E} {D p j : ℕ} (hj : j < D) :
    (capSibsOf rd cap D p).take (j + 1) = (capSibsOf rd cap D p).take j ++
      [digestOfCells (memRead rd cap (2 * capSib D p j)) (memRead rd cap (2 * capSib D p j + 1))] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by rw [capSibsOf_length]; exact hj)]
  simp [capSibsOf]

/-- The sibling of a cap leaf's ancestor is the ancestor of a leaf parting from it there. -/
theorem capSib_eq_capAnc {D p p' j : ℕ} (h1 : p / 2 ^ (j + 1) = p' / 2 ^ (j + 1))
    (hne : p / 2 ^ j ≠ p' / 2 ^ j) : capSib D p j = capAnc D p' j := by
  have e : p / 2 ^ j / 2 = p' / 2 ^ j / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ]
    exact h1
  unfold capSib capAnc
  generalize 2 ^ (D - j) = b
  generalize p / 2 ^ j = x at hne e ⊢
  generalize p' / 2 ^ j = y at hne e ⊢
  split <;> omega

/-- **Up the cap from a flagged leaf**: under `verify_merkle_cap`'s meaning, a digest written at
the cap's leaf `p`, which is flagged, climbs by the siblings the cap's cells hold through the
cells of the leaf's ancestors, `j` levels up for every `j ≤ D`. -/
theorem cap_anc {D : ℕ} (hD : 2 ≤ D) {cap flags r0 r1 : E}
    (hcap : MeaningVerifyMerkleCap D rd [cap, flags] [r0, r1]) {p : ℕ} (hp : p < 2 ^ D)
    {x : Digest256} (hx0 : LoadHolds rd cap (2 * (2 ^ D + p)) (digestHalves x).1)
    (hx1 : LoadHolds rd cap (2 * (2 ^ D + p) + 1) (digestHalves x).2)
    (hfl : LoadHolds rd flags (2 ^ D + p) 1) : ∀ j, j ≤ D →
      (memRead rd cap (2 * capAnc D p j), memRead rd cap (2 * capAnc D p j + 1)) =
        digestHalves (climbD x p ((capSibsOf rd cap D p).take j)) := by
  obtain ⟨cell, fl, hc, hf, hh, hpin, -⟩ := hcap
  have hD2 : 2 ^ (D + 2) = 4 * 2 ^ D := by rw [pow_add]; ring
  have hpow : ∀ j, j < D → 2 ≤ 2 ^ (D - j) := fun j hj ↦ by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 1 ≤ D - j by omega)
    simpa using this
  have hle : ∀ j, 2 ^ (D - j) ≤ 2 ^ D := fun j ↦ Nat.pow_le_pow_right (by norm_num) (by omega)
  -- every ancestor below the root is flagged: an unflagged node zeroes its children's flags
  have chain : ∀ j, 1 ≤ j → j < D → fl (capAnc D p j) ≠ 0 := by
    intro j hj1 hjD
    induction j with
    | zero => omega
    | succ j ih =>
      intro h0
      have hb := capAnc_bounds hp (show j + 1 ≤ D by omega)
      have hs := capAnc_succ (p := p) (show j < D by omega)
      have hD1 := two_pow_sub_succ (show j < D by omega)
      have hle' := hle j
      have hpw := hpow (j + 1) hjD
      obtain ⟨z0, z1⟩ := hpin (capAnc D p (j + 1)) (by omega) (by omega) h0
      have hkid : LoadHolds rd flags (capAnc D p j) 0 := by
        rcases Nat.mod_two_eq_zero_or_one (p / 2 ^ j) with hb0 | hb1
        · rw [hs, hb0, Nat.add_zero]; exact z0
        · rw [hs, hb1]; exact z1
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have e : capAnc D p 0 = 2 ^ D + p := by simp [capAnc]
        rw [e] at hkid
        exact one_ne_zero (loadHolds_unique hfl hkid)
      · have hbj := capAnc_bounds hp (show j ≤ D by omega)
        have hpj := hpow j (by omega)
        have hle2 : 2 * 2 ^ (D - j) ≤ 2 ^ D := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have hfj := (hf (capAnc D p j) (by omega) (by omega)).1
        exact ih (by omega) (by omega) (loadHolds_unique hfj hkid)
  have climb : ∀ j, j ≤ D →
      (cell (2 * capAnc D p j), cell (2 * capAnc D p j + 1)) =
        digestHalves (climbD x p ((capSibsOf rd cap D p).take j)) := by
    intro j hjD
    induction j with
    | zero =>
      have e : capAnc D p 0 = 2 ^ D + p := by simp [capAnc]
      have hpD := Nat.one_le_two_pow (n := D)
      rw [List.take_zero, e, climbD_nil, loadHolds_unique (hc _ (by omega) (by omega)) hx0,
        loadHolds_unique (hc _ (by omega) (by omega)) hx1]
    | succ j ih =>
      have hcs := ih (by omega)
      have hb := capAnc_bounds hp (show j + 1 ≤ D by omega)
      have hbj := capAnc_bounds hp (show j ≤ D by omega)
      have hs := capAnc_succ (p := p) (show j < D by omega)
      have hle2 : 2 * 2 ^ (D - (j + 1)) ≤ 2 ^ D := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hflag : capAnc D p (j + 1) = 1 ∨ fl (capAnc D p (j + 1)) ≠ 0 := by
        rcases Nat.lt_or_ge (j + 1) D with h | h
        · exact Or.inr (chain (j + 1) (by omega) h)
        · left; rw [show j + 1 = D by omega]; exact capAnc_last hp
      obtain ⟨htops, hhp⟩ := hh (capAnc D p (j + 1))
        (by have := Nat.one_le_two_pow (n := D - (j + 1)); omega) (by omega) hflag
      obtain ⟨dl, dr, hl', hr', hpar⟩ := hashesPair_digests (htops 0 (by omega))
        (htops 1 (by omega)) (htops 2 (by omega)) (htops 3 (by omega)) hhp
      have hlen : ((capSibsOf rd cap D p).take j).length = j := by
        rw [List.length_take, capSibsOf_length]; omega
      rw [take_capSibsOf_succ (by omega), climbD_snoc, hlen]
      set A := capAnc D p (j + 1) with hA
      have hcell : ∀ k, 2 ≤ k → k < 2 ^ (D + 2) → memRead rd cap k = cell k :=
        fun k h1 h2 ↦ memRead_of_load (hc k h1 h2)
      rcases Nat.mod_two_eq_zero_or_one (p / 2 ^ j) with hb0 | hb1
      · have hsib : capSib D p j = 2 * A + 1 := by
          unfold capSib; simp only [hb0, ↓reduceIte]; unfold capAnc at hs; omega
        rw [hs, hb0, Nat.add_zero, show 2 * (2 * A) = 4 * A by ring] at hcs
        have hy : dl = climbD x p ((capSibsOf rd cap D p).take j) :=
          capDigestScalars_injective (hl'.symm.trans hcs)
        have hdr : digestOfCells (memRead rd cap (2 * capSib D p j))
            (memRead rd cap (2 * capSib D p j + 1)) = dr := by
          rw [hsib, hcell _ (by omega) (by omega), hcell _ (by omega) (by omega),
            show 2 * (2 * A + 1) = 4 * A + 2 by ring, show 4 * A + 2 + 1 = 4 * A + 3 by ring]
          simp only [Prod.ext_iff] at hr'
          rw [hr'.1, hr'.2, digestOfCells_halves]
        simp only [hb0, ↓reduceIte]
        rw [← hy, hdr]
        exact hpar
      · have hsib : capSib D p j = 2 * A := by
          unfold capSib
          simp only [show ¬ (p / 2 ^ j % 2 = 0) by omega, ↓reduceIte]
          unfold capAnc at hs
          omega
        rw [hs, hb1, show 2 * (2 * A + 1) = 4 * A + 2 by ring] at hcs
        have hy : dr = climbD x p ((capSibsOf rd cap D p).take j) :=
          capDigestScalars_injective (hr'.symm.trans hcs)
        have hdl : digestOfCells (memRead rd cap (2 * capSib D p j))
            (memRead rd cap (2 * capSib D p j + 1)) = dl := by
          rw [hsib, hcell _ (by omega) (by omega), hcell _ (by omega) (by omega),
            show 2 * (2 * A) = 4 * A by ring]
          simp only [Prod.ext_iff, Nat.add_zero] at hl'
          rw [hl'.1, hl'.2, digestOfCells_halves]
        simp only [show ¬ (p / 2 ^ j % 2 = 0) by omega, ↓reduceIte]
        rw [← hy, hdl]
        exact hpar
  intro j hj
  have hb := capAnc_bounds hp hj
  have h1 := Nat.one_le_two_pow (n := D - j)
  have hle' := hle j
  rw [memRead_of_load (hc _ (by omega) (by omega)), memRead_of_load (hc _ (by omega) (by omega))]
  exact climb j hj

/-! ## An opened position's opening -/

section Opening

variable {cap flags r0 r1 : E} {cd pd : ℕ}

theorem toOpening_path_length {w : QW} (hl : w.2.2.length = pd) :
    (toOpening rd cap cd (pd + cd) w).path.length = pd + cd := by
  simp [toOpening, hl, capSibsOf_length]

theorem toOpening_getD_lt {w : QW} (hl : w.2.2.length = pd) {k : ℕ} (hk : k < pd) :
    (toOpening rd cap cd (pd + cd) w).path.getD k default = w.2.2.getD k default := by
  simp only [toOpening, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by omega)]

theorem toOpening_getD_ge {w : QW} (hl : w.2.2.length = pd) (i : ℕ) :
    (toOpening rd cap cd (pd + cd) w).path.getD (pd + i) default =
      (capSibsOf rd cap cd (w.1 / 2 ^ pd)).getD i default := by
  simp only [toOpening, List.getD_eq_getElem?_getD, Nat.add_sub_cancel]
  rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]

/-- An opening's node at a level below the cap is its path's. -/
theorem ownAt_toOpening_lt {w : QW} (hl : w.2.2.length = pd) {k : ℕ} (hk : k ≤ pd) :
    ownAt keccak256 (toOpening rd cap cd (pd + cd) w) k = qwNode w k := by
  rw [ownAt_eq_climbNode _ _ (by rw [toOpening_path_length hl]; omega)]
  unfold qwNode climbNode toOpening
  rw [List.take_append_of_le_length (by omega)]

/-- An opening's node in the cap, `j` levels above its leaf, is in its ancestor's cells. -/
theorem ownAt_toOpening_cap (hcd : 2 ≤ cd)
    (hcap : MeaningVerifyMerkleCap cd rd [cap, flags] [r0, r1]) {w : QW}
    (hl : w.2.2.length = pd) (hq : w.1 < 2 ^ (pd + cd))
    (hc : CapPinned rd pd (cap * gen ^ 2 ^ (cd + 1)) (flags * gen ^ 2 ^ cd) w) {j : ℕ}
    (hj : j ≤ cd) :
    ownAt keccak256 (toOpening rd cap cd (pd + cd) w) (pd + j) =
      digestOfCells (memRead rd cap (2 * capAnc cd (w.1 / 2 ^ pd) j))
        (memRead rd cap (2 * capAnc cd (w.1 / 2 ^ pd) j + 1)) := by
  have hp : w.1 / 2 ^ pd < 2 ^ cd := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← pow_add]
    exact hq
  obtain ⟨h0, h1, hfl⟩ := hc
  rw [loadHolds_mul_gen_pow] at h0 h1 hfl
  rw [show 2 ^ (cd + 1) + 2 * (w.1 / 2 ^ pd) = 2 * (2 ^ cd + w.1 / 2 ^ pd) by rw [pow_succ]; ring]
    at h0
  rw [show 2 ^ (cd + 1) + (2 * (w.1 / 2 ^ pd) + 1) = 2 * (2 ^ cd + w.1 / 2 ^ pd) + 1 by
    rw [pow_succ]; ring] at h1
  have ha := cap_anc hcd hcap hp h0 h1 hfl j hj
  rw [ownAt_eq_climbNode _ _ (by rw [toOpening_path_length hl]; omega)]
  have e : climbNode (merkleLeafDigest w.2.1) w.1 (w.2.2 ++ capSibsOf rd cap cd (w.1 / 2 ^ pd))
      (pd + j) = climbD (qwNode w pd) (w.1 / 2 ^ pd)
        ((capSibsOf rd cap cd (w.1 / 2 ^ pd)).take j) := by
    have ht : w.2.2.take pd = w.2.2 := List.take_of_length_le (by omega)
    have ht2 : w.2.2.take (pd + j) = w.2.2 := List.take_of_length_le (by omega)
    unfold qwNode climbNode
    rw [List.take_append, hl, Nat.add_sub_cancel_left, ht2, ht, climbD_append, hl]
  have e' : (toOpening rd cap cd (pd + cd) w) =
      ⟨w.1, w.2.1, w.2.2 ++ capSibsOf rd cap cd (w.1 / 2 ^ pd)⟩ := by
    unfold toOpening; rw [Nat.add_sub_cancel]
  rw [e', e]
  simp only [Prod.ext_iff] at ha
  rw [ha.1, ha.2, digestOfCells_halves]

/-- **An opened position's opening passes `openOneWithHash`** against the root the cap's check
returns: its row, its siblings below the cap, then the cap's. -/
theorem openOne_toOpening (hcd : 2 ≤ cd)
    (hcap : MeaningVerifyMerkleCap cd rd [cap, flags] [r0, r1]) {root : Digest256}
    (hroot : (r0, r1) = digestHalves root) {w : QW} {width : ℕ} (hw : w.2.1.length = width)
    (hl : w.2.2.length = pd) (hq : w.1 < 2 ^ (pd + cd))
    (hc : CapPinned rd pd (cap * gen ^ 2 ^ (cd + 1)) (flags * gen ^ 2 ^ cd) w) :
    Id.run (Compile.openOneWithHash (m := Id) keccak256 root (pd + cd) width
      (toOpening rd cap cd (pd + cd) w).leafIndex (toOpening rd cap cd (pd + cd) w)) = true := by
  have hp : w.1 / 2 ^ pd < 2 ^ cd := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← pow_add]
    exact hq
  have htop := ownAt_toOpening_cap hcd hcap hl hq hc (j := cd) le_rfl
  rw [capAnc_last hp] at htop
  obtain ⟨cell, -, hcell, -, -, -, hret⟩ := hcap
  simp only [List.cons.injEq, and_true] at hret
  rw [memRead_of_load (hcell 2 (by omega) (by
      have := Nat.one_le_two_pow (n := cd + 2); have := Nat.pow_le_pow_right (show 0 < 2 by
        norm_num) (show 2 ≤ cd + 2 by omega); omega)),
    memRead_of_load (hcell 3 (by omega) (by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 ≤ cd + 2 by omega); omega)),
    ← hret.1, ← hret.2] at htop
  have hr : digestOfCells r0 r1 = root := by
    simp only [Prod.ext_iff] at hroot
    rw [hroot.1, hroot.2, digestOfCells_halves]
  rw [hr] at htop
  refine (openOneWithHash_id_iff keccak256).mpr ⟨hw, toOpening_path_length hl, ?_⟩
  have hlen := toOpening_path_length (rd := rd) (cap := cap) (cd := cd) hl
  have hown := ownAt_eq_climbNode (toOpening rd cap cd (pd + cd) w) (pd + cd) (by rw [hlen])
  unfold climbNode at hown
  rw [List.take_of_length_le (by rw [hlen])] at hown
  rw [← htop, hown]
  rfl

/-- **Two neighbours agree**: a path tied to the one before it, both on their cap leaves, gives
its opening and that one's the same nodes where their paths meet. -/
theorem pairAgrees_tied (hcd : 2 ≤ cd)
    (hcap : MeaningVerifyMerkleCap cd rd [cap, flags] [r0, r1]) {w w' : QW}
    (hl : w.2.2.length = pd) (hl' : w'.2.2.length = pd) (hq : w.1 < 2 ^ (pd + cd))
    (hq' : w'.1 < 2 ^ (pd + cd))
    (hc : CapPinned rd pd (cap * gen ^ 2 ^ (cd + 1)) (flags * gen ^ 2 ^ cd) w)
    (hc' : CapPinned rd pd (cap * gen ^ 2 ^ (cd + 1)) (flags * gen ^ 2 ^ cd) w')
    (h : PathTied rd pd (cap * gen ^ 2 ^ (cd + 1)) (flags * gen ^ 2 ^ cd) w w') :
    PairAgrees keccak256 (pd + cd) (toOpening rd cap cd (pd + cd) w)
      (toOpening rd cap cd (pd + cd) w') := by
  have hp : w.1 / 2 ^ pd < 2 ^ cd := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← pow_add]
    exact hq
  have hp' : w'.1 / 2 ^ pd < 2 ^ cd := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← pow_add]
    exact hq'
  rcases h with ⟨hlt, -⟩ | ⟨t, ht, h1, ha, hb, hs', hs, hab⟩
  · -- two cap leaves: the paths part in the cap
    obtain ⟨j, hj, hj1, hjne⟩ := exists_parting hp hp' (Nat.ne_of_lt hlt)
    refine pairAgrees_of_tie (t := pd + j) ?_ ?_ ?_ ?_ ?_
    · show w.1 / 2 ^ (pd + j + 1) = w'.1 / 2 ^ (pd + j + 1)
      rw [Nat.add_assoc, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hj1]
    · show w.1 / 2 ^ (pd + j) ≠ w'.1 / 2 ^ (pd + j)
      rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      exact hjne
    · rw [toOpening_getD_ge hl, capSibsOf_getD hj, capSib_eq_capAnc hj1 hjne,
        ownAt_toOpening_cap hcd hcap hl' hq' hc' hj.le]
    · rw [toOpening_getD_ge hl', capSibsOf_getD hj, capSib_eq_capAnc hj1.symm hjne.symm,
        ownAt_toOpening_cap hcd hcap hl hq hc hj.le]
    · intro k hk hkd
      obtain ⟨i, rfl⟩ : ∃ i, k = pd + i := ⟨k - pd, by omega⟩
      have e : w.1 / 2 ^ pd / 2 ^ i = w'.1 / 2 ^ pd / 2 ^ i :=
        div_pow_of_le (show j + 1 ≤ i by omega) hj1
      rw [toOpening_getD_ge hl, toOpening_getD_ge hl', capSibsOf_getD (by omega),
        capSibsOf_getD (by omega)]
      unfold capSib
      rw [e]
  · -- the paths part below the cap, where the tie pins each one's sibling to the other's node
    have hcapEq : w.1 / 2 ^ pd = w'.1 / 2 ^ pd := div_pow_of_le (show t + 1 ≤ pd from ht) h1
    refine pairAgrees_of_tie (t := t) h1 (by show w.1 / 2 ^ t ≠ w'.1 / 2 ^ t; omega) ?_ ?_ ?_
    · rw [toOpening_getD_lt hl ht, ownAt_toOpening_lt hl' ht.le]
      exact hs
    · rw [toOpening_getD_lt hl' ht, ownAt_toOpening_lt hl ht.le]
      exact hs'
    · intro k hk hkd
      rcases Nat.lt_or_ge k pd with hkp | hkp
      · rw [toOpening_getD_lt hl hkp, toOpening_getD_lt hl' hkp]
        exact (hab k hk hkp).symm
      · obtain ⟨i, rfl⟩ : ∃ i, k = pd + i := ⟨k - pd, by omega⟩
        rw [toOpening_getD_ge hl, toOpening_getD_ge hl', hcapEq]

end Opening

/-! ## The level -/

/-- A list whose neighbours are related is a chain. -/
theorem isChain_of_getElem {α : Type} {R : α → α → Prop} : ∀ l : List α,
    (∀ k (h : k + 1 < l.length), R l[k] l[k + 1]) → l.IsChain R
  | [], _ => .nil
  | [a], _ => .singleton a
  | a :: b :: l, h => .cons_cons (h 0 (by simp))
      (isChain_of_getElem (b :: l) fun k hk ↦ h (k + 1) (by simpa using hk))

/-- **A level's paths**: under `opening_queries`' meaning with the paths `ws` and the cap's check to
the root, at a cap depth `2 ≤ cd`, for some slots: each path's opening
`toOpening rd cap cd (pd + cd)` has path length `pd + cd`, a position below `2^(pd + cd)` and passes
`openOneWithHash` against the root; two neighbours are at increasing positions, where their
openings agree, or at one position with one leaf digest, one fold and one path; path `k`'s slot is
a query's, whose record holds its position, the mark `oqMark odd k` and the fold of its row at any
challenges whose weights `eqw` holds; a deeper row is `rowLen` words, and at level 0 a row is
`2^folds - z` words, `zeros = g^z`. -/
theorem level_opened {sh : OqShape} {cd n N odd : ℕ} {ws : List QW}
    {cap flags capL flagsL eqw queries tabs nG oddG nLast zeros r0 r1 : E} {rets : List E}
    {root : Digest256}
    (hm : MeaningOpeningQueries sh cd n N odd rd ws
      [capL, flagsL, eqw, queries, tabs, nG, oddG, nLast, zeros] rets)
    (hcapL : capL = cap * gen ^ 2 ^ (cd + 1)) (hflagsL : flagsL = flags * gen ^ 2 ^ cd)
    (hcap : MeaningVerifyMerkleCap cd rd [cap, flags] [r0, r1])
    (hroot : (r0, r1) = digestHalves root) (hcd : 2 ≤ cd) :
    ∃ slots : List ℕ, slots.length = ws.length ∧
      (∀ w ∈ ws, (toOpening rd cap cd (sh.pd + cd) w).path.length = sh.pd + cd ∧
        w.1 < 2 ^ (sh.pd + cd) ∧
        Id.run (Compile.openOneWithHash (m := Id) keccak256 root (sh.pd + cd)
          w.2.1.length w.1 (toOpening rd cap cd (sh.pd + cd) w)) = true) ∧
      (∀ k, k + 1 < ws.length →
        (ws.getD k default).1 < (ws.getD (k + 1) default).1 ∧
          PairAgrees keccak256 (sh.pd + cd) (toOpening rd cap cd (sh.pd + cd) (ws.getD k default))
            (toOpening rd cap cd (sh.pd + cd) (ws.getD (k + 1) default)) ∨
        SameAt (ws.getD k default) (ws.getD (k + 1) default) ∧
          ∀ alphas : List E, alphas.length = sh.folds → FoldTabAt rd sh.base eqw alphas →
            qwFold sh.base alphas (ws.getD (k + 1) default) =
              qwFold sh.base alphas (ws.getD k default)) ∧
      (∀ k < ws.length, slots.getD k 0 < n ∧
        LoadHolds rd queries (slots.getD k 0) (eOfNat (ws.getD k default).1) ∧
        LoadHolds rd queries (qMark + slots.getD k 0) (oqMark odd k) ∧
        ∀ alphas : List E, alphas.length = sh.folds → FoldTabAt rd sh.base eqw alphas →
          LoadHolds rd queries (qFold + slots.getD k 0) (qwFold sh.base alphas (ws.getD k default))) ∧
      (sh.base ≠ 1 → ∀ w ∈ ws, w.2.1.length = rowLen sh.base sh.folds) ∧
      (sh.base = 1 → ∀ w ∈ ws, ∃ z < l0Zeros, zeros = gen ^ z ∧ w.2.1.length = 2 ^ sh.folds - z) := by
  obtain ⟨-, -, -, -, -, -, slots, hsl, h0, hopen, htie⟩ := hm
  subst hcapL hflagsL
  have hlen : ∀ k < ws.length, (ws.getD k default).2.2.length = sh.pd := fun k hk ↦
    (hopen k hk).2.2.2.2.2.2.1
  have hpin := capPinned_all (P := fun a b ↦ ∀ alphas : List E, alphas.length = sh.folds →
      FoldTabAt rd sh.base eqw alphas → qwFold sh.base alphas b = qwFold sh.base alphas a) h0 hlen htie
  refine ⟨slots, hsl, fun w hw ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun hb w hw ↦ ?_, fun hb w hw ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    have hk' := hopen k hk
    have hp := hpin k hk
    rw [List.getD_eq_getElem _ _ hk] at hk' hp
    exact ⟨toOpening_path_length hk'.2.2.2.2.2.2.1, hk'.2.1,
      openOne_toOpening hcd hcap hroot rfl hk'.2.2.2.2.2.2.1 hk'.2.1 hp⟩
  · rcases htie k hk with ht | hs
    · exact Or.inl ⟨lt_of_tied ht, pairAgrees_tied hcd hcap (hlen k (by omega)) (hlen (k + 1) hk)
        (hopen k (by omega)).2.1 (hopen (k + 1) hk).2.1 (hpin k (by omega)) (hpin (k + 1) hk) ht⟩
    · exact Or.inr hs
  · obtain ⟨a, -, b, c, d, -⟩ := hopen k hk
    exact ⟨a, b, c, d⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    have ht := (hopen k hk).2.2.2.2.2.1 hb
    rwa [List.getD_eq_getElem _ _ hk] at ht
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    have ht := (hopen k hk).2.2.2.2.2.2.2 hb
    rwa [List.getD_eq_getElem _ _ hk] at ht

end
end LeanVM.Guest.B1
