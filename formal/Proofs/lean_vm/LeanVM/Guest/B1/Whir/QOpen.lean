/-
  LeanVM.Guest.B1.Whir.QOpen

  A level's queries: the openings the witness names, one a sampled query, pass `openOneWithHash`
  against the level's root, agree where they meet, and leave each query's fold in its cell.
-/

module

public import LeanVM.Guest.B1.Whir.Witness
import LeanVM.Guest.B1.Opening.Level
import LeanVM.Guest.B1.Opening.Marks
public import LeanVM.Guest.B1.Merkle.Meaning
public import LeanVM.Protocol.OpenDecode
import LeanVM.Core.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum

/-!
# The queries' openings

A level opens every sampled query, in the order of their positions (`opening_queries`,
`MeaningOpeningQueries` at the paths `ws`): a query at the position of the one before it has its
leaf digest, its siblings and its fold. The witness gives every sampled query the first path at
its position (`osOpenedAt`).

* `QwSame`: two paths at one position with one leaf digest, one fold and one path;
  `qwSame_of_pos`: along paths at positions that do not decrease, each tied to the one before it
  at its position by `QwSame`, any two at one position are;
* `pairAgrees_sameAt`: openings agreeing where they meet still do with their paths' leaves
  replaced by others of the same digest;
* **`queries_open`**: over a checked cap and the positions `qs` the decodes wrote, the openings
  `toOpening … (osOpenedAt ws (osQPos rd queries s))`, `s < n`, are at the positions `qs`, each
  passes `openOneWithHash` against the root at its leaf's length, they agree where they meet
  (`PhaseAgrees`), query `s`'s fold cell holds its row's fold, a deeper leaf is `rowLen` words and
  a level-0 leaf `2^folds - z`, `zeros = g^z`: every query is one path's (`marks_cover`), whose
  fold is that of the first path at its position.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader}

/-- The first path at a path's position is one of the paths, at that position. -/
theorem osOpenedAt_mem {ws : List QW} {w : QW} (hw : w ∈ ws) :
    osOpenedAt ws w.1 ∈ ws ∧ (osOpenedAt ws w.1).1 = w.1 := by
  obtain ⟨x, hx⟩ : ∃ x, ws.find? (fun x ↦ decide (x.1 = w.1)) = some x := by
    rcases h : ws.find? (fun x ↦ decide (x.1 = w.1)) with _ | x
    · exact absurd (List.find?_eq_none.mp h w hw) (by simp)
    · exact ⟨x, h⟩
  unfold osOpenedAt
  rw [hx]
  exact ⟨List.mem_of_find?_eq_some hx, by simpa using List.find?_some hx⟩

/-- A sampled query's position, read back from its cell. -/
theorem osQPos_of_load {queries : E} {s q : ℕ} (hq : q < 2 ^ 64)
    (h : LoadHolds rd queries s (eOfNat q)) : osQPos rd queries s = q := by
  have e : (eOfNat q).limb 0 = K.ofBits q := by simp [eOfNat, limb_ofK]
  unfold osQPos
  rw [memRead_of_load h, e, kToNat_ofBits, Nat.mod_eq_of_lt hq]

/-! ## Paths at one position -/

/-- **Two paths at one position** with one leaf digest, one path and one fold. -/
def QwSame (base : ℕ) (alphas : List E) (w w' : QW) : Prop :=
  SameAt w w' ∧ qwFold base alphas w' = qwFold base alphas w

theorem QwSame.refl {base : ℕ} {alphas : List E} (w : QW) : QwSame base alphas w w :=
  ⟨⟨rfl, rfl, rfl⟩, rfl⟩

theorem QwSame.symm {base : ℕ} {alphas : List E} {w w' : QW}
    (h : QwSame base alphas w w') : QwSame base alphas w' w :=
  ⟨⟨h.1.1.symm, h.1.2.1.symm, h.1.2.2.symm⟩, h.2.symm⟩

theorem QwSame.trans {base : ℕ} {alphas : List E} {a b c : QW}
    (h : QwSame base alphas a b) (h' : QwSame base alphas b c) : QwSame base alphas a c :=
  ⟨⟨h'.1.1.trans h.1.1, h'.1.2.1.trans h.1.2.1, h'.1.2.2.trans h.1.2.2⟩, h'.2.trans h.2⟩

/-- **Paths at one position are one**: along paths at positions that do not decrease, each at the
position of the one before it `QwSame` to it, any two at one position are. -/
theorem qwSame_of_pos {base : ℕ} {alphas : List E} {ws : List QW}
    (hle : ∀ k, k + 1 < ws.length → (ws.getD k default).1 ≤ (ws.getD (k + 1) default).1)
    (hst : ∀ k, k + 1 < ws.length → (ws.getD k default).1 = (ws.getD (k + 1) default).1 →
      QwSame base alphas (ws.getD k default) (ws.getD (k + 1) default)) :
    ∀ a ∈ ws, ∀ b ∈ ws, a.1 = b.1 → QwSame base alphas a b := by
  have hmono : ∀ i j, i ≤ j → j < ws.length → (ws.getD i default).1 ≤ (ws.getD j default).1 := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ ↦ le_rfl
    | succ m _ ih => exact fun h ↦ le_trans (ih (by omega)) (hle m h)
  -- from `i` up to `i + d`
  have key : ∀ i d, i + d < ws.length → (ws.getD i default).1 = (ws.getD (i + d) default).1 →
      QwSame base alphas (ws.getD i default) (ws.getD (i + d) default) := by
    intro i d
    induction d with
    | zero => exact fun _ _ ↦ QwSame.refl _
    | succ d ih =>
      intro hd he
      have h1 := hmono i (i + d) (by omega) (by omega)
      have h2 := hle (i + d) (by omega)
      rw [← Nat.add_assoc] at he ⊢
      have e : (ws.getD i default).1 = (ws.getD (i + d) default).1 := by omega
      exact (ih (by omega) e).trans (hst (i + d) (by omega) (by omega))
  intro a ha b hb hab
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  rw [← List.getD_eq_getElem _ default hi, ← List.getD_eq_getElem _ default hj] at hab ⊢
  rcases Nat.le_total i j with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact key i d hj hab
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (key j d hi hab.symm).symm

/-- An opening's nodes depend on its leaf through its digest. -/
theorem ownAt_sameAt {rd : Reader} {cap : E} {cd D : ℕ} {w w' : QW} (h : SameAt w w') :
    ∀ k, ownAt keccak256 (toOpening rd cap cd D w') k = ownAt keccak256 (toOpening rd cap cd D w) k
  | 0 => h.2.1
  | k + 1 => by
    have hi : (toOpening rd cap cd D w').leafIndex = (toOpening rd cap cd D w).leafIndex := h.1
    have hp : (toOpening rd cap cd D w').path = (toOpening rd cap cd D w).path := by
      simp only [toOpening, h.1, h.2.2]
    rw [ownAt, ownAt, ownAt_sameAt h k, hi, hp]

/-- **Agreement with leaves of the same digest**: two openings at two positions agreeing where
they meet still do with each path replaced by one at its position with its leaf digest and its
siblings. -/
theorem pairAgrees_sameAt {rd : Reader} {cap : E} {cd D height : ℕ} {a a' b b' : QW}
    (ha : SameAt a a') (hb : SameAt b b') (hne : a.1 ≠ b.1)
    (h : PairAgrees keccak256 height (toOpening rd cap cd D a) (toOpening rd cap cd D b)) :
    PairAgrees keccak256 height (toOpening rd cap cd D a') (toOpening rd cap cd D b') := by
  have hia : (toOpening rd cap cd D a').leafIndex = (toOpening rd cap cd D a).leafIndex := ha.1
  have hib : (toOpening rd cap cd D b').leafIndex = (toOpening rd cap cd D b).leafIndex := hb.1
  have hpa : (toOpening rd cap cd D a').path = (toOpening rd cap cd D a).path := by
    simp only [toOpening, ha.1, ha.2.2]
  have hpb : (toOpening rd cap cd D b').path = (toOpening rd cap cd D b).path := by
    simp only [toOpening, hb.1, hb.2.2]
  refine ⟨fun e ↦ absurd (by rw [hia, hib] at e; exact e) hne, fun k hk e ↦ ?_⟩
  rw [hia, hib] at e
  obtain ⟨hl, hr⟩ := h.2 k hk e
  refine ⟨?_, ?_⟩
  · unfold leftAt at hl ⊢
    rw [ownAt_sameAt ha, ownAt_sameAt hb, hia, hib, hpa, hpb]
    exact hl
  · unfold rightAt at hr ⊢
    rw [ownAt_sameAt ha, ownAt_sameAt hb, hia, hib, hpa, hpb]
    exact hr

/-! ## The level -/

/-- **A level's queries open**: under `opening_queries`' meaning at the `n` paths `ws` and the
cap's check to the root, at the positions `qs` the queries' cells hold, the openings of the
sampled queries (each the first path at its position, with the cap's siblings) are at `qs`, of
path length `pd + cd`, pass `openOneWithHash` against the root at their leaves' lengths and agree
where they meet; at challenges `alphas` whose weights `eqw` holds, query `s`'s fold cell holds its
row's fold; a deeper leaf is `rowLen` words, a level-0 leaf `2^folds - z` words, `zeros = g^z`. -/
theorem queries_open {sh : OqShape} {cd n N odd : ℕ} {ws : List QW}
    {cap flags capL flagsL eqw queries tabs nG oddG nLast zeros r0 r1 : E}
    {rets : List E} {root : Digest256}
    (hm : MeaningOpeningQueries sh cd n N odd rd ws
      [capL, flagsL, eqw, queries, tabs, nG, oddG, nLast, zeros] rets)
    (hcapL : capL = cap * gen ^ 2 ^ (cd + 1)) (hflagsL : flagsL = flags * gen ^ 2 ^ cd)
    (hcap : MeaningVerifyMerkleCap cd rd [cap, flags] [r0, r1])
    (hroot : (r0, r1) = digestHalves root) (hcd : 2 ≤ cd) (hd : sh.pd + cd ≤ 64) (hb : sh.base ≤ 1)
    (hno : n < ordG) (hwl : ws.length = n)
    (qs : List ℕ) (hqs : qs.length = n) (hq64 : ∀ q ∈ qs, q < 2 ^ 64)
    (hq : ∀ s < n, LoadHolds rd queries s (eOfNat (qs.getD s 0))) {alphas : List E}
    (hal : alphas.length = sh.folds) (hE : FoldTabAt rd sh.base eqw alphas) :
    let os := (List.range n).map fun s ↦
      toOpening rd cap cd (sh.pd + cd) (osOpenedAt ws (osQPos rd queries s))
    os.map (·.leafIndex) = qs ∧
      (∀ o ∈ os, o.path.length = sh.pd + cd ∧
        Id.run (Compile.openOneWithHash (m := Id) keccak256 root (sh.pd + cd)
          o.leaf.length o.leafIndex o) = true) ∧
      PhaseAgrees keccak256 os ∧
      (∀ s < n, LoadHolds rd queries (qFold + s)
        (foldRow (lanesOf (baseIndex sh.base) sh.folds ((os.map (·.leaf)).getD s [])) alphas)) ∧
      (sh.base ≠ 1 → ∀ o ∈ os, o.leaf.length = rowLen sh.base sh.folds) ∧
      (sh.base = 1 → ∀ o ∈ os, ∃ z < l0Zeros, zeros = gen ^ z ∧ o.leaf.length = 2 ^ sh.folds - z) := by
  intro os
  have hodd : odd ≤ 1 := by obtain ⟨-, -, -, -, h, -⟩ := hm; exact le_trans h hb
  obtain ⟨slots, -, hop, hnb, hsl, hw, hz⟩ := level_opened hm hcapL hflagsL hcap hroot hcd
  set opn := toOpening rd cap cd (sh.pd + cd) with hopn
  have hmem : ∀ k < n, ws.getD k default ∈ ws := fun k hk ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have h64 : ∀ w ∈ ws, w.1 < 2 ^ 64 := fun w hw ↦
    lt_of_lt_of_le (hop w hw).2.1 (Nat.pow_le_pow_right (by norm_num) hd)
  have hqmem : ∀ s < n, qs.getD s 0 ∈ qs := fun s hs ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  -- every query is one path's, at its position
  obtain ⟨-, hcov⟩ := marks_cover (slot := fun j ↦ slots.getD j 0) (oqMark_inj hodd hno)
    (fun j hj ↦ ⟨(hsl j (by omega)).1, (hsl j (by omega)).2.2.1⟩)
  have hpos : ∀ j < n, (ws.getD j default).1 = qs.getD (slots.getD j 0) 0 := fun j hj ↦
    eOfNat_inj (h64 _ (hmem j hj)) (hq64 _ (hqmem _ (hsl j (by omega)).1))
      (loadHolds_unique (hsl j (by omega)).2.1 (hq _ (hsl j (by omega)).1))
  -- paths at one position are one, and the first at a path's position is one of them
  have hsame : ∀ a ∈ ws, ∀ b ∈ ws, a.1 = b.1 → QwSame sh.base alphas a b :=
    qwSame_of_pos (fun k hk ↦ by
        rcases hnb k hk with ⟨h, -⟩ | ⟨h, -⟩
        · exact h.le
        · exact h.1.symm.le)
      fun k hk he ↦ by
        rcases hnb k hk with ⟨h, -⟩ | ⟨h, hf⟩
        · omega
        · exact ⟨h, hf alphas hal hE⟩
  have hcan : ∀ w ∈ ws, osOpenedAt ws w.1 ∈ ws ∧ (osOpenedAt ws w.1).1 = w.1 ∧
      QwSame sh.base alphas w (osOpenedAt ws w.1) := fun w hw ↦
    ⟨(osOpenedAt_mem hw).1, (osOpenedAt_mem hw).2,
      hsame w hw _ (osOpenedAt_mem hw).1 (osOpenedAt_mem hw).2.symm⟩
  -- query `s`'s opening: the first path at the position of the path that opened it
  have hat : ∀ s < n, ∃ j < n, osOpenedAt ws (osQPos rd queries s) = osOpenedAt ws (ws.getD j default).1 ∧
      (ws.getD j default).1 = qs.getD s 0 ∧
      LoadHolds rd queries (qFold + s) (qwFold sh.base alphas (ws.getD j default)) := fun s hs ↦ by
    obtain ⟨j, hj, hjs⟩ := hcov s hs
    have hp := hpos j hj
    rw [hjs] at hp
    have hf := (hsl j (by omega)).2.2.2 alphas hal hE
    rw [hjs] at hf
    exact ⟨j, hj, by rw [osQPos_of_load (hq64 _ (hqmem s hs)) (hq s hs), hp], hp, hf⟩
  have hos : ∀ o ∈ os, ∃ w ∈ ws, o = opn (osOpenedAt ws w.1) := fun o ho ↦ by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ho
    obtain ⟨j, hj, e, -, -⟩ := hat s (List.mem_range.mp hs)
    exact ⟨_, hmem j hj, by rw [e]⟩
  have hopen : ∀ o ∈ os, o.path.length = sh.pd + cd ∧
      Id.run (Compile.openOneWithHash (m := Id) keccak256 root (sh.pd + cd)
        o.leaf.length o.leafIndex o) = true := fun o ho ↦ by
    obtain ⟨w, hw, rfl⟩ := hos o ho
    exact ⟨(hop _ (hcan w hw).1).1, (hop _ (hcan w hw).1).2.2⟩
  refine ⟨?_, hopen, ?_, fun s hs ↦ ?_, fun hb o ho ↦ ?_, fun hb o ho ↦ ?_⟩
  · refine List.ext_getElem (by simp [os, hqs]) fun s h1 h2 ↦ ?_
    obtain ⟨j, hj, e, hp, -⟩ := hat s (by simpa [os] using h1)
    simp only [os, List.getElem_map, List.getElem_range, e]
    rw [← List.getD_eq_getElem _ 0 h2, ← hp]
    exact (hcan _ (hmem j hj)).2.1
  · -- the first paths at the paths' positions, in the paths' order, are a chain of agreeing
    -- neighbours: at one position one path, at two the tie's agreement
    let l := ws.map fun w ↦ opn (osOpenedAt ws w.1)
    have hidx : l.map (·.leafIndex) = ws.map (·.1) := by
      simp only [l, List.map_map]
      refine List.map_congr_left fun w hw ↦ (hcan w hw).2.1
    have hle : (ws.map (·.1)).Pairwise (· ≤ ·) := by
      refine List.isChain_iff_pairwise.mp (isChain_of_getElem _ fun k hk ↦ ?_)
      simp only [List.length_map] at hk
      simp only [List.getElem_map]
      rw [← List.getD_eq_getElem _ default (by omega), ← List.getD_eq_getElem _ default hk]
      rcases hnb k hk with ⟨h, -⟩ | ⟨h, -⟩
      · exact h.le
      · exact h.1.symm.le
    refine phaseAgrees_of_chain (l := l) ?_ (isChain_of_getElem _ fun k hk ↦ ?_) (fun o ho ↦ ?_)
      fun o ho ↦ (hopen o ho).1
    · rw [← hidx] at hle
      exact List.pairwise_map.mp hle
    · simp only [l, List.length_map] at hk
      simp only [l, List.getElem_map]
      rw [← List.getD_eq_getElem _ default (by omega), ← List.getD_eq_getElem _ default hk]
      have hk0 := hmem k (by omega)
      have hk1 := hmem (k + 1) (by omega)
      by_cases he : (ws.getD k default).1 = (ws.getD (k + 1) default).1
      · rw [he]
        exact PairAgrees.refl _
      · rcases hnb k hk with ⟨-, h⟩ | ⟨h, -⟩
        · exact pairAgrees_sameAt (hcan _ hk0).2.2.1 (hcan _ hk1).2.2.1 he h
        · exact absurd h.1.symm he
    · obtain ⟨w, hw, rfl⟩ := hos o ho
      exact List.mem_map_of_mem hw
  · obtain ⟨j, hj, e, hp, hf⟩ := hat s hs
    have hleaf : (os.map (·.leaf)).getD s [] = (osOpenedAt ws (ws.getD j default).1).2.1 := by
      rw [List.getD_eq_getElem _ _ (by simp [os]; exact hs)]
      simp only [os, List.getElem_map, List.getElem_range, e]
      rfl
    have hc := hcan _ (hmem j hj)
    rw [hleaf, ← hal]
    rw [← hc.2.2.2] at hf
    exact hf
  · obtain ⟨w', hw', rfl⟩ := hos o ho
    exact hw hb _ (hcan w' hw').1
  · obtain ⟨w, hw', rfl⟩ := hos o ho
    exact hz hb _ (hcan w hw').1

end
end LeanVM.Guest.B1.Whir
