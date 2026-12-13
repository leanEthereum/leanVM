/-
  LeanVM.Guest.B1.Opening.WalkTie

  An opened position's tie to the path before it (`walk_link`).
-/

module

public import LeanVM.Guest.B1.Opening.WalkPath
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.B1.Bits.QueryWindowsHonest
import LeanVM.Guest.B1.Bits.SplitTie
import LeanVM.Guest.Value.Bits
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.NormNum
import Mathlib.Data.List.GetD

/-!
# A walk's tie (`walk_link`)

**`oqTie_sound`**: on a memory image holding the split tables, a walk `oqWalkT` whose cells are
those of the position `q` and the row `row` (`WalkCells`) is tied by its dispatch on the hinted
class:

* with `0` for the previous run (the first path), the class is `0`, since every other arm loads
  through the previous run: the path lands on its cap leaf (`CapPinned`);
* with a previous path's run (`RunHolds`, whose address is not `0`), the class is not `0`: at
  class `1` the previous cap leaf's index is below this one's (the range check against
  `idx·g⁻¹`) and the path lands on its cap leaf; at class `2 + t`, `t < pd`, the windows above
  `t`'s are the previous path's, the split tables put the bit `t` at `0` there and `1` here with
  the same bits above, and the digests read through the previous run are the tie's (`TiedAt`):
  either way the path is tied to the previous one (`PathTied`). At class `pd + 2` its windows, its
  fold, its leaf digest and its siblings are the previous path's (`SameAt`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {κ : ℕ} {L : MemoryImage κ} {rd : Reader} {σ : Val}

theorem oqGInv_mul_gen : oqGInv * gen = 1 := by
  rw [show gen = ofK (K.ofBits 2) from rfl, show oqGInv = ofK (K.ofBits 9223372036854775821) from
    word_eOfNat _, ← ofK_mul, show K.ofBits 9223372036854775821 * K.ofBits 2 = 1 by
      decide +kernel, ofK_one]

/-- A node's cells read through a run are the node. -/
theorem nodeAt_of_halves {c : ℕ} {d : Digest256} (h1 : σ (.n c) = (digestHalves d).1)
    (h2 : σ (.n (c + 1)) = (digestHalves d).2) : NodeAt σ c d := by
  unfold NodeAt; rw [h1, h2]

section Arms

variable {s : Oq} {A At : ℕ} {pad : Bool} {prev tabs cap flags : V} {d0 : ℕ}

theorem oqTieT_zero :
    oqTieT s A At pad prev tabs cap flags d0 0 =
      [.atom (.const (.n (oqTi s At pad + 1)) (word 0 0)),
        .atom (.assertEq prev (.n (oqTi s At pad + 1)))] ⧺
      oqCapT s A cap flags d0 (oqTi s At pad + 2) ⧺
      [.atom (.load (.n (oqTi s At pad + 6)) (.n A) (oqRunWin s (oqNpw s)))] := by
  simp [oqTieT]

theorem oqTieT_one :
    oqTieT s A At pad prev tabs cap flags d0 1 =
      [.atom (.const (.n (oqTi s At pad + 7)) oqGInv),
        .atom (.mul (.n (oqTi s At pad + 8)) (.n (oqIdx s A)) (.n (oqTi s At pad + 7))),
        .atom (.load (.n (oqTi s At pad + 9)) prev (oqRunWin s (oqNpw s))),
        .atom (.rangeCheck (.n (oqTi s At pad + 9)) (.n (oqTi s At pad + 10))
          (.n (oqTi s At pad + 11)) (.n (oqTi s At pad + 12)) (.n (oqTi s At pad + 8)))] ⧺
      oqCapT s A cap flags d0 (oqTi s At pad + 13) ⧺
      [.atom (.load (.n (oqTi s At pad + 6)) (.n A) (oqRunWin s (oqNpw s)))] := by
  simp [oqTieT]

theorem oqTieT_same :
    oqTieT s A At pad prev tabs cap flags d0 (s.pd + 2) =
      ((List.range (oqNpw s + 2)).map fun j ↦
        Stmt.atom (.load (.n (oqW s A + j)) prev (oqRunWin s j))) ⧺
      oqSameHalfT s A prev d0 0 ⧺ oqSameHalfT s A prev d0 1 ⧺
      [.atom (.load (.n (oqTi s At pad + 6)) (.n A) (oqRunWin s (oqNpw s)))] := by
  simp [oqTieT]

theorem oqTieT_succ {t : ℕ} (ht : t ≠ s.pd) :
    oqTieT s A At pad prev tabs cap flags d0 (t + 2) =
      ((List.range (oqNpw s - t / 6)).map fun d ↦
        Stmt.atom (.load (.n (oqW s A + (t / 6 + 1 + d))) prev
          (oqRunWin s (t / 6 + 1 + d)))) ⧺
      [.atom (.load (.n (oqTi s At pad + 17 + 4 * t)) prev (oqRunWin s (t / 6))),
        .atom (.mul (.n (oqTi s At pad + 17 + 4 * t + 1)) tabs (.n (oqTi s At pad + 17 + 4 * t))),
        .atom (.mul (.n (oqTi s At pad + 17 + 4 * t + 2)) tabs (.n (oqW s A + t / 6))),
        .atom (.load (.n (oqTi s At pad + 17 + 4 * t + 3)) (.n (oqTi s At pad + 17 + 4 * t + 1))
          (splitTab + 64 * (t % 6))),
        .atom (.load (.n (oqTi s At pad + 17 + 4 * t + 3)) (.n (oqTi s At pad + 17 + 4 * t + 2))
          (splitTab + splitTabLen + 64 * (t % 6)))] ⧺
      oqTieHalfT s A prev d0 t 0 ⧺ oqTieHalfT s A prev d0 t 1 ⧺
      [.atom (.load (.n (oqTi s At pad + 6)) (.n A) (oqRunWin s (oqNpw s)))] := by
  simp [oqTieT, ht]

/-- A tie's half: the loads of the previous run's node, sibling and siblings above, for one half
of the digests. -/
theorem oqTieHalf_loads {rd : Reader} {t half : ℕ}
    (hA : ∀ a, Stmt.atom a ∈ oqTieHalfT s A prev d0 t half → a.Holds rd σ) :
    LoadHolds rd (σ prev) (4 * t + half) (σ (.n (oqSib A t + half))) ∧
      LoadHolds rd (σ prev) (4 * t + 2 + half) (σ (.n (oqNode A d0 t + half))) ∧
      ∀ l, t < l → l < s.pd →
        LoadHolds rd (σ prev) (4 * l + 2 + half) (σ (.n (oqSib A l + half))) := by
  refine ⟨hA (.load _ _ _) (by simp [oqTieHalfT]), hA (.load _ _ _) (by simp [oqTieHalfT]),
    fun l hl hlp ↦ ?_⟩
  have := hA (.load (.n (oqSib A (t + 1 + (l - (t + 1))) + half)) prev
      (4 * (t + 1 + (l - (t + 1))) + 2 + half)) (by
    unfold oqTieHalfT
    refine List.mem_append_right _ (List.mem_map.mpr ⟨l - (t + 1), List.mem_range.mpr (by omega),
      rfl⟩))
  rwa [show t + 1 + (l - (t + 1)) = l by omega] at this

/-- The same position's half: the loads of the previous run's leaf digest and siblings, for one
half of the digests. -/
theorem oqSameHalf_loads {rd : Reader} {half : ℕ}
    (hA : ∀ a, Stmt.atom a ∈ oqSameHalfT s A prev d0 half → a.Holds rd σ) :
    LoadHolds rd (σ prev) half (σ (.n (oqNode A d0 0 + half))) ∧
      ∀ l < s.pd, LoadHolds rd (σ prev) (4 * l + 2 + half) (σ (.n (oqSib A l + half))) :=
  ⟨hA (.load _ _ _) (by simp [oqSameHalfT]), fun l hl ↦ hA (.load _ _ _) (by
    unfold oqSameHalfT
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩))⟩

end Arms

/-- A window's value is a word below `2^64 - 1`: at a cap depth `cd ≤ 8` a window has at most `8` bits. -/
theorem qwVal_lt_word {d cd : ℕ} (hcd8 : cd ≤ 8) (x j : ℕ) : qwVal d cd x j < 2 ^ 64 - 1 := by
  have h8 : (qwWin d cd j).2 ≤ 8 := by
    unfold qwWin
    split <;> simp
    omega
  exact lt_of_lt_of_le (qwVal_lt d cd x j) (le_trans (Nat.pow_le_pow_right (by norm_num) h8) (by norm_num))

/-- **A walk's tie.** With `0` for the previous run the path lands on its cap leaf; with a
previous path's run it is tied to that path, or at its position with its fold. -/
theorem oqTie_sound (hκ : κ ≤ 32) (hrd : rd = L.read) {s : Oq} (hpd : s.pd = 6 * oqNpw s)
    {cd : ℕ} (hcd8 : cd ≤ 8)
    {query link prev tie tabs cap flags : V} {ld : Bool} {lo d0 pr A : ℕ} {pad : Bool}
    (hW : BlockOk rd σ (oqWalkT s query link prev tie tabs cap flags ld lo d0 pr A pad))
    (hT : SplitTabs rd (σ tabs)) {q : ℕ} (hq : q < 2 ^ (s.pd + cd)) {row : List K} {f : E}
    (hc : WalkCells s cd σ A d0 q (merkleLeafDigest row) f) :
    (σ prev = 0 →
      CapPinned rd s.pd (σ cap) (σ flags) (q, row, oqSibsOf s.pd A σ)) ∧
    ∀ (w0 : QW) (f0 : E), w0.1 < 2 ^ (s.pd + cd) → w0.2.2.length = s.pd →
      RunHolds rd (σ prev) s.pd cd w0 f0 →
      PathTied rd s.pd (σ cap) (σ flags) w0 (q, row, oqSibsOf s.pd A σ) ∨
        SameAt w0 (q, row, oqSibsOf s.pd A σ) ∧ f = f0 := by
  obtain ⟨c, hcl, -, harm⟩ := oqWalk_tie hW
  have hnp : qwNp (s.pd + cd) cd = oqNpw s := qwNp_add _ _
  have hcapv : ∀ x : ℕ, x < 2 ^ (s.pd + cd) →
      qwVal (s.pd + cd) cd x (oqNpw s) = x / 2 ^ s.pd := fun x hx ↦ by
    have := qwVal_cap (d := s.pd + cd) (cd := cd) (by omega) hx
    rwa [hnp, Nat.add_sub_cancel] at this
  have hidx : σ (.n (oqIdx s A)) = gen ^ (q / 2 ^ s.pd) := by
    rw [← hcapv q hq]; exact hc.win (oqNpw s) le_rfl
  have hlt8 : ∀ x : ℕ, x < 2 ^ (s.pd + cd) → x / 2 ^ s.pd < 2 ^ 8 := fun x hx ↦ by
    have : x / 2 ^ s.pd < 2 ^ cd := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← pow_add]; exact hx
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) hcd8)
  rcases c with _ | _ | t
  · -- the first path
    rw [oqTieT_zero] at harm
    have hcap := oqCap_sound (fun a ha ↦ harm a (by
      simp only [List.mem_append]; exact Or.inl (Or.inr ha))) hidx
    refine ⟨fun _ ↦ capPinned_of hc hcap, fun w0 _ _ _ hrun ↦ absurd ?_ hrun.1⟩
    have h0 : σ (.n (oqTi s (oqAt A ld) pad + 1)) = word 0 0 := harm (.const _ _) (by simp)
    have h1 : σ prev + σ (.n (oqTi s (oqAt A ld) pad + 1)) = 0 :=
      harm (.assertEq _ _) (by simp)
    rwa [h0, word_zero, add_zero] at h1
  · -- a larger cap leaf
    rw [oqTieT_one] at harm
    have hcap := oqCap_sound (fun a ha ↦ harm a (by
      simp only [List.mem_append]; exact Or.inl (Or.inr ha))) hidx
    have hld : LoadHolds rd (σ prev) (oqRunWin s (oqNpw s))
        (σ (.n (oqTi s (oqAt A ld) pad + 9))) := harm (.load _ _ _) (by simp)
    refine ⟨fun h0 ↦ absurd h0 (load_ne_zero hrd hld), fun w0 _ hq0 _ hrun ↦
      Or.inl (Or.inl ⟨?_, capPinned_of hc hcap⟩)⟩
    have hv := (hrun.2 _ _ hld).2.2.1 (s.pd / 6) le_rfl (by unfold oqRunWin oqNpw; rfl)
    rw [show s.pd / 6 = oqNpw s from rfl, hcapv w0.1 hq0] at hv
    have h7 : σ (.n (oqTi s (oqAt A ld) pad + 7)) = oqGInv := harm (.const _ _) (by simp)
    have h8 : σ (.n (oqTi s (oqAt A ld) pad + 8)) = σ (.n (oqIdx s A)) * σ (.n (oqTi s (oqAt A ld) pad + 7)) :=
      harm (.mul _ _ _) (by simp)
    have hrc := harm (.rangeCheck (.n (oqTi s (oqAt A ld) pad + 9)) (.n (oqTi s (oqAt A ld) pad + 10))
      (.n (oqTi s (oqAt A ld) pad + 11)) (.n (oqTi s (oqAt A ld) pad + 12)) (.n (oqTi s (oqAt A ld) pad + 8))) (by simp)
    obtain ⟨e, he, hxe⟩ := rangeCheck_lt hκ hrd (c := q / 2 ^ s.pd)
      (lt_trans (hlt8 q hq) (by norm_num)) hrc
      (by rw [h8, h7, hidx, mul_assoc, oqGInv_mul_gen, mul_one])
    rw [hv] at hxe
    have h8' := hlt8 q hq
    have := gen_pow_inj (lt_trans (hlt8 w0.1 hq0) (by norm_num)) (by omega) hxe
    show w0.1 / 2 ^ s.pd < q / 2 ^ s.pd
    omega
  · rcases Nat.lt_or_ge t s.pd with ht | ht
    swap
    · -- the same position
      obtain rfl : t = s.pd := by omega
      rw [oqTieT_same] at harm
      have hw : ∀ j < oqNpw s + 2, LoadHolds rd (σ prev) (oqRunWin s j) (σ (.n (oqW s A + j))) :=
        fun j hj ↦ harm (.load _ _ _) (by
          simp only [List.mem_append, List.mem_map, List.mem_range]
          exact Or.inl (Or.inl (Or.inl ⟨j, hj, rfl⟩)))
      refine ⟨fun h0 ↦ absurd h0 (load_ne_zero hrd (hw 0 (by omega))), fun w0 f0 hq0 hl0 hrun ↦
        Or.inr ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
      · -- the windows: the position
        have hwin : ∀ j ≤ oqNpw s, qwVal (s.pd + cd) cd q j = qwVal (s.pd + cd) cd w0.1 j := by
          intro j hj
          have h1 := (hrun.2 _ _ (hw j (by omega))).2.2.1 j (by unfold oqNpw at hj; exact hj)
            (by unfold oqRunWin; rfl)
          rw [hc.win j hj] at h1
          exact gen_pow_inj (qwVal_lt_word hcd8 _ _) (qwVal_lt_word hcd8 _ _) h1
        have e64 : (64 : ℕ) ^ oqNpw s = 2 ^ s.pd := by
          rw [hpd, pow_mul]; norm_num
        refine eq_of_windows (w := oqNpw s) (fun j hj ↦ ?_) ?_
        · have := hwin j hj.le
          rwa [qwVal_path (by rw [hnp]; exact hj), qwVal_path (by rw [hnp]; exact hj)] at this
        · have := hwin (oqNpw s) le_rfl
          rwa [hcapv q hq, hcapv w0.1 hq0, ← e64] at this
      · -- the leaf digest
        obtain ⟨d0', -⟩ := oqSameHalf_loads (half := 0) (fun a ha ↦ harm a (by
          simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr ha))))
        obtain ⟨d1', -⟩ := oqSameHalf_loads (half := 1) (fun a ha ↦ harm a (by
          simp only [List.mem_append]; exact Or.inl (Or.inr ha)))
        have e := (nodeAt_of_halves (((hrun.2 _ _ d0').1 0 (Nat.zero_le _)).1 rfl)
          (((hrun.2 _ _ d1').1 0 (Nat.zero_le _)).2 rfl)).unique (hc.node 0 (Nat.zero_le _))
        simp only [qwNode, climbNode_zero] at e
        exact e.symm
      · -- the siblings
        obtain ⟨-, s0⟩ := oqSameHalf_loads (half := 0) (fun a ha ↦ harm a (by
          simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr ha))))
        obtain ⟨-, s1⟩ := oqSameHalf_loads (half := 1) (fun a ha ↦ harm a (by
          simp only [List.mem_append]; exact Or.inl (Or.inr ha)))
        show oqSibsOf s.pd A σ = w0.2.2
        refine List.ext_getElem (by rw [oqSibsOf_length, hl0]) fun l h1 h2 ↦ ?_
        have hl : l < s.pd := by rw [oqSibsOf_length] at h1; exact h1
        rw [← List.getD_eq_getElem _ default h1, ← List.getD_eq_getElem _ default h2]
        exact (nodeAt_oqSibsOf hl σ).unique (nodeAt_of_halves
          (((hrun.2 _ _ (s0 l hl)).2.1 l hl).1 rfl) (((hrun.2 _ _ (s1 l hl)).2.1 l hl).2 rfl))
      · -- the fold
        have h1 := (hrun.2 _ _ (hw (oqNpw s + 1) (by omega))).2.2.2
          (by unfold oqRunWin oqNpw; omega)
        rw [show oqW s A + (oqNpw s + 1) = oqFc s A by unfold oqFc oqIdx; omega, hc.fold] at h1
        exact h1
    -- the paths part at level `t`
    rw [oqTieT_succ (by omega)] at harm
    have hmem : ∀ a : Atom, (Stmt.atom a ∈
        [Stmt.atom (.load (.n (oqTi s (oqAt A ld) pad + 17 + 4 * t)) prev
            (oqRunWin s (t / 6))),
          .atom (.mul (.n (oqTi s (oqAt A ld) pad + 17 + 4 * t + 1)) tabs (.n (oqTi s (oqAt A ld) pad + 17 + 4 * t))),
          .atom (.mul (.n (oqTi s (oqAt A ld) pad + 17 + 4 * t + 2)) tabs (.n (oqW s A + t / 6))),
          .atom (.load (.n (oqTi s (oqAt A ld) pad + 17 + 4 * t + 3)) (.n (oqTi s (oqAt A ld) pad + 17 + 4 * t + 1))
            (splitTab + 64 * (t % 6))),
          .atom (.load (.n (oqTi s (oqAt A ld) pad + 17 + 4 * t + 3)) (.n (oqTi s (oqAt A ld) pad + 17 + 4 * t + 2))
            (splitTab + splitTabLen + 64 * (t % 6)))]) → a.Holds rd σ := fun a ha ↦
      harm a (by
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr ha))))
    have hk : LoadHolds rd (σ prev) (oqRunWin s (t / 6))
        (σ (.n (oqTi s (oqAt A ld) pad + 17 + 4 * t))) := hmem (.load _ _ _) (by simp)
    refine ⟨fun h0 ↦ absurd h0 (load_ne_zero hrd hk), fun w0 _ hq0 _ hrun ↦ Or.inl (Or.inr ⟨t, ht, ?_⟩)⟩
    have hi : t / 6 < oqNpw s := by omega
    -- the windows
    have hk1 : σ (.n (oqTi s (oqAt A ld) pad + 17 + 4 * t + 1)) =
        σ tabs * σ (.n (oqTi s (oqAt A ld) pad + 17 + 4 * t)) := hmem (.mul _ _ _) (by simp)
    have hk2 : σ (.n (oqTi s (oqAt A ld) pad + 17 + 4 * t + 2)) = σ tabs * σ (.n (oqW s A + t / 6)) :=
      hmem (.mul _ _ _) (by simp)
    have hl1 : LoadHolds rd (σ (.n (oqTi s (oqAt A ld) pad + 17 + 4 * t + 1)))
        (splitTab + 64 * (t % 6)) (σ (.n (oqTi s (oqAt A ld) pad + 17 + 4 * t + 3))) :=
      hmem (.load _ _ _) (by simp)
    have hl2 : LoadHolds rd (σ (.n (oqTi s (oqAt A ld) pad + 17 + 4 * t + 2)))
        (splitTab + splitTabLen + 64 * (t % 6)) (σ (.n (oqTi s (oqAt A ld) pad + 17 + 4 * t + 3))) :=
      hmem (.load _ _ _) (by simp)
    have hnpv := (hrun.2 _ _ hk).2.2.1 (t / 6) (by unfold oqNpw at hi; omega)
      (by unfold oqRunWin; rfl)
    have hpath : ∀ x j : ℕ, j < oqNpw s → qwVal (s.pd + cd) cd x j = x / 64 ^ j % 64 :=
      fun x j hj ↦ qwVal_path (by rw [hnp]; exact hj) x
    rw [hpath _ _ hi] at hnpv
    have hnhv := hc.win (t / 6) hi.le
    rw [hpath _ _ hi] at hnhv
    rw [hk1, hnpv] at hl1
    rw [hk2, hnhv] at hl2
    obtain ⟨b1, b0, be⟩ := splitTab_tie hT (Nat.mod_lt t (by norm_num))
      (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) hl2 hl1
    have habove : ∀ j, t / 6 < j → j ≤ oqNpw s →
        qwVal (s.pd + cd) cd q j = qwVal (s.pd + cd) cd w0.1 j := by
      intro j hj hjw
      have hld : LoadHolds rd (σ prev) (oqRunWin s (t / 6 + 1 + (j - (t / 6 + 1))))
          (σ (.n (oqW s A + (t / 6 + 1 + (j - (t / 6 + 1)))))) := harm (.load _ _ _) (by
        simp only [List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl (Or.inl (Or.inl (Or.inl ⟨j - (t / 6 + 1), by omega, rfl⟩))))
      rw [show t / 6 + 1 + (j - (t / 6 + 1)) = j by omega] at hld
      have h1 := (hrun.2 _ _ hld).2.2.1 j (by unfold oqNpw at hjw; exact hjw)
        (by unfold oqRunWin; rfl)
      rw [hc.win j hjw] at h1
      exact gen_pow_inj (qwVal_lt_word hcd8 _ _) (qwVal_lt_word hcd8 _ _) h1
    have e64 : (64 : ℕ) ^ oqNpw s = 2 ^ s.pd := by
      rw [hpd, pow_mul]; norm_num
    obtain ⟨p1, p0, pb⟩ := tiedAt_of_windows (q := w0.1) (q' := q) (w := oqNpw s) hi
      (Nat.mod_lt t (by norm_num))
      (fun j hj hjw ↦ by
        have := habove j hj hjw.le
        rwa [hpath _ _ hjw, hpath _ _ hjw] at this)
      (by
        have := habove (oqNpw s) hi le_rfl
        rwa [hcapv q hq, hcapv w0.1 hq0, ← e64] at this)
      b1 b0 be
    rw [Nat.div_add_mod] at p1 p0 pb
    -- the digests
    obtain ⟨s0, n0, a0⟩ := oqTieHalf_loads (half := 0) (fun a ha ↦ harm a (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr ha))))
    obtain ⟨s1, n1, a1⟩ := oqTieHalf_loads (half := 1) (fun a ha ↦ harm a (by
      simp only [List.mem_append]; exact Or.inl (Or.inr ha)))
    have hsl : (oqSibsOf s.pd A σ).length = s.pd := oqSibsOf_length _ _ _
    refine ⟨p1, p0, pb, ?_, ?_, fun l hl hlp ↦ ?_⟩
    · exact (nodeAt_oqSibsOf ht σ).unique (nodeAt_of_halves
        (((hrun.2 _ _ s0).1 t ht.le).1 rfl) (((hrun.2 _ _ s1).1 t ht.le).2 rfl))
    · exact (nodeAt_of_halves (((hrun.2 _ _ n0).2.1 t ht).1 rfl)
        (((hrun.2 _ _ n1).2.1 t ht).2 rfl)).unique (hc.node t ht.le)
    · exact (nodeAt_oqSibsOf hlp σ).unique (nodeAt_of_halves
        (((hrun.2 _ _ (a0 l hl hlp)).2.1 l hlp).1 rfl)
        (((hrun.2 _ _ (a1 l hl hlp)).2.1 l hlp).2 rfl))

end
end LeanVM.Guest.B1
