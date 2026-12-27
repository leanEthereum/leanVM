/-
  LeanVM.Guest.B1.LeanPcs.PathMerge

  `lean_pcs_merge`: a path hashed up to the level where it parts from the path before, its node there an
  earlier path's sibling.
-/

module

public import LeanVM.Guest.B1.LeanPcs.PathCommon
import LeanVM.Guest.B1.Opening.WalkTie
import LeanVM.Guest.B1.Bits.SplitTie
import LeanVM.Core.Value.Bits

/-!
# A path that parts below the cap

A path of tie `3 + d` parts from the path before `d` levels below the cap's leaves, at bit
`b = ppB d` of window `i = ppI w d`, level `qw · w - 1 - d` (`tieLevel`).

* `ppParted_sound`: `lean_pcs_parted`, the positions part at that bit, and the returned word is
  `g^(the window's bits above b)`;
* `range_pows`, `owner_chain`: the hinted owner is an earlier path, its record the one read, whose
  rest is at most `d`;
* `MergeTies`, `ppMerge_ties`: what `lean_pcs_merge` checks before it hashes. The load through the
  windows pointer of the record before gives a path before, from which the position parts. The
  hinted owner is an earlier path, by the range check against `xi · g⁻¹`. Its record is the one at
  `links · (owner · g)^LEAN_PCS_REC`, and by the range check on that record's rest it hashes the parting
  level. The position parts from the owner's at the same bit;
* `ppPart_arm`: the selector of the part's dispatch is `g^a` with `a = 2^b - 2 + (the window's bits
  below b)`, so the arm is `shake_part`'s of `b` levels at those bits;
* **`ppMerge_sound`**: from `PathPre`, the window walk along `s1` and the part's run along `s2`,
  `PathAt` of the walked path of tie `3 + d` with the siblings `s1 ++ s2`. The owner's sibling at
  the parting level is read from the run of window `i` that the owner's record holds, since the
  owner hashes that level, and `lean_pcs_same_digest` equates it with this path's node there.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open _root_.LeanPcs

@[expose] public section

variable {κ : ℕ} {L : MemoryImage κ} {C : CallRel} {rd : Reader} {σ : Val}

/-! ## `lean_pcs_parted` -/

/-- **`lean_pcs_parted`**: the position `q` of the windows at `wins` parts from the position `q'` of
those at `owins` at bit `b` of window `i`, and the returned value is `g^(window i's bits above
b)`. -/
theorem ppParted_sound {owins : V} {i above b n w cd q q' : ℕ} (hia : i + above = w)
    (ha : 1 ≤ above) (hb : b < qw) (hcd8 : cd ≤ 8)
    (hB : BlockOkC C rd σ (ppPartedT owins i above b n)) (hT : SplitTabs rd (σ ppTabs))
    (hq : q < 2 ^ (qw * w + cd)) (hq' : q' < 2 ^ (qw * w + cd))
    (hW : WinsRun rd (σ ppWins) q w cd) (hO : WinsRun rd (σ owins) q' w cd) :
    PartsAt (qw * i + b) q' q ∧
      σ (.n (n + 2 * above + 4)) = gen ^ (pathWindow q i / 2 ^ (b + 1)) ∧
      pathWindow q i / 2 ^ b % 2 = 1 := by
  unfold ppPartedT at hB
  rw [blockOkC_append] at hB
  obtain ⟨hab, htl⟩ := hB
  have hi : i < w := by omega
  -- the windows above, the cap leaf's index the last
  have habove : ∀ t < above, LoadHolds rd (σ ppWins) (i + 1 + t) (σ (.n (n + 2 * t))) ∧
      LoadHolds rd (σ owins) (i + 1 + t) (σ (.n (n + 2 * t + 1))) ∧
      σ (.n (n + 2 * t)) = σ (.n (n + 2 * t + 1)) := fun t ht ↦
    ⟨hab.atom (a := .load (.n (n + 2 * t)) ppWins (i + 1 + t)) (mem_range_blocks ht (by simp)),
      hab.atom (a := .load (.n (n + 2 * t + 1)) owins (i + 1 + t))
        (mem_range_blocks ht (by simp)),
      eq_of_assertEq (hab.atom (a := .assertEq (.n (n + 2 * t)) (.n (n + 2 * t + 1)))
        (mem_range_blocks ht (by simp)))⟩
  have hwin : ∀ j, i < j → j < w → pathWindow q j = pathWindow q' j := fun j hij hjw ↦ by
    obtain ⟨a, b', e⟩ := habove (j - (i + 1)) (by omega)
    rw [show i + 1 + (j - (i + 1)) = j by omega] at a b'
    have h := (hW.window a hjw).symm.trans (e.trans (hO.window b' hjw))
    have h1 := pathWindow_lt q j
    have h2 := pathWindow_lt q' j
    exact gen_pow_inj (by omega) (by omega) h
  have hcap : q / 2 ^ (qw * w) = q' / 2 ^ (qw * w) := by
    obtain ⟨a, b', e⟩ := habove (above - 1) (by omega)
    rw [show i + 1 + (above - 1) = w by omega] at a b'
    have h := (hW.capIndex a hq).symm.trans (e.trans (hO.capIndex b' hq'))
    have h1 := capIndex_lt hq hcd8
    have h2 := capIndex_lt hq' hcd8
    exact gen_pow_inj (by omega) (by omega) h
  -- the split tables at window `i`
  have t0 : LoadHolds rd (σ owins) i (σ (.n (n + 2 * above))) :=
    htl.atom (a := .load (.n (n + 2 * above)) owins i) (by simp)
  have t1 : σ (.n (n + 2 * above + 1)) = σ ppTabs * σ (.n (n + 2 * above)) :=
    htl.atom (a := .mul (.n (n + 2 * above + 1)) ppTabs (.n (n + 2 * above))) (by simp)
  have t2 : LoadHolds rd (σ ppWins) i (σ (.n (n + 2 * above + 2))) :=
    htl.atom (a := .load (.n (n + 2 * above + 2)) ppWins i) (by simp)
  have t3 : σ (.n (n + 2 * above + 3)) = σ ppTabs * σ (.n (n + 2 * above + 2)) :=
    htl.atom (a := .mul (.n (n + 2 * above + 3)) ppTabs (.n (n + 2 * above + 2))) (by simp)
  have t4 : LoadHolds rd (σ (.n (n + 2 * above + 3))) (splitTab + splitTabLen + 64 * b)
      (σ (.n (n + 2 * above + 4))) :=
    htl.atom (a := .load (.n (n + 2 * above + 4)) (.n (n + 2 * above + 3))
      (splitTab + splitTabLen + 64 * b)) (by simp)
  have t5 : LoadHolds rd (σ (.n (n + 2 * above + 1))) (splitTab + 64 * b)
      (σ (.n (n + 2 * above + 5))) :=
    htl.atom (a := .load (.n (n + 2 * above + 5)) (.n (n + 2 * above + 1)) (splitTab + 64 * b))
      (by simp)
  have t6 : σ (.n (n + 2 * above + 4)) = σ (.n (n + 2 * above + 5)) :=
    eq_of_assertEq (htl.atom (a := .assertEq (.n (n + 2 * above + 4)) (.n (n + 2 * above + 5)))
      (by simp))
  rw [t3, hW.window t2 hi] at t4
  rw [t1, hO.window t0 hi, ← t6] at t5
  have hb6 : b < 6 := hb
  have h64 := pathWindow_lt q i
  obtain ⟨b1, b0, be⟩ := splitTab_tie hT hb6 h64 (pathWindow_lt q' i) t4 t5
  refine ⟨partsAt_of_windows hi hb hwin hcap b1 b0 be, ?_, b1⟩
  rw [loadHolds_mul_gen_pow, Nat.add_comm (pathWindow q i)] at t4
  rw [loadHolds_unique t4 (hT b hb6 _ h64).2, splitHi, ite_eq_right (by omega)]

/-! ## The checks before the hashes -/

/-- **What `lean_pcs_merge` checks before it hashes**, at the `j`-th path, of position `q`, the owner
the `o`-th: the position parts at the tie's level from the path before and from the owner, an
earlier path whose record is the one read and which hashes that level. `upper` and `bit` are what
the part's selector is computed from. -/
structure MergeTies (w cd d : ℕ) (rd : Reader) (σ : Val) (j : ℕ) (ws : List Walked)
    (folds : List E) (q o : ℕ) : Prop where
  wins : WinsRun rd (σ ppWins) q w cd
  before : ∃ k p, j = k + 1 ∧ ws[k]? = some p ∧ PartsAt (qw * w - 1 - d) p.leafIndex q
  upper : σ (.n (ppUpper d)) = gen ^ (pathWindow q (ppI w d) / 2 ^ (ppB d + 1))
  bit : pathWindow q (ppI w d) / 2 ^ ppB d % 2 = 1
  lt : o < j
  owner : σ (.n (ppOwner d)) = gen ^ o
  orec : ∃ p, ws[o]? = some p ∧ PathRecOf rd w cd (σ (.n (ppOrec d))) p (folds.getD o 0) ∧
    qw * w - 1 - d < p.tie.hashed (qw * w) ∧ PartsAt (qw * w - 1 - d) p.leafIndex q

theorem tieLevel' {w d : ℕ} (hd : d < qw * w) :
    qw * ppI w d + ppB d = qw * w - 1 - d ∧ ppI w d < w ∧ ppB d < qw ∧
      ppI w d + ppAbove d = w := by
  obtain ⟨h1, h2, h3⟩ := tieLevel hd
  refine ⟨h1, h2, h3, ?_⟩
  unfold ppI ppAbove
  rw [qw_eq] at hd ⊢
  omega

/-- The parts of `lean_pcs_merge`'s statements. -/
theorem ppMerge_parts {d w : ℕ} (hB : BlockOkC C rd σ (ppMergeT d w)) :
    BlockOkC C rd σ [.atom (.load ppWins ppRec recWins), .atom (.load (.n ppF) ppPrev recWins)] ∧
      BlockOkC C rd σ (ppPartedT (.n ppF) (ppI w d) (ppAbove d) (ppB d) (ppF + 1)) ∧
      BlockOkC C rd σ (ppOwnerT d w) ∧
      BlockOkC C rd σ (leanPcsWalkT ppLeaf ppWins ppRec (ppI w d) (ppMergeK d)) ∧
      BlockOkC C rd σ (ppPartT d w) := by
  unfold ppMergeT at hB
  simp only [blockOkC_append] at hB
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, -⟩, -⟩, -⟩ := hB
  exact ⟨h0, h1, h2, h3, h4⟩

/-- **A range check's words**, on a memory of at most `2^32` words: its value is `g^i` and its bound
`g^(i + j)`, `i, j < 2^32`. -/
theorem range_pows (hκ : κ ≤ 32) (hrd : rd = L.read) {x y t1 t2 k : E}
    (h : LoadHolds rd x 0 t1 ∧ k = x * y ∧ LoadHolds rd y 0 t2) :
    ∃ i j, i < 2 ^ 32 ∧ j < 2 ^ 32 ∧ x = gen ^ i ∧ k = gen ^ (i + j) := by
  rw [hrd] at h
  have hκ64 : κ < 64 := by omega
  have h32 : 2 ^ κ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hκ
  obtain ⟨⟨hx, h1⟩, hxy, ⟨hy, h2⟩⟩ := h
  rw [addressOfIndex, pow_zero, mul_one] at h1 h2
  obtain ⟨i, hi, -⟩ := (read_some_iff hκ64 L _ _).mp h1
  obtain ⟨j, hj, -⟩ := (read_some_iff hκ64 L _ _).mp h2
  have ex : x = gen ^ (i : ℕ) := by rw [eq_ofK_limb hx, hi, gen_pow_eq_ofK]
  have ey : y = gen ^ (j : ℕ) := by rw [eq_ofK_limb hy, hj, gen_pow_eq_ofK]
  exact ⟨i, j, lt_of_lt_of_le i.isLt h32, lt_of_lt_of_le j.isLt h32,
      ex, by rw [hxy, ex, ey, pow_add]⟩

/-- **The owner of a merged path**, from its checks: the path's counter is `g^n`, `n < 2^34`, the
hinted owner `g^o` an earlier path, `o < n`, its record the one read, whose rest is at most `d`. -/
theorem owner_chain (hκ : κ ≤ 32) (hrd : rd = L.read) {d w : ℕ} (hw4 : w ≤ 4)
    (hd : d < qw * w) (hO : BlockOkC C rd σ (ppOwnerT d w)) :
    ∃ n o rest, n < 2 ^ 34 ∧ σ ppXi = gen ^ n ∧ o < n ∧ σ (.n (ppOwner d)) = gen ^ o ∧
      σ (.n (ppOrec d)) = pathRecPtr (σ ppLinks) o ∧
      LoadHolds rd (σ (.n (ppOrec d))) recRest (gen ^ rest) ∧ rest ≤ d := by
  have h24 : qw * w ≤ 24 := by rw [qw_eq]; omega
  unfold ppOwnerT ppOwnerHint ppOwnerA at hO
  rw [blockOkC_append] at hO
  obtain ⟨hOa, -⟩ := hO
  -- the owner, an earlier path
  have o1 : σ (.n (ppOwner d + 1)) = oqGInv :=
    hOa.atom (a := .const (.n (ppOwner d + 1)) oqGInv) (by simp)
  have o2 : σ (.n (ppOwner d + 2)) = σ ppXi * σ (.n (ppOwner d + 1)) :=
    hOa.atom (a := .mul (.n (ppOwner d + 2)) ppXi (.n (ppOwner d + 1))) (by simp)
  have orc := hOa.atom (a := .rangeCheck (.n (ppOwner d)) (.n (ppOwner d + 3))
    (.n (ppOwner d + 4)) (.n (ppOwner d + 5)) (.n (ppOwner d + 2))) (by simp)
  obtain ⟨o, j, ho, hj, hown, hk⟩ := range_pows hκ hrd orc
  have hxi : σ ppXi = gen ^ (o + j + 1) := by
    rw [pow_succ, ← hk, o2, o1, mul_oqGInv_mul_gen]
  -- its record
  have o6 : σ (.n (ppOwner d + 6)) = word 2 0 :=
    hOa.atom (a := .const (.n (ppOwner d + 6)) (word 2 0)) (by simp)
  have o7 : σ (.n (ppOwner d + 7)) = σ (.n (ppOwner d)) * σ (.n (ppOwner d + 6)) :=
    hOa.atom (a := .mul (.n (ppOwner d + 7)) (.n (ppOwner d)) (.n (ppOwner d + 6))) (by simp)
  have o8 : σ (.n (ppOwner d + 8)) = σ (.n (ppOwner d + 7)) * σ (.n (ppOwner d + 7)) :=
    hOa.atom (a := .mul (.n (ppOwner d + 8)) (.n (ppOwner d + 7)) (.n (ppOwner d + 7))) (by simp)
  have o9 : σ (.n (ppOwner d + 9)) = σ (.n (ppOwner d + 8)) * σ (.n (ppOwner d + 8)) :=
    hOa.atom (a := .mul (.n (ppOwner d + 9)) (.n (ppOwner d + 8)) (.n (ppOwner d + 8))) (by simp)
  have o10 : σ (.n (ppOwner d + 10)) = σ (.n (ppOwner d + 9)) * σ (.n (ppOwner d + 9)) :=
    hOa.atom (a := .mul (.n (ppOwner d + 10)) (.n (ppOwner d + 9)) (.n (ppOwner d + 9)))
      (by simp)
  have o11 : σ (.n (ppOrec d)) = σ ppLinks * σ (.n (ppOwner d + 10)) :=
    hOa.atom (a := .mul (.n (ppOrec d)) ppLinks (.n (ppOwner d + 10))) (by simp)
  have horec : σ (.n (ppOrec d)) = pathRecPtr (σ ppLinks) o := by
    rw [o11, o10, o9, o8, o7, o6, word_gen, hown, pathRecPtr, show leanPcsRec = 8 from rfl]
    ring
  -- its rest is at most `d`
  have o12 : σ (.n (ppOwner d + 12)) = word (2 ^ d) 0 :=
    hOa.atom (a := .const (.n (ppOwner d + 12)) (word (2 ^ d) 0)) (by simp)
  have orest : LoadHolds rd (σ (.n (ppOrec d))) recRest (σ (.n (ppOwner d + 13))) :=
    hOa.atom (a := .load (.n (ppOwner d + 13)) (.n (ppOrec d)) recRest) (by simp)
  have orc2 := hOa.atom (a := .rangeCheck (.n (ppOwner d + 13)) (.n (ppOwner d + 14))
    (.n (ppOwner d + 15)) (.n (ppOwner d + 16)) (.n (ppOwner d + 12))) (by simp)
  obtain ⟨e, he, hre⟩ := rangeCheck_lt hκ hrd (c := d + 1) (by omega) orc2
    (by rw [o12, word_two_pow (by omega), pow_succ])
  rw [hre] at orest
  exact ⟨o + j + 1, o, e, by omega, hxi, by omega, hown, horec, orest, by omega⟩

/-- **`lean_pcs_merge`'s checks before its hashes.** -/
theorem ppMerge_ties (hκ : κ ≤ 32) (hrd : rd = L.read) {d w cd : ℕ} (hw4 : w ≤ 4)
    (hd : d < qw * w) (hcd8 : cd ≤ 8) (hB : BlockOkC C rd σ (ppMergeT d w)) {j : ℕ}
    {ws : List Walked} {folds : List E} {q : ℕ} {row : List K} {wins fold : E}
    (hpre : PathPre w cd rd (σ ppLeaf) (σ ppRec) (σ ppPrev) (σ ppLinks) (σ ppXi) (σ ppTabs) j ws
      folds q row wins fold) :
    ∃ o, MergeTies w cd d rd σ j ws folds q o := by
  obtain ⟨h0, hP, hO, -, -⟩ := ppMerge_parts hB
  obtain ⟨hlev, hiw, hbq, hia⟩ := tieLevel' hd
  have ha : 1 ≤ ppAbove d := Nat.le_add_left 1 _
  have h24 : qw * w ≤ 24 := by rw [qw_eq]; omega
  -- the windows pointers
  have l0 : LoadHolds rd (σ ppRec) recWins (σ ppWins) :=
    h0.atom (a := .load ppWins ppRec recWins) (by simp)
  have l1 : LoadHolds rd (σ ppPrev) recWins (σ (.n ppF)) :=
    h0.atom (a := .load (.n ppF) ppPrev recWins) (by simp)
  have hW : WinsRun rd (σ ppWins) q w cd := by
    rw [loadHolds_unique l0 hpre.winsAt]
    exact hpre.winsRun
  -- a path before, through the windows pointer of the record before
  have tb : LoadHolds rd (σ (.n ppF)) (ppI w d) (σ (.n (ppF + 1 + 2 * ppAbove d))) :=
    hP.atom (a := .load (.n (ppF + 1 + 2 * ppAbove d)) (.n ppF) (ppI w d)) (by simp [ppPartedT])
  obtain ⟨k, hk, hj, -, hprec⟩ := hpre.before hrd l1 tb default
  obtain ⟨hparts, hup, hbit⟩ := ppParted_sound hia ha hbq hcd8 hP hpre.split hpre.pos
    (hpre.inTree _ (List.getElem_mem hk)) hW (hprec.winsRun l1)
  rw [hlev] at hparts
  -- the owner: an earlier path, its record, which hashes the parting level
  obtain ⟨n, o, e, hn, hxi, hoj, hown, horec, orest, he⟩ := owner_chain hκ hrd hw4 hd hO
  rw [gen_pow_inj (by omega) hpre.lt (hxi.symm.trans hpre.hxi)] at hoj
  have hol : o < ws.length := by rw [hpre.len]; exact hoj
  have hprecO : PathRecOf rd w cd (σ (.n (ppOrec d))) ws[o] (folds.getD o 0) := by
    rw [horec]
    exact hpre.recs o hol
  have hrest := gen_pow_inj (by omega) (by omega) (hprecO.rest_eq orest)
  -- the position parts from its position
  unfold ppOwnerT ppOwnerA at hO
  rw [blockOkC_append] at hO
  obtain ⟨hOa, hOp⟩ := hO
  have owins : LoadHolds rd (σ (.n (ppOrec d))) recWins (σ (.n (ppOwins d))) :=
    hOa.atom (a := .load (.n (ppOwins d)) (.n (ppOrec d)) recWins) (by simp)
  obtain ⟨hpartsO, -, -⟩ := ppParted_sound hia ha hbq hcd8 hOp hpre.split hpre.pos
    (hpre.inTree _ (List.getElem_mem hol)) hW (hprecO.winsRun owins)
  rw [hlev] at hpartsO
  exact ⟨o, hW, ⟨k, ws[k], hj, List.getElem?_eq_getElem hk, hparts⟩, hup, hbit, hoj, hown,
    ⟨ws[o], List.getElem?_eq_getElem hol, hprecO, by omega, hpartsO⟩⟩

/-! ## The part's selector -/

/-- The part of `b` levels at the bits `k` is `shake_part`'s arm `2^b - 2 + k`. -/
theorem partArm_spec : ∀ b < 6, 1 ≤ b → ∀ k < 2 ^ b,
    partLevels (2 ^ b - 2 + k) = b ∧ partBits (2 ^ b - 2 + k) = k := by
  decide

/-- **The part's dispatch**, at a bit `b ≠ 0`: its selector is `g^a` with
`a = 2^b - 2 + (the window's bits below b)`, so its arm is `shake_part`'s of `b` levels at those
bits, called on the pointer to the node above the walked windows. -/
theorem ppPart_arm {d w cd q : ℕ} (hd : d < qw * w) (hb : ppB d ≠ 0)
    (hB : BlockOkC C rd σ (ppPartT d w)) (hW : WinsRun rd (σ ppWins) q w cd)
    (hup : σ (.n (ppUpper d)) = gen ^ (pathWindow q (ppI w d) / 2 ^ (ppB d + 1)))
    (hbit : pathWindow q (ppI w d) / 2 ^ ppB d % 2 = 1) :
    ∃ a < 62, σ (.n (ppPartV (ppB d) (ppMergeX d w))) = gen ^ a ∧ partLevels a = ppB d ∧
      partBits a = pathWindow q (ppI w d) % 2 ^ ppB d ∧
      C (shakePartNames.getD a 0)
        [σ (if ppI w d = 0 then ppLeaf else .n (ppPartV (ppB d) (ppMergeX d w) + 6))]
        [σ (.n (ppRunV (ppI w d) (ppB d) (ppMergeX d w)))] ∧
      σ (if ppI w d = 0 then ppLeaf else .n (ppPartV (ppB d) (ppMergeX d w) + 6)) =
        pwTop σ ppLeaf (ppMergeK d) (ppI w d) := by
  obtain ⟨-, hiw, hbq, -⟩ := tieLevel' hd
  have hbq6 : ppB d < 6 := hbq
  unfold ppPartT ppPartQ ppPartD ppPartArg at hB
  rw [ite_eq_right hb] at hB
  simp only [blockOkC_append] at hB
  obtain ⟨⟨⟨hsel, -⟩, hnode⟩, hdisp⟩ := hB
  have h64 := pathWindow_lt q (ppI w d)
  generalize hnh : pathWindow q (ppI w d) = nh at hup hbit h64 ⊢
  -- the selector times `g^2`
  have hpart : σ (.n (ppPartV (ppB d) (ppMergeX d w))) * gen ^ 2 =
      gen ^ (nh % 2 ^ (ppB d + 1)) := by
    by_cases htop : ppB d + 1 = qw
    · rw [ite_eq_left htop] at hsel
      rw [ppPartV, ite_eq_left htop]
      have s0 : LoadHolds rd (σ ppWins) (ppI w d) (σ (.n (ppMergeX d w))) :=
        hsel.atom (a := .load (.n (ppMergeX d w)) ppWins (ppI w d)) (by simp)
      have s1 : σ (.n (ppMergeX d w + 1)) = oqGInv :=
        hsel.atom (a := .const (.n (ppMergeX d w + 1)) oqGInv) (by simp)
      have s2 : σ (.n (ppMergeX d w + 2)) = σ (.n (ppMergeX d w)) * σ (.n (ppMergeX d w + 1)) :=
        hsel.atom (a := .mul (.n (ppMergeX d w + 2)) (.n (ppMergeX d w))
          (.n (ppMergeX d w + 1))) (by simp)
      have s3 : σ (.n (ppMergeX d w + 3)) = oqGInv :=
        hsel.atom (a := .const (.n (ppMergeX d w + 3)) oqGInv) (by simp)
      have s4 : σ (.n (ppMergeX d w + 4)) =
          σ (.n (ppMergeX d w + 2)) * σ (.n (ppMergeX d w + 3)) :=
        hsel.atom (a := .mul (.n (ppMergeX d w + 4)) (.n (ppMergeX d w + 2))
          (.n (ppMergeX d w + 3))) (by simp)
      rw [s4, s3, s2, s1, hW.window s0 hiw, hnh, pow_two, ← mul_assoc, mul_oqGInv_mul_gen,
        mul_oqGInv_mul_gen, htop, Nat.mod_eq_of_lt (show nh < 2 ^ qw from h64)]
    · rw [ite_eq_right htop] at hsel
      rw [ppPartV, ite_eq_right htop]
      simp only [blockOkC_append] at hsel
      obtain ⟨⟨hsq0, hsq⟩, htl⟩ := hsel
      -- `upper` squared `b + 1` times
      have q0 : σ (.n (ppMergeX d w)) = σ (.n (ppUpper d)) * σ (.n (ppUpper d)) :=
        hsq0.atom (a := .mul (.n (ppMergeX d w)) (.n (ppUpper d)) (.n (ppUpper d))) (by simp)
      have qs : ∀ t < ppB d, σ (.n (ppMergeX d w + 1 + t)) =
          σ (.n (ppMergeX d w + t)) * σ (.n (ppMergeX d w + t)) := fun t ht ↦
        hsq.atom (a := .mul (.n (ppMergeX d w + 1 + t)) (.n (ppMergeX d w + t))
          (.n (ppMergeX d w + t))) (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
      have hpow : ∀ t ≤ ppB d, σ (.n (ppMergeX d w + t)) =
          gen ^ (nh / 2 ^ (ppB d + 1) * 2 ^ (t + 1)) := by
        intro t
        induction t with
        | zero =>
          intro _
          rw [Nat.add_zero, q0, hup]
          ring
        | succ t ih =>
          intro ht
          rw [show ppMergeX d w + (t + 1) = ppMergeX d w + 1 + t by omega, qs t ht,
            ih (Nat.le_of_succ_le ht)]
          ring
      have t0 : LoadHolds rd (σ ppWins) (ppI w d) (σ (.n (ppMergeX d w + ppB d + 1))) :=
        htl.atom (a := .load (.n (ppMergeX d w + ppB d + 1)) ppWins (ppI w d)) (by simp)
      have t1 : σ (.n (ppMergeX d w + ppB d + 1)) =
          σ (.n (ppMergeX d w + ppB d + 2)) * σ (.n (ppMergeX d w + ppB d)) :=
        htl.atom (a := .mul (.n (ppMergeX d w + ppB d + 1)) (.n (ppMergeX d w + ppB d + 2))
          (.n (ppMergeX d w + ppB d))) (by simp)
      have t3 : σ (.n (ppMergeX d w + ppB d + 3)) = oqGInv :=
        htl.atom (a := .const (.n (ppMergeX d w + ppB d + 3)) oqGInv) (by simp)
      have t4 : σ (.n (ppMergeX d w + ppB d + 4)) =
          σ (.n (ppMergeX d w + ppB d + 2)) * σ (.n (ppMergeX d w + ppB d + 3)) :=
        htl.atom (a := .mul (.n (ppMergeX d w + ppB d + 4)) (.n (ppMergeX d w + ppB d + 2))
          (.n (ppMergeX d w + ppB d + 3))) (by simp)
      have t5 : σ (.n (ppMergeX d w + ppB d + 5)) = oqGInv :=
        htl.atom (a := .const (.n (ppMergeX d w + ppB d + 5)) oqGInv) (by simp)
      have t6 : σ (.n (ppMergeX d w + ppB d + 6)) =
          σ (.n (ppMergeX d w + ppB d + 4)) * σ (.n (ppMergeX d w + ppB d + 5)) :=
        htl.atom (a := .mul (.n (ppMergeX d w + ppB d + 6)) (.n (ppMergeX d w + ppB d + 4))
          (.n (ppMergeX d w + ppB d + 5))) (by simp)
      -- the window less its bits above `b`
      have hquot : σ (.n (ppMergeX d w + ppB d + 2)) = gen ^ (nh % 2 ^ (ppB d + 1)) := by
        refine eq_gen_pow_of_mul (a := nh / 2 ^ (ppB d + 1) * 2 ^ (ppB d + 1)) ?_
        rw [← hpow (ppB d) le_rfl, ← t1, hW.window t0 hiw, hnh, Nat.div_add_mod']
      rw [t6, t5, t4, t3, hquot, pow_two, ← mul_assoc, mul_oqGInv_mul_gen, mul_oqGInv_mul_gen]
  -- the arm
  have hmod : nh % 2 ^ (ppB d + 1) = nh % 2 ^ ppB d + 2 ^ ppB d := by
    rw [Nat.mod_pow_succ, hbit, Nat.mul_one]
  have h2le : 2 ^ 1 ≤ 2 ^ ppB d := Nat.pow_le_pow_right (by decide) (Nat.pos_of_ne_zero hb)
  have hklt : nh % 2 ^ ppB d < 2 ^ ppB d := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h32 : 2 ^ ppB d ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨hlv, hbits⟩ := partArm_spec (ppB d) hbq6 (Nat.pos_of_ne_zero hb) _ hklt
  have hsela : σ (.n (ppPartV (ppB d) (ppMergeX d w))) =
      gen ^ (2 ^ ppB d - 2 + nh % 2 ^ ppB d) := by
    refine eq_gen_pow_of_mul (a := 2) ?_
    rw [hpart, hmod]
    congr 1
    omega
  obtain ⟨j, hj, hxj, hcall⟩ := hdisp.dispatch
    (x := .n (ppPartV (ppB d) (ppMergeX d w))) (fs := shakePartNames)
    (args := [if ppI w d = 0 then ppLeaf else .n (ppPartV (ppB d) (ppMergeX d w) + 6)])
    (rets := [.n (ppRunV (ppI w d) (ppB d) (ppMergeX d w))]) (by simp)
  have hj62 : j < 62 := hj
  obtain rfl : j = 2 ^ ppB d - 2 + nh % 2 ^ ppB d :=
    match_arm_of_gen_pow (by omega) (by omega) hxj hsela
  rw [← List.getD_eq_getElem _ 0 hj] at hcall
  refine ⟨_, hj62, hsela, hlv, hbits, hcall, ?_⟩
  -- the node the part starts from
  by_cases hi0 : ppI w d = 0
  · rw [ite_eq_left hi0, pwTop, ite_eq_left hi0]
  · rw [ite_eq_right hi0] at hnode ⊢
    have c5 : σ (.n (ppPartV (ppB d) (ppMergeX d w) + 5)) = leanPcsTopW :=
      hnode.atom (a := .const (.n (ppPartV (ppB d) (ppMergeX d w) + 5)) leanPcsTopW) (by simp)
    have m6 : σ (.n (ppPartV (ppB d) (ppMergeX d w) + 6)) =
        σ (.n (pwRun (ppMergeK d) (ppI w d - 1))) * σ (.n (ppPartV (ppB d) (ppMergeX d w) + 5)) :=
      hnode.atom (a := .mul (.n (ppPartV (ppB d) (ppMergeX d w) + 6))
        (.n (pwRun (ppMergeK d) (ppI w d - 1))) (.n (ppPartV (ppB d) (ppMergeX d w) + 5)))
        (by simp)
    rw [pwTop, ite_eq_right hi0, m6, c5, leanPcsTopW_eq]

/-! ## The path -/

/-- **`lean_pcs_merge`**: the walked path of the guest's cells, hashed along `s1` up its first windows
and along `s2` up the part of the window where it parts from the path before, its node there the
owner's sibling. -/
theorem ppMerge_sound {d w cd : ℕ} (hw4 : w ≤ 4) (hd : d < qw * w)
    (hsame : ∀ args rets, C fn_idx% «lean_pcs_same_digest» args rets → MeaningLeanPcsSameDigest args rets)
    (hB : BlockOkC C rd σ (ppMergeT d w)) {j : ℕ} {ws : List Walked} {folds : List E} {q : ℕ}
    {row : List K} {wins fold : E}
    (hpre : PathPre w cd rd (σ ppLeaf) (σ ppRec) (σ ppPrev) (σ ppLinks) (σ ppXi) (σ ppTabs) j ws
      folds q row wins fold) {o : ℕ} (hT : MergeTies w cd d rd σ j ws folds q o)
    {s1 s2 : List Digest320}
    (hwalk : WalkedIf rd (ppI w d) (leafDigest row) q (σ ppRec)
      (pwTop σ ppLeaf (ppMergeK d) (ppI w d)) s1)
    (hs2 : s2.length = ppB d)
    (hrun : ppB d ≠ 0 → RunIf rd (σ (.n (ppRunV (ppI w d) (ppB d) (ppMergeX d w))))
      (climbNode (leafDigest row) q s1 (qw * ppI w d)) (pathWindow q (ppI w d) % 2 ^ ppB d) s2) :
    PathAt w cd rd (σ ppRec) (σ ppCap) (σ ppFlags) j ws folds fold
      (pathOf w (3 + d) o q row (s1 ++ s2)) := by
  obtain ⟨hlev, hiw, hbq, -⟩ := tieLevel' hd
  have hbq6 : ppB d < 6 := hbq
  have hpartB := (ppMerge_parts hB).2.2.2.2
  unfold ppMergeT at hB
  simp only [blockOkC_append] at hB
  obtain ⟨⟨⟨-, hOrun⟩, hNodes⟩, htl⟩ := hB
  obtain ⟨hlen1, htop, hruns⟩ := hwalk
  obtain ⟨-, ⟨k, pk, hj, hpk, hpartsK⟩, -, -, hoj, -, ⟨po, hpo, hprecO, hhashO, hpartsO⟩⟩ := hT
  have hc : Tie.ofCode (3 + d) = .level d := by rw [Nat.add_comm]; rfl
  have hh : (Tie.ofCode (3 + d)).hashed (qw * w) = qw * w - 1 - d := by rw [hc]; rfl
  have hsl : (s1 ++ s2).length = (Tie.ofCode (3 + d)).hashed (qw * w) := by
    rw [List.length_append, hlen1, hs2, hh, hlev]
  -- this path's node at the parting level, off the cells `lean_pcs_same_digest` takes
  have hNode : climbNode (leafDigest row) q (s1 ++ s2) (qw * w - 1 - d) =
      climbNode (climbNode (leafDigest row) q s1 (qw * ppI w d))
        (pathWindow q (ppI w d) % 2 ^ ppB d) s2 (ppB d) := by
    rw [← hlev, ← hlen1]
    refine climbNode_split _ q s1 s2 le_rfl ?_
    rw [Nat.mod_mod, pathWindow, hlen1, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hbq.le)]
  have hnl : ∀ i < 3, LoadHolds rd (σ (ppNodeV d w)) (ppNodeOff d w + i)
      (σ (.n (ppMergeY d w + 1 + i))) := fun i hi ↦
    hNodes.atom (a := .load (.n (ppMergeY d w + 1 + i)) (ppNodeV d w) (ppNodeOff d w + i))
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  have hncells : [σ (.n (ppMergeY d w + 1)), σ (.n (ppMergeY d w + 2)),
      σ (.n (ppMergeY d w + 3))] =
      digestOdd (climbNode (leafDigest row) q (s1 ++ s2) (qw * w - 1 - d)) := by
    have n0 : LoadHolds rd (σ (ppNodeV d w)) (ppNodeOff d w + 0) (σ (.n (ppMergeY d w + 1))) :=
      hnl 0 (by decide)
    have n1 : LoadHolds rd (σ (ppNodeV d w)) (ppNodeOff d w + 1) (σ (.n (ppMergeY d w + 2))) :=
      hnl 1 (by decide)
    have n2 : LoadHolds rd (σ (ppNodeV d w)) (ppNodeOff d w + 2) (σ (.n (ppMergeY d w + 3))) :=
      hnl 2 (by decide)
    rw [hNode]
    unfold ppNodeV ppNodeOff at n0 n1 n2
    by_cases hb0 : ppB d = 0
    · rw [ite_eq_left hb0, ite_eq_left hb0] at n0 n1 n2
      rw [hb0, climbNode_zero]
      exact htop.cells (pwTop_load n0) (pwTop_load n1) (pwTop_load n2)
    · rw [ite_eq_right hb0, ite_eq_right hb0] at n0 n1 n2
      exact ((hrun hb0).1 (ppB d) (le_of_eq hs2.symm)).cells
        ((loadHolds_mul_gen_pow rd _ _ _ _).mpr n0) ((loadHolds_mul_gen_pow rd _ _ _ _).mpr n1)
        ((loadHolds_mul_gen_pow rd _ _ _ _).mpr n2)
  -- the owner's sibling there, in the run of window `i` its record holds
  have hor : LoadHolds rd (σ (.n (ppOrec d))) (ppI w d) (σ (.n (ppMergeY d w))) :=
    hOrun.atom (a := .load (.n (ppMergeY d w)) (.n (ppOrec d)) (ppI w d)) (by simp)
  have hrunO := hprecO.run hor (by omega)
  have hsO := hprecO.siblings
  have hbl : ppB d < ((po.siblings.drop (qw * ppI w d)).take qw).length := by
    rw [List.length_take, List.length_drop, hsO]
    omega
  have hsibv : ((po.siblings.drop (qw * ppI w d)).take qw)[ppB d] =
      po.siblings.getD (qw * w - 1 - d) default := by
    rw [List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by rw [hsO]; omega)]
    congr 1
  have s0 : LoadHolds rd (σ (.n (ppMergeY d w))) (leanPcsBlk * ppB d + leanPcsSib)
      (σ (.n (ppMergeY d w + 4))) :=
    htl.atom (a := .load (.n (ppMergeY d w + 4)) (.n (ppMergeY d w)) (leanPcsBlk * ppB d + leanPcsSib))
      (by simp)
  have s1' : LoadHolds rd (σ (.n (ppMergeY d w))) (leanPcsBlk * ppB d + leanPcsSib + 2)
      (σ (.n (ppMergeY d w + 5))) :=
    htl.atom (a := .load (.n (ppMergeY d w + 5)) (.n (ppMergeY d w))
      (leanPcsBlk * ppB d + leanPcsSib + 2)) (by simp)
  have s2' : LoadHolds rd (σ (.n (ppMergeY d w))) (leanPcsBlk * ppB d + leanPcsSib + 1)
      (σ (.n (ppMergeY d w + 6))) :=
    htl.atom (a := .load (.n (ppMergeY d w + 6)) (.n (ppMergeY d w))
      (leanPcsBlk * ppB d + leanPcsSib + 1)) (by simp)
  have hscells := sibCells (hrunO.2 (ppB d) hbl) s0 s1' s2'
  have hcall : C fn_idx% «lean_pcs_same_digest»
      [σ (.n (ppMergeY d w + 1)), σ (.n (ppMergeY d w + 2)), σ (.n (ppMergeY d w + 3)),
        σ (.n (ppMergeY d w + 4)), σ (.n (ppMergeY d w + 5)), σ (.n (ppMergeY d w + 6))] [] :=
    htl (.call fn_idx% «lean_pcs_same_digest»
      [.n (ppMergeY d w + 1), .n (ppMergeY d w + 2), .n (ppMergeY d w + 3),
        .n (ppMergeY d w + 4), .n (ppMergeY d w + 5), .n (ppMergeY d w + 6)] []) (by simp)
  have hdig := (hsame _ _ hcall).2 _ _ hncells hscells
  -- the tie
  have hnodeT : (pathOf w (3 + d) o q row (s1 ++ s2)).nodes.getD (qw * w - 1 - d) default =
      climbNode (leafDigest row) q (s1 ++ s2) (qw * w - 1 - d) :=
    pathOf_node (le_of_eq hh.symm) (by rw [hsl, hh])
  have hkl : k < ws.length := (List.getElem?_eq_some_iff.mp hpk).1
  have hol : o < ws.length := (List.getElem?_eq_some_iff.mp hpo).1
  have htieOk : (pathOf w (3 + d) o q row (s1 ++ s2)).TieOk (capLeafAt rd (σ ppCap))
      (capLeafFlag rd (σ ppFlags)) (qw * w) (ws ++ [pathOf w (3 + d) o q row (s1 ++ s2)]) j
      (Tie.ofCode (3 + d)) := by
    rw [hc]
    refine ⟨hd, pk, po, ?_, hpartsK, hoj, ?_, hhashO, hpartsO, ?_⟩
    · rw [hj]
      show (ws ++ [_])[k]? = some pk
      rw [List.getElem?_append_left hkl, hpk]
    · show (ws ++ [_])[o]? = some po
      rw [List.getElem?_append_left hol, hpo]
    · rw [hnodeT, hdig, hsibv]
  -- the record
  have r7 : σ (.n (ppMergeY d w + 7)) = word (2 ^ (d + 1)) 0 :=
    htl.atom (a := .const (.n (ppMergeY d w + 7)) (word (2 ^ (d + 1)) 0)) (by simp)
  have r8 : LoadHolds rd (σ ppRec) recRest (σ (.n (ppMergeY d w + 7))) :=
    htl.atom (a := .load (.n (ppMergeY d w + 7)) ppRec recRest) (by simp)
  have h24 : qw * w ≤ 24 := by rw [qw_eq]; omega
  rw [r7, word_two_pow (by omega)] at r8
  choose run hrunL hrunR using hruns
  have hsibs := pathOf_siblings (o := o) (q := q) (row := row) hsl
  have hnodeW : ∀ l ≤ qw * ppI w d,
      (pathOf w (3 + d) o q row (s1 ++ s2)).nodes.getD l default =
        climbNode (leafDigest row) q s1 l := fun l hl ↦ by
    rw [pathOf_node (by rw [hh]; omega) (by rw [hsl, hh]; omega),
      climbNode_prefix _ _ _ _ (by rw [hlen1]; exact hl)]
  have hrec : PathRecOf rd w cd (σ ppRec) (pathOf w (3 + d) o q row (s1 ++ s2)) fold := by
    refine PathRecOf.of_runs (n := if ppB d = 0 then ppI w d else ppI w d + 1)
      (fun x ↦ if h : x < ppI w d then run x h
        else σ (.n (ppRunV (ppI w d) (ppB d) (ppMergeX d w))))
      (by split <;> exact (show _ ≤ 4 by omega)) (fun x hx ↦ ?_) hpre.winsAt hpre.foldAt
      hpre.leafAt r8 (by show d + 1 = qw * w - (Tie.ofCode (3 + d)).hashed (qw * w); rw [hh]; omega)
      hpre.winsRun (by rw [hnodeW 0 (Nat.zero_le _), climbNode_zero]; exact hpre.node) ?_ ?_
      (by rw [hsibs]; exact hsl)
    · by_cases hxi : x < ppI w d
      · -- a walked window
        rw [dite_eq_left hxi, hnodeW _ (Nat.mul_le_mul_left _ hxi.le), hsibs,
          List.drop_append_of_le_length (by rw [hlen1]; exact Nat.mul_le_mul_left _ hxi.le),
          List.take_append_of_le_length (by
            rw [List.length_drop, hlen1, ← Nat.mul_sub]
            exact Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hxi))]
        exact ⟨hrunL x hxi, hrunR x hxi⟩
      · -- the part
        have hb0 : ppB d ≠ 0 := fun h0 ↦ by rw [ite_eq_left h0] at hx; exact hxi hx
        rw [ite_eq_right hb0] at hx
        obtain rfl : x = ppI w d := by omega
        rw [dite_eq_right hxi, hnodeW _ le_rfl, hsibs, List.drop_left' hlen1,
          List.take_of_length_le (by rw [hs2]; exact hbq.le)]
        refine ⟨?_, RunIf.of_low (k' := pathWindow q (ppI w d)) (hrun hb0)
          (by rw [hs2, Nat.mod_mod])⟩
        unfold ppPartT ppPartQ ppPartD ppPartArg at hpartB
        rw [ite_eq_right hb0] at hpartB
        exact hpartB.atom (a := .load (.n (ppRunV (ppI w d) (ppB d) (ppMergeX d w))) ppRec
          (ppI w d)) (by simp)
    · show (if ppB d = 0 then ppI w d else ppI w d + 1) * qw <
        (Tie.ofCode (3 + d)).hashed (qw * w) + qw
      rw [hh, ← hlev, Nat.mul_comm _ qw]
      split
      · omega
      · rw [Nat.mul_succ]
        omega
    · show (Tie.ofCode (3 + d)).hashed (qw * w) ≤
        (if ppB d = 0 then ppI w d else ppI w d + 1) * qw
      rw [hh, ← hlev, Nat.mul_comm _ qw]
      split
      · omega
      · rw [Nat.mul_succ]
        omega
  refine ⟨pathOf_ok hpre.pos hsl htieOk, hrec, fun h ↦ ?_⟩
  have h' : Tie.ofCode (3 + d) = .same := h
  rw [hc] at h'
  cases h'

end

end LeanVM.Guest.B1.LeanPcs
