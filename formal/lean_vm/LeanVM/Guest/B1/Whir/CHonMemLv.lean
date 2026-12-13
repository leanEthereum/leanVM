/-
  LeanVM.Guest.B1.Whir.CHonMemLv

  A level's memory, read from the honest buffers: what MidC, FinC and OsHonest read of it.
-/

module

public import LeanVM.Guest.B1.Whir.CHonBuf
public import LeanVM.Guest.B1.Whir.CHonStatic
public import LeanVM.Guest.B1.Place.OsProtoSpec
import Mathlib.Data.List.GetD

/-!
## Reading the honest buffers back from a memory holding them.
-/

/-!
# The honest buffers, read back

On a memory holding the honest buffers at the base `b` (`OsMemA rd c b h.own`): `OsHD.load`, a
word of buffer `j` (`ownW j`) within its size; `OsHD.reads`, the whole of it when it fits. The
buffers' sizes (`HonStatic`) and words (`ownW_*`) at the indices the body reads: the head's nine, the normalized final polynomial (`9`) and the finish's seven (`10 + k`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

namespace OsHD

variable (h : OsHD) {rd : Reader} {b : ℕ}

/-- **A word of buffer `j`**, within its size. -/
theorem load (hm : OsMemA rd h.c b h.own) {j e : ℕ} (hj : j < (osSizesL h.c).length)
    (hne : j ≠ osIxQposA) (he : e < (osSizesL h.c).getD j 0) :
    LoadHolds rd (osPtrA h.c b j) e ((h.ownW j).getD e 0) := by
  have hr : ReadsAt rd (osPtrA h.c b j) (h.own.getD j []) := fun k hk ↦ by
    have := hm j hj k hk fun hc ↦ hne hc.1
    rwa [osOwnA, List.getD_eq_getElem _ _ hk] at this
  rw [h.own_getD hj] at hr
  have := readsAt_getD' hr (by simp only [ownAt, fitTo_length]; exact he)
  rwa [ownAt, fitTo_getD he] at this

/-- **Buffer `j`'s words**, when they fit its size. -/
theorem reads (hm : OsMemA rd h.c b h.own) {j : ℕ} (hj : j < (osSizesL h.c).length)
    (hne : j ≠ osIxQposA) (hl : (h.ownW j).length ≤ (osSizesL h.c).getD j 0) :
    ReadsAt rd (osPtrA h.c b j) (h.ownW j) := fun e he ↦ by
  have := h.load hm hj hne (e := e) (by omega)
  rwa [List.getD_eq_getElem _ _ he] at this

/-! ## The buffers' words at their indices -/

theorem ownW_fmsg : h.ownW 0 = h.fmsgC := by simp [ownW]
theorem ownW_roots : h.ownW 1 = h.rootsC := by simp [ownW]
theorem ownW_fch : h.ownW 2 = h.fchC := by simp [ownW]
theorem ownW_betas : h.ownW 3 = h.betasC := by simp [ownW]
theorem ownW_mus : h.ownW 4 = h.musC := by simp [ownW]
theorem ownW_oodz : h.ownW 5 = h.oodzC := by simp [ownW]
theorem ownW_ood : h.ownW 6 = h.oodC := by simp [ownW]
theorem ownW_posTot : h.ownW 7 = h.posTotC := by simp [ownW]
theorem ownW_qry : h.ownW 8 = h.qryC := by simp [ownW]
theorem ownW_lane : h.ownW 9 = h.hsFC := by simp [ownW]

theorem ownW_fin {k : ℕ} (hk : k < 7) :
    h.ownW (10 + k) =
      [h.T, finPtC h.c h.G h.T, finPt1C h.c h.G h.T, finBdC h.c h.G h.T h.recs, finLsC h.c h.G h.T h.recs,
        finLaC h.c h.G h.T h.recs, finIchC h.c h.G h.T h.recs h.li h.tr.2.1].getD k [] := by
  simp only [ownW, show ¬ (10 + k < 9) by omega, show ¬ (10 + k = 9) by omega, ↓reduceIte,
    Nat.add_sub_cancel_left]

end OsHD

namespace HonStatic

variable {c : OsCfg} (hS : HonStatic c)
include hS

theorem yr : c.yrLevel + 1 = c.levels.length := hS.2.1
theorem ylog : c.yrLog ≤ yrLogCap := hS.2.2.1

theorem pos : ∀ l < c.levels.length, (c.levels.getD l default).posOff +
    (c.levels.getD l default).squeezes * sqPer (c.levels.getD l default) ≤
    (if l + 1 < c.levels.length then (c.levels.getD (l + 1) default).posOff
      else osPosTotal c) := hS.2.2.2.1

theorem per {l : ℕ} (hl : l < c.levels.length) : 1 ≤ sqPer (c.levels.getD l default) := hS.2.2.2.2.1 l hl

theorem mid {l : ℕ} (hl : l < c.yrLevel) : (c.levels.getD l default).logCols ≤ ligColsCap :=
  hS.2.2.2.2.2.1 l hl

theorem fo0 : (c.levels.getD 0 default).foldsOff = 0 := hS.2.2.2.2.2.2.1

theorem fo {l : ℕ} (hl : l + 1 < c.levels.length) :
    (c.levels.getD (l + 1) default).foldsOff =
      (c.levels.getD l default).foldsOff + (c.levels.getD l default).folds :=
  hS.2.2.2.2.2.2.2.1 l (by have := hS.2.1; omega)

theorem foT : (c.levels.getD c.yrLevel default).foldsOff + (c.levels.getD c.yrLevel default).folds =
    c.nFolds := hS.2.2.2.2.2.2.2.2.1

theorem posWins : osPosTotal c ≤ qWins := hS.2.2.2.2.2.2.2.2.2.1

theorem len : (osSizesL c).length = 17 := hS.2.2.2.2.2.2.2.2.2.2.1

theorem head {j : ℕ} (hj : j < 9) : (osSizesL c).getD j 0 = (headSizes c (osPosTotal c)).getD j 0 :=
  hS.2.2.2.2.2.2.2.2.2.2.2.1 j hj

theorem lane : (osSizesL c).getD 9 0 = c.yrLen := hS.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem fin {k : ℕ} (hk : k < 7) : (osSizesL c).getD (10 + k) 0 =
    [yrLogCap, pointCap, pointCap, c.levels.length * ligColsCap, c.levels.length, c.levels.length,
      2 * c.levels.length].getD k 0 :=
  hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk

theorem posTot {ri : ℕ} (hri : ri < ligNRates) (hL : c.levelsAt.getD ri [] = c.levels) :
    c.posTotal.getD ri 0 = osPosTotal c :=
  hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ri hri hL

/-- The head's buffers' indices are buffers. -/
theorem headLt {j : ℕ} (hj : j < 9) : j < (osSizesL c).length := by rw [hS.len]; omega

theorem laneLt : 9 < (osSizesL c).length := by rw [hS.len]; omega

theorem finLt {k : ℕ} (hk : k < 7) : 10 + k < (osSizesL c).length := by
  rw [hS.len]; omega

end HonStatic

end
end LeanVM.Guest.B1.Whir

/-!
# A level's memory, honestly

On a memory holding the honest buffers at `b` (`OsMemA rd c b h.own`), the configuration's facts
`HonStatic c`, for level `l`:

* `mid_root2`, `mid_roots`, `mid_glue`: a non-final level's `MidC` memory fields at the pointers
  `osPtrA c b k`, `λ = (h.L l).lam h.logN`;
* `fin_hs`: the final polynomial in `final_msg` and normalized in `hs`; `hsv_words`: the
  normalized polynomial, as `opening_queries` reads it;
* `pos_load`, `posW_at`: the decoded positions in `queries`;
* `fch_load`, `fch_reads`: the fold challenges.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

theorem getD_mapRange {n e : ℕ} (f : ℕ → E) (he : e < n) : ((List.range n).map f).getD e 0 = f e := by
  simp [List.getD_eq_getElem?_getD, he]

namespace OsHD

variable (h : OsHD) {rd : Reader} {b : ℕ}

/-! ## A non-final level -/

/-- A non-final level's next root's halves in `level_roots`. -/
theorem mid_root2 (hS : HonStatic h.c) (hm : OsMemA rd h.c b h.own) {l : ℕ} (hl : l < h.c.yrLevel)
    (hR : digestHalves (h.root (l + 1)) = ((h.L l).nw.x0, (h.L l).nw.x1)) :
    LoadHolds rd (osPtrA h.c b 1) (2 * l + 2) (h.L l).nw.x0 ∧
      LoadHolds rd (osPtrA h.c b 1) (2 * l + 3) (h.L l).nw.x1 := by
  have hyr := hS.yr
  have h3 := hS.head (j := 1) (by omega)
  have r0 := h.load hm (hS.headLt (j := 1) (by omega)) (by unfold osIxQposA; omega) (e := 2 * l + 2)
    (by rw [h3]; simp [headSizes]; omega)
  have r1 := h.load hm (hS.headLt (j := 1) (by omega)) (by unfold osIxQposA; omega) (e := 2 * l + 3)
    (by rw [h3]; simp [headSizes]; omega)
  rw [ownW_roots, rootsC, getD_mapRange _ (by omega)] at r0 r1
  have e2 : (2 * l + 2) / 2 = l + 1 := by omega
  have e3 : (2 * l + 3) / 2 = l + 1 := by omega
  simp only [show (2 * l + 2) % 2 = 0 by omega, show (2 * l + 3) % 2 = 1 by omega, e2, e3, ↓reduceIte,
    one_ne_zero, hR] at r0 r1
  exact ⟨r0, r1⟩

theorem mid_roots (hS : HonStatic h.c) (hm : OsMemA rd h.c b h.own) {l : ℕ} (hl : l < h.c.levels.length) :
    LoadHolds rd (osPtrA h.c b 1) (2 * l) (digestHalves (h.root l)).1 ∧
      LoadHolds rd (osPtrA h.c b 1) (2 * l + 1) (digestHalves (h.root l)).2 := by
  have h3 := hS.head (j := 1) (by omega)
  have r0 := h.load hm (hS.headLt (j := 1) (by omega)) (by unfold osIxQposA; omega) (e := 2 * l)
    (by rw [h3]; simp [headSizes]; omega)
  have r1 := h.load hm (hS.headLt (j := 1) (by omega)) (by unfold osIxQposA; omega) (e := 2 * l + 1)
    (by rw [h3]; simp [headSizes]; omega)
  rw [ownW_roots, rootsC, getD_mapRange _ (by omega)] at r0 r1
  simp only [show 2 * l % 2 = 0 by omega, show (2 * l + 1) % 2 = 1 by omega, show 2 * l / 2 = l by omega,
    show (2 * l + 1) / 2 = l by omega, ↓reduceIte, one_ne_zero] at r0 r1
  exact ⟨r0, r1⟩

theorem mid_glue (hS : HonStatic h.c) (hm : OsMemA rd h.c b h.own) {l : ℕ} (hl : l < h.c.yrLevel) :
    LoadHolds rd (osPtrA h.c b 6) (l + 1) ((h.L l).lam h.logN) ∧
      LoadHolds rd (osPtrA h.c b 3) l ((h.L l).lam h.logN * (h.L l).lam h.logN *
        (h.L l).lam h.logN ^ ((h.c.levels.getD l default)).queries) ∧
      LoadHolds rd (osPtrA h.c b 4) l (lamInvOf ((h.L l).lam h.logN)) := by
  have hyr := hS.yr
  have h10 := hS.head (j := 6) (by omega)
  have h6 := hS.head (j := 3) (by omega)
  have h7 := hS.head (j := 4) (by omega)
  simp only [headSizes, List.getD_cons_succ, List.getD_cons_zero] at h10 h6 h7
  have a := h.load hm (hS.headLt (j := 6) (by omega)) (by unfold osIxQposA; omega) (e := l + 1)
    (by rw [h10]; omega)
  have bt := h.load hm (hS.headLt (j := 3) (by omega)) (by unfold osIxQposA; omega) (e := l) (by rw [h6]; omega)
  have mu := h.load hm (hS.headLt (j := 4) (by omega)) (by unfold osIxQposA; omega) (e := l) (by rw [h7]; omega)
  rw [ownW_ood, oodC, getD_mapRange _ (by omega)] at a
  rw [ownW_betas, betasC, getD_mapRange _ (by omega)] at bt
  rw [ownW_mus, musC, getD_mapRange _ (by omega)] at mu
  simp only [show 1 ≤ l + 1 by omega, Nat.add_sub_cancel, hl, and_self, ↓reduceIte] at a
  simp only [hl, ↓reduceIte, li] at bt mu
  refine ⟨a, by convert bt using 1; ring, mu⟩

/-! ## The final level -/

/-- The final polynomial in `final_msg` and normalized in `hs`. -/
theorem fin_hs (hS : HonStatic h.c) (hm : OsMemA rd h.c b h.own) {j : ℕ} (hj : j < h.c.yrLen) :
    LoadHolds rd (osPtrA h.c b 0) j (h.Lf.fw.poly.getD j 0) ∧
      LoadHolds rd (osPtrA h.c b osIxLaneA) j (h.Lf.fw.poly.getD j 0 *
        word (hsScale ((h.c.levels.getD h.c.yrLevel default)).vanish h.c.yrLog j 1) 0) := by
  have h2 := hS.head (j := 0) (by omega)
  simp only [headSizes, List.getD_cons_zero] at h2
  have a := h.load hm (hS.headLt (j := 0) (by omega)) (by unfold osIxQposA; omega) (e := j) (by rw [h2]; exact hj)
  rw [ownW_fmsg, fmsgC] at a
  have t := h.load hm hS.laneLt (by unfold osIxQposA; omega) (e := j) (by rw [hS.lane]; exact hj)
  rw [h.ownW_lane, hsFC, getD_mapRange _ hj] at t
  exact ⟨a, t⟩

/-- The final level's normalized polynomial, as `opening_queries` reads it. -/
theorem hsv_words (hS : HonStatic h.c) (hm : OsMemA rd h.c b h.own) :
    WordsAt rd (osHsPtrA h.c b h.c.yrLevel) h.hsFC := by
  intro j hj
  have hj' : j < h.c.yrLen := by simpa [hsFC] using hj
  simp only [osHsPtrA, ↓reduceIte, hsFC, getD_mapRange _ hj']
  exact (h.fin_hs hS hm hj').2

/-! ## The positions -/

theorem qMark_eq : qMark = 2 * qWins := by decide

theorem qFold_eq : qFold = 3 * qWins := by decide

/-- The queries' cells' size. -/
theorem qry_size (hS : HonStatic h.c) : (osSizesL h.c).getD 8 0 = osPosTotal h.c + qFold := by
  have h10 := hS.head (j := 8) (by omega)
  simpa only [headSizes, List.getD_cons_succ, List.getD_cons_zero] using h10

/-- **A level's position `k`** in the queries' cells. -/
theorem qry_pos (hS : HonStatic h.c) {l k : ℕ} (hl : l < h.c.levels.length)
    (hk : k < ((h.c.levels.getD l default)).squeezes * sqPer ((h.c.levels.getD l default))) :
    h.qryC.getD (((h.c.levels.getD l default)).posOff + k) 0 = h.qposAt l k := by
  obtain ⟨hd, htop⟩ := chain_disj hS.pos
  have := htop l hl
  have := hS.posWins
  rw [qryC, getD_mapRange _ (by omega), ite_eq_left (by omega)]
  exact segAt_at hd hl hk

/-- **A level's query `k`'s mark** in the queries' cells. -/
theorem qry_mark (hS : HonStatic h.c) {l k : ℕ} (hl : l < h.c.levels.length)
    (hk : k < ((h.c.levels.getD l default)).squeezes * sqPer ((h.c.levels.getD l default))) :
    h.qryC.getD (qMark + ((h.c.levels.getD l default)).posOff + k) 0 = markOf (h.L l).phase k := by
  obtain ⟨hd, htop⟩ := chain_disj hS.pos
  have := htop l hl
  have := hS.posWins
  have := qMark_eq
  have := qFold_eq
  rw [qryC, getD_mapRange _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega),
    show qMark + (h.c.levels.getD l default).posOff + k - qMark = (h.c.levels.getD l default).posOff + k by omega]
  exact segAt_at hd hl hk

/-- **A level's query `k`'s row's fold** in the queries' cells. -/
theorem qry_fold (hS : HonStatic h.c) {l k : ℕ} (hl : l < h.c.levels.length)
    (hk : k < ((h.c.levels.getD l default)).squeezes * sqPer ((h.c.levels.getD l default))) :
    h.qryC.getD (qFold + ((h.c.levels.getD l default)).posOff + k) 0 = h.qfoldAt l k := by
  obtain ⟨hd, htop⟩ := chain_disj hS.pos
  have := htop l hl
  have := hS.posWins
  have := qMark_eq
  have := qFold_eq
  rw [qryC, getD_mapRange _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega),
    show qFold + (h.c.levels.getD l default).posOff + k - qFold = (h.c.levels.getD l default).posOff + k by omega]
  exact segAt_at hd hl hk

/-- **A word of the queries' cells** outside the windows' pointers, within the buffer. -/
theorem load_q (hS : HonStatic h.c) (hm : OsMemA rd h.c b h.own) {e : ℕ}
    (hne : ¬ (qWins ≤ e ∧ e < qMark)) (he : e < osPosTotal h.c + qFold) :
    LoadHolds rd (osPtrA h.c b 8) e (h.qryC.getD e 0) := by
  have hj := hS.headLt (j := 8) (by omega)
  have hsz := h.qry_size hS
  have hlen : (osOwnA h.own 8).length = osPosTotal h.c + qFold := by
    rw [osOwnA, h.own_getD hj, ownAt, fitTo_length, hsz]
  have := hm 8 hj e (by rw [hlen]; exact he) fun hc ↦ hne hc.2
  rwa [osOwnA, h.own_getD hj, ownAt, fitTo_getD (by rw [hsz]; exact he), ownW_qry] at this

/-- A level's position `k` in the queries' cells. -/
theorem pos_load (hS : HonStatic h.c) (hm : OsMemA rd h.c b h.own) {l k : ℕ} (hl : l < h.c.levels.length)
    (hk : k < ((h.c.levels.getD l default)).squeezes * sqPer ((h.c.levels.getD l default))) :
    LoadHolds rd (osPtrA h.c b 8) (((h.c.levels.getD l default)).posOff + k) (h.qposAt l k) := by
  obtain ⟨-, htop⟩ := chain_disj hS.pos
  have := htop l hl
  have := hS.posWins
  have a := h.load_q hS hm (e := ((h.c.levels.getD l default)).posOff + k) (by omega) (by omega)
  rwa [h.qry_pos hS hl hk] at a

/-- **A level's stored position**, squeeze `j`'s window `i`. -/
theorem posW_at (hS : HonStatic h.c) {l j i : ℕ} (hl : l < h.c.levels.length)
    (hj : j < (h.c.levels.getD l default).squeezes) (hi : i < sqPer (h.c.levels.getD l default)) :
    (osOwnA h.own osIxQposA).getD ((h.c.levels.getD l default).posOff + j * sqPer (h.c.levels.getD l default) + i) 0 =
      eOfNat (qwPosOf (h.c.levels.getD l default).depth ((h.L l).word h.logN j) i) := by
  have hk : j * sqPer (h.c.levels.getD l default) + i <
      (h.c.levels.getD l default).squeezes * sqPer (h.c.levels.getD l default) := by
    have : (j + 1) * sqPer (h.c.levels.getD l default) ≤
        (h.c.levels.getD l default).squeezes * sqPer (h.c.levels.getD l default) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  obtain ⟨-, htop⟩ := chain_disj hS.pos
  have htl := htop l hl
  have h9 := h.qry_size hS
  show (h.own.getD 8 []).getD _ 0 = _
  rw [h.own_getD (hS.headLt (j := 8) (by omega)), ownAt, fitTo_getD (by rw [h9]; omega),
    ownW_qry, Nat.add_assoc, h.qry_pos hS hl hk, qposAt]
  have hP : 0 < sqPer (h.c.levels.getD l default) := by omega
  rw [Nat.add_comm (j * _) i, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hi, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

/-! ## The fold challenges -/

theorem fch_load (hS : HonStatic h.c) (hm : OsMemA rd h.c b h.own) {i : ℕ} (hi : i < h.c.nFolds) :
    LoadHolds rd (osPtrA h.c b 2) i (h.G.getD i 0) := by
  have h4 := hS.head (j := 2) (by omega)
  simp only [headSizes, List.getD_cons_succ, List.getD_cons_zero] at h4
  have a := h.load hm (hS.headLt (j := 2) (by omega)) (by unfold osIxQposA; omega) (e := i) (by rw [h4]; exact hi)
  rwa [ownW_fch, fchC] at a

/-- A level's offset and folds stay within every fold challenge. -/
theorem folds_le (hS : HonStatic h.c) {l : ℕ} (hl : l < h.c.levels.length) :
    (h.c.levels.getD l default).foldsOff + (h.c.levels.getD l default).folds ≤ h.c.nFolds := by
  have hyr := hS.yr
  have key : ∀ d, l + d ≤ h.c.yrLevel →
      (h.c.levels.getD l default).foldsOff + (h.c.levels.getD l default).folds ≤
        (h.c.levels.getD (l + d) default).foldsOff + (h.c.levels.getD (l + d) default).folds := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd
      have := ih (by omega)
      rw [show l + (d + 1) = l + d + 1 by omega, hS.fo (l := l + d) (by omega)]
      omega
  have := key (h.c.yrLevel - l) (by omega)
  rwa [show l + (h.c.yrLevel - l) = h.c.yrLevel by omega, hS.foT] at this

/-- **A level's fold challenges** in `fold_challenges`, from its offset. -/
theorem fch_reads (hS : HonStatic h.c) (hm : OsMemA rd h.c b h.own) {l : ℕ} (hl : l < h.c.levels.length)
    {al : List E} (hal : al.length = (h.c.levels.getD l default).folds)
    (hG : ∀ j < (h.c.levels.getD l default).folds,
      h.G.getD ((h.c.levels.getD l default).foldsOff + j) 0 = al.getD j 0) :
    ReadsAt rd (osPtrA h.c b 2 * gen ^ (h.c.levels.getD l default).foldsOff) al := by
  have hT := h.folds_le hS hl
  intro j hj
  rw [← List.getD_eq_getElem _ 0 hj, loadHolds_mul_gen_pow, ← hG j (by omega)]
  exact h.fch_load hS hm (by omega)

end OsHD

end
end LeanVM.Guest.B1.Whir
