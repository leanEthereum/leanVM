/-
  Guest.Functions.Whir.CHonMemLv

  A level's memory, read from the honest buffers: what MidC, FinC and OsHonest read of it.
-/

module

public import Guest.Functions.Whir.CHonBuf
public import Guest.Functions.Whir.CHonStatic
public import Guest.Functions.Place.OsProtoSpec
import Mathlib.Data.List.GetD

/-!
## Reading the honest buffers back from a memory holding them.
-/

/-!
# The honest buffers, read back

On a memory holding the honest buffers at the base `b` (`OsMemA rd c b h.own`): `OsHD.load`, a
word of buffer `j` (`ownW j`) within its size; `OsHD.reads`, the whole of it when it fits. The
buffers' sizes (`HonStatic`) and words (`ownW_*`) at the indices the body reads: the head's
eleven, each non-final level's message (`11 + l`), the final lane (`11 + y`) and the finish's
seven (`12 + y + k`).
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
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
theorem ownW_coefs : h.ownW 3 = h.coefsC := by simp [ownW]
theorem ownW_betas : h.ownW 4 = h.betasC := by simp [ownW]
theorem ownW_mus : h.ownW 5 = h.musC := by simp [ownW]
theorem ownW_hs : h.ownW 6 = h.hsC := by simp [ownW]
theorem ownW_oodz : h.ownW 7 = h.oodzC := by simp [ownW]
theorem ownW_ood : h.ownW 8 = h.oodC := by simp [ownW]
theorem ownW_posTot : h.ownW 9 = h.posTotC := by simp [ownW]
theorem ownW_qry : h.ownW 10 = h.qryC := by simp [ownW]

theorem ownW_sent {l : ℕ} (hl : l < h.c.yrLevel) : h.ownW (11 + l) = h.sentC l := by
  simp only [ownW, show ¬ (11 + l < 11) by omega, show 11 + l < 11 + h.c.yrLevel by omega, ↓reduceIte,
    Nat.add_sub_cancel_left]

theorem ownW_lane : h.ownW (11 + h.c.yrLevel) = h.hsFC := by
  simp only [ownW, show ¬ (11 + h.c.yrLevel < 11) by omega, lt_irrefl, ↓reduceIte]

theorem ownW_fin {k : ℕ} (hk : k < 7) :
    h.ownW (12 + h.c.yrLevel + k) =
      [h.T, finPtC h.c h.G h.T, finPt1C h.c h.G h.T, finBdC h.c h.G h.T h.recs, finLsC h.c h.G h.T h.recs,
        finLaC h.c h.G h.T h.recs, finIchC h.c h.G h.T h.recs h.li h.tr.2.1].getD k [] := by
  simp only [ownW, show ¬ (12 + h.c.yrLevel + k < 11) by omega,
    show ¬ (12 + h.c.yrLevel + k < 11 + h.c.yrLevel) by omega,
    show ¬ (12 + h.c.yrLevel + k = 11 + h.c.yrLevel) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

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

theorem mid {l : ℕ} (hl : l < c.yrLevel) :
    (c.levels.getD l default).logCols ≤ ligColsCap ∧ (c.levels.getD l default).folds ≤ hsStride :=
  hS.2.2.2.2.2.1 l hl

theorem fo0 : (c.levels.getD 0 default).foldsOff = 0 := hS.2.2.2.2.2.2.1

theorem fo {l : ℕ} (hl : l + 1 < c.levels.length) :
    (c.levels.getD (l + 1) default).foldsOff =
      (c.levels.getD l default).foldsOff + (c.levels.getD l default).folds :=
  hS.2.2.2.2.2.2.2.1 l (by have := hS.2.1; omega)

theorem foT : (c.levels.getD c.yrLevel default).foldsOff + (c.levels.getD c.yrLevel default).folds =
    c.nFolds := hS.2.2.2.2.2.2.2.2.1

theorem posWins : osPosTotal c ≤ qWins := hS.2.2.2.2.2.2.2.2.2.1

theorem len : (osSizesL c).length = 19 + c.yrLevel := hS.2.2.2.2.2.2.2.2.2.2.1

theorem head {j : ℕ} (hj : j < 11) : (osSizesL c).getD j 0 = (headSizes c (osPosTotal c)).getD j 0 :=
  hS.2.2.2.2.2.2.2.2.2.2.2.1 j hj

theorem sent {l : ℕ} (hl : l < c.yrLevel) :
    (osSizesL c).getD (11 + l) 0 = 2 + (c.levels.getD l default).folds :=
  hS.2.2.2.2.2.2.2.2.2.2.2.2.1 l hl

theorem lane : (osSizesL c).getD (11 + c.yrLevel) 0 = c.yrLen + (c.levels.getD c.yrLevel default).folds :=
  hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem fin {k : ℕ} (hk : k < 7) : (osSizesL c).getD (12 + c.yrLevel + k) 0 =
    [yrLogCap, pointCap, pointCap, c.levels.length * ligColsCap, c.levels.length, c.levels.length,
      2 * c.levels.length].getD k 0 :=
  hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk

theorem posTot {ri : ℕ} (hri : ri < ligNRates) (hL : c.levelsAt.getD ri [] = c.levels) :
    c.posTotal.getD ri 0 = osPosTotal c :=
  hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ri hri hL

/-- The head's buffers' indices are buffers. -/
theorem headLt {j : ℕ} (hj : j < 11) : j < (osSizesL c).length := by rw [hS.len]; omega

theorem sentLt {l : ℕ} (hl : l ≤ c.yrLevel) : 11 + l < (osSizesL c).length := by rw [hS.len]; omega

theorem finLt {k : ℕ} (hk : k < 7) : 12 + c.yrLevel + k < (osSizesL c).length := by
  rw [hS.len]; omega

end HonStatic

end
end LeanVM.Guest.Functions.Whir

/-!
# A level's memory, honestly

On a memory holding the honest buffers at `b` (`OsMemA rd c b h.own`), the configuration's facts
`HonStatic c`, for level `l`:

* `mid_sent`, `mid_roots`, `mid_hs`, `mid_glue`: a non-final level's `MidC` memory fields at the
  pointers `osPtrA c b k` (`sent` at `13 + 2l`), `λ = (h.L l).lam h.logN`;
* `fin_hs`: the final level's lane in `final_msg` and normalized at `osIxHsF c`; `hsv_words`: the
  normalized lane, as `opening_queries` reads it;
* `pos_load`, `posW_at`: the decoded positions in `queries`;
* `fch_load`, `coefs_load`, `roundsAt_of`, `allRounds_getD`: the fold challenges and the rounds'
  coefficients.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.KeccakHash Common.Parameters

@[expose] public section

theorem getD_mapRange {n e : ℕ} (f : ℕ → E) (he : e < n) : ((List.range n).map f).getD e 0 = f e := by
  simp [List.getD_eq_getElem?_getD, he]

theorem getD_cons2 {a c : E} {l : List E} {j : ℕ} : (a :: c :: l).getD (2 + j) 0 = l.getD j 0 := by
  rw [show 2 + j = j + 1 + 1 by omega]; rfl

namespace OsHD

variable (h : OsHD) {rd : Reader} {b : ℕ}

/-! ## A non-final level -/

theorem mid_sent (hS : HonStatic h.c) (hm : OsMemA rd h.c b h.own) {l : ℕ} (hl : l < h.c.yrLevel)
    (hR : digestHalves (h.root (l + 1)) = ((h.L l).nw.x0, (h.L l).nw.x1)) :
    LoadHolds rd (osPtrA h.c b (11 + l)) 0 (h.L l).nw.x0 ∧
      LoadHolds rd (osPtrA h.c b (11 + l)) 1 (h.L l).nw.x1 ∧
      LoadHolds rd (osPtrA h.c b 1) (2 * l + 2) (h.L l).nw.x0 ∧
      LoadHolds rd (osPtrA h.c b 1) (2 * l + 3) (h.L l).nw.x1 := by
  have hyr := hS.yr
  have hl' : l < h.c.levels.length := by omega
  have hsz := hS.sent hl
  have h3 := hS.head (j := 1) (by omega)
  have hw := h.ownW_sent hl
  have s0 := h.load hm (hS.sentLt (le_of_lt hl)) (by unfold osIxQposA; omega) (e := 0) (by rw [hsz]; omega)
  have s1 := h.load hm (hS.sentLt (le_of_lt hl)) (by unfold osIxQposA; omega) (e := 1) (by rw [hsz]; omega)
  have r0 := h.load hm (hS.headLt (j := 1) (by omega)) (by unfold osIxQposA; omega) (e := 2 * l + 2)
    (by rw [h3]; simp [headSizes]; omega)
  have r1 := h.load hm (hS.headLt (j := 1) (by omega)) (by unfold osIxQposA; omega) (e := 2 * l + 3)
    (by rw [h3]; simp [headSizes]; omega)
  rw [hw] at s0 s1
  rw [ownW_roots, rootsC, getD_mapRange _ (by omega)] at r0 r1
  simp only [sentC, List.getD_cons_zero, List.getD_cons_succ] at s0 s1
  have e2 : (2 * l + 2) / 2 = l + 1 := by omega
  have e3 : (2 * l + 3) / 2 = l + 1 := by omega
  simp only [show (2 * l + 2) % 2 = 0 by omega, show (2 * l + 3) % 2 = 1 by omega, e2, e3, ↓reduceIte,
    one_ne_zero, hR] at r0 r1
  exact ⟨s0, s1, r0, r1⟩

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

theorem mid_hs (hS : HonStatic h.c) (hm : OsMemA rd h.c b h.own) {l : ℕ} (hl : l < h.c.yrLevel) {j : ℕ}
    (hj : j < ((h.c.levels.getD l default)).folds) :
    LoadHolds rd (osPtrA h.c b (11 + l)) (2 + j) ((h.L l).nw.high.getD j 0) ∧
      LoadHolds rd (osPtrA h.c b 6) (l * hsStride + j) ((h.L l).nw.high.getD j 0 *
        word (hsScale ((h.c.levels.getD l default)).vanish ((h.c.levels.getD l default)).highBits j
          (vanishInv (((h.c.levels.getD l default)).vanish + ((h.c.levels.getD l default)).logCols))) 0) := by
  have hyr := hS.yr
  have hl' : l < h.c.levels.length := by omega
  have hj8 : j < 8 := lt_of_lt_of_le hj (hS.mid hl).2
  have hsz := hS.sent hl
  have hny : l ≠ h.c.yrLevel := by omega
  have hw := h.ownW_sent hl
  have s := h.load hm (hS.sentLt (le_of_lt hl)) (by unfold osIxQposA; omega) (e := 2 + j) (by rw [hsz]; omega)
  rw [hw, sentC, getD_cons2] at s
  have h8 := hS.head (j := 6) (by omega)
  have hlt : l * 8 + j < h.c.levels.length * 8 := by
    have : (l + 1) * 8 ≤ h.c.levels.length * 8 := Nat.mul_le_mul_right _ (by omega)
    omega
  have h83 : (2 : ℕ) ^ 3 = 8 := rfl
  have t := h.load hm (hS.headLt (j := 6) (by omega)) (by unfold osIxQposA; omega) (e := l * 8 + j)
    (by rw [h8]; simp only [headSizes, List.getD_cons_succ, List.getD_cons_zero, hsStride, h83]; exact hlt)
  have e1 : (l * 8 + j) / 8 = l := by omega
  have e2 : (l * 8 + j) % 8 = j := by omega
  rw [ownW_hs, hsC, getD_mapRange _ (by simpa only [hsStride, h83] using hlt)] at t
  simp only [hsStride, h83, e1, e2, hl, hj, and_self, ↓reduceIte] at t
  exact ⟨s, t⟩

theorem mid_glue (hS : HonStatic h.c) (hm : OsMemA rd h.c b h.own) {l : ℕ} (hl : l < h.c.yrLevel) :
    LoadHolds rd (osPtrA h.c b 8) (l + 1) ((h.L l).lam h.logN) ∧
      LoadHolds rd (osPtrA h.c b 4) l ((h.L l).lam h.logN * (h.L l).lam h.logN *
        (h.L l).lam h.logN ^ ((h.c.levels.getD l default)).queries) ∧
      LoadHolds rd (osPtrA h.c b 5) l (lamInvOf ((h.L l).lam h.logN)) := by
  have hyr := hS.yr
  have h10 := hS.head (j := 8) (by omega)
  have h6 := hS.head (j := 4) (by omega)
  have h7 := hS.head (j := 5) (by omega)
  simp only [headSizes, List.getD_cons_succ, List.getD_cons_zero] at h10 h6 h7
  have a := h.load hm (hS.headLt (j := 8) (by omega)) (by unfold osIxQposA; omega) (e := l + 1)
    (by rw [h10]; omega)
  have bt := h.load hm (hS.headLt (j := 4) (by omega)) (by unfold osIxQposA; omega) (e := l) (by rw [h6]; omega)
  have mu := h.load hm (hS.headLt (j := 5) (by omega)) (by unfold osIxQposA; omega) (e := l) (by rw [h7]; omega)
  rw [ownW_ood, oodC, getD_mapRange _ (by omega)] at a
  rw [ownW_betas, betasC, getD_mapRange _ (by omega)] at bt
  rw [ownW_mus, musC, getD_mapRange _ (by omega)] at mu
  simp only [show 1 ≤ l + 1 by omega, Nat.add_sub_cancel, hl, and_self, ↓reduceIte] at a
  simp only [hl, ↓reduceIte, li] at bt mu
  refine ⟨a, by convert bt using 1; ring, mu⟩

/-! ## The final level -/

theorem fin_hs (hS : HonStatic h.c) (hm : OsMemA rd h.c b h.own) {j : ℕ}
    (hj : j < h.c.yrLen + ((h.c.levels.getD h.c.yrLevel default)).folds) :
    LoadHolds rd (osPtrA h.c b 0) j (h.Lf.fw.fold.getD j 0) ∧
      LoadHolds rd (osPtrA h.c b (osIxLaneA h.c)) j (h.Lf.fw.fold.getD j 0 *
        word (hsScale ((h.c.levels.getD h.c.yrLevel default)).vanish (h.c.yrLog + 1) j 1) 0) := by
  have hyr := hS.yr
  have hl : h.c.yrLevel < h.c.levels.length := by omega
  have h2 := hS.head (j := 0) (by omega)
  simp only [headSizes, List.getD_cons_zero] at h2
  have a := h.load hm (hS.headLt (j := 0) (by omega)) (by unfold osIxQposA; omega) (e := j) (by rw [h2]; exact hj)
  rw [ownW_fmsg, fmsgC] at a
  have hsz := hS.lane
  have hw := h.ownW_lane
  have hx : osIxLaneA h.c = 11 + h.c.yrLevel := rfl
  rw [hx]
  have t := h.load hm (hS.sentLt le_rfl) (by unfold osIxQposA; omega) (e := j) (by rw [hsz]; exact hj)
  rw [hw, hsFC, getD_mapRange _ hj] at t
  exact ⟨a, t⟩

/-- The final level's normalized lane, as `opening_queries` reads it. -/
theorem hsv_words (hS : HonStatic h.c) (hm : OsMemA rd h.c b h.own) :
    WordsAt rd (osHsPtrA h.c b h.c.yrLevel) h.hsFC := by
  intro j hj
  have hj' : j < h.c.yrLen + ((h.c.levels.getD h.c.yrLevel default)).folds := by simpa [hsFC] using hj
  simp only [osHsPtrA, ↓reduceIte, hsFC, getD_mapRange _ hj']
  exact (h.fin_hs hS hm hj').2

/-! ## The positions -/

theorem qMark_eq : qMark = 2 * qWins := by decide

theorem qFold_eq : qFold = 3 * qWins := by decide

/-- The queries' cells' size. -/
theorem qry_size (hS : HonStatic h.c) : (osSizesL h.c).getD 10 0 = osPosTotal h.c + qFold := by
  have h10 := hS.head (j := 10) (by omega)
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
    LoadHolds rd (osPtrA h.c b 10) e (h.qryC.getD e 0) := by
  have hj := hS.headLt (j := 10) (by omega)
  have hsz := h.qry_size hS
  have hlen : (osOwnA h.own 10).length = osPosTotal h.c + qFold := by
    rw [osOwnA, h.own_getD hj, ownAt, fitTo_length, hsz]
  have := hm 10 hj e (by rw [hlen]; exact he) fun hc ↦ hne hc.2
  rwa [osOwnA, h.own_getD hj, ownAt, fitTo_getD (by rw [hsz]; exact he), ownW_qry] at this

/-- A level's position `k` in the queries' cells. -/
theorem pos_load (hS : HonStatic h.c) (hm : OsMemA rd h.c b h.own) {l k : ℕ} (hl : l < h.c.levels.length)
    (hk : k < ((h.c.levels.getD l default)).squeezes * sqPer ((h.c.levels.getD l default))) :
    LoadHolds rd (osPtrA h.c b 10) (((h.c.levels.getD l default)).posOff + k) (h.qposAt l k) := by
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
  show (h.own.getD 10 []).getD _ 0 = _
  rw [h.own_getD (hS.headLt (j := 10) (by omega)), ownAt, fitTo_getD (by rw [h9]; omega),
    ownW_qry, Nat.add_assoc, h.qry_pos hS hl hk, qposAt]
  have hP : 0 < sqPer (h.c.levels.getD l default) := by omega
  rw [Nat.add_comm (j * _) i, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hi, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

/-! ## The fold challenges and the rounds -/

theorem fch_load (hS : HonStatic h.c) (hm : OsMemA rd h.c b h.own) {i : ℕ} (hi : i < h.c.nFolds) :
    LoadHolds rd (osPtrA h.c b 2) i (h.G.getD i 0) := by
  have h4 := hS.head (j := 2) (by omega)
  simp only [headSizes, List.getD_cons_succ, List.getD_cons_zero] at h4
  have a := h.load hm (hS.headLt (j := 2) (by omega)) (by unfold osIxQposA; omega) (e := i) (by rw [h4]; exact hi)
  rwa [ownW_fch, fchC] at a

theorem coefs_load (hS : HonStatic h.c) (hm : OsMemA rd h.c b h.own) {i : ℕ} (hi : i < h.c.nFolds) :
    LoadHolds rd (osPtrA h.c b 3) (2 * i) (h.allRounds.getD i ⟨0, 0⟩).alpha ∧
      LoadHolds rd (osPtrA h.c b 3) (2 * i + 1) (h.allRounds.getD i ⟨0, 0⟩).beta := by
  have h5 := hS.head (j := 3) (by omega)
  simp only [headSizes, List.getD_cons_succ, List.getD_cons_zero] at h5
  have a t := h.load hm (hS.headLt (j := 3) (by omega)) (by unfold osIxQposA; omega) (e := 2 * i + t)
  have a0 := a 0 (by rw [h5]; omega)
  have a1 := a 1 (by rw [h5]; omega)
  rw [ownW_coefs, coefsC, getD_mapRange _ (by omega)] at a0 a1
  have d0 : (2 * i + 0) / 2 = i := by omega
  have d1 : (2 * i + 1) / 2 = i := by omega
  have m0 : (2 * i + 0) % 2 = 0 := by omega
  have m1 : (2 * i + 1) % 2 = 1 := by omega
  simp only [d0, d1, m0, m1, ↓reduceIte, one_ne_zero] at a0 a1
  exact ⟨a0, a1⟩

/-- A flattened list read at a level's offset. -/
theorem flatMap_getD {α β : Type} (f : α → List β) (d : β) [Inhabited α] :
    ∀ (L : List α) (l j : ℕ), l < L.length → j < (f (L.getD l default)).length →
      (L.flatMap f).getD (((L.take l).map fun a ↦ (f a).length).sum + j) d = (f (L.getD l default)).getD j d
  | [], _, _, hl, _ => absurd hl (by simp)
  | a :: L, 0, j, _, hj => by
    simp only [List.getD_cons_zero] at hj ⊢
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatMap_cons,
      List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  | a :: L, l + 1, j, hl, hj => by
    simp only [List.getD_cons_succ] at hj ⊢
    have ih := flatMap_getD f d L l j (by simp at hl; omega) hj
    simp only [List.flatMap_cons, List.take_succ_cons, List.map_cons, List.sum_cons]
    rw [List.getD_append_right _ _ _ _ (by omega), show (f a).length + (List.map (fun a ↦ (f a).length)
      (List.take l L)).sum + j - (f a).length = (List.map (fun a ↦ (f a).length) (List.take l L)).sum + j by
      omega]
    exact ih

/-- **A level's rounds within every level's**, the rounds counted by the rows. -/
theorem allRounds_getD (hS : HonStatic h.c) (hL : h.Ls.length = h.c.levels.length)
    (hrl : ∀ i < h.c.levels.length, (h.L i).rounds.length = ((h.c.levels.getD i default)).folds)
    {l j : ℕ} (hl : l < h.c.levels.length) (hj : j < ((h.c.levels.getD l default)).folds) :
    h.allRounds.getD (((h.c.levels.getD l default)).foldsOff + j) ⟨0, 0⟩ = (h.L l).rounds.getD j ⟨0, 0⟩ := by
  have hoff : ∀ l ≤ h.c.levels.length, ((h.Ls.take l).map fun a ↦ a.rounds.length).sum =
      if l = 0 then 0 else ((h.c.levels.getD (l - 1) default)).foldsOff + ((h.c.levels.getD (l - 1) default)).folds := by
    intro l
    induction l with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm' : m < h.Ls.length := by omega
      rw [List.take_add_one, List.map_append, List.sum_append, ih (by omega), List.getElem?_eq_getElem hm']
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hr : h.Ls[m].rounds.length = ((h.c.levels.getD m default)).folds := by
        have := hrl m (by omega)
        simpa only [OsHD.L, List.getD_eq_getElem _ _ hm'] using this
      rw [hr]
      rcases m with _ | m
      · simpa using hS.fo0
      · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [hS.fo (l := m) (by omega)]
  have hl' : ((h.Ls.take l).map fun a ↦ a.rounds.length).sum = ((h.c.levels.getD l default)).foldsOff := by
    rw [hoff l hl.le]
    rcases l with _ | l
    · simpa using hS.fo0.symm
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [hS.fo (l := l) hl]
  have := flatMap_getD (fun a : LvAt ↦ a.rounds) ⟨0, 0⟩ h.Ls l j (by omega)
    (by rw [hrl l hl]; exact hj)
  rw [hl'] at this
  exact this

/-- OsHonest's `RoundsAt` of level `l`'s rounds at its coefficients. -/
theorem roundsAt_of (hS : HonStatic h.c) (hm : OsMemA rd h.c b h.own) (hL : h.Ls.length = h.c.levels.length)
    (hrl : ∀ i < h.c.levels.length, (h.L i).rounds.length = ((h.c.levels.getD i default)).folds) {l : ℕ}
    (hl : l < h.c.levels.length) :
    RoundsAt rd (osPtrA h.c b 3 * gen ^ (2 * ((h.c.levels.getD l default)).foldsOff)) (h.L l).rounds := by
  intro j hj
  rw [hrl l hl] at hj
  have hT : ((h.c.levels.getD l default)).foldsOff + ((h.c.levels.getD l default)).folds ≤ h.c.nFolds := by
    have hyr := hS.yr
    have key : ∀ d, l + d ≤ h.c.yrLevel →
        ((h.c.levels.getD l default)).foldsOff + ((h.c.levels.getD l default)).folds ≤
          ((h.c.levels.getD (l + d) default)).foldsOff + ((h.c.levels.getD (l + d) default)).folds := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        have := ih (by omega)
        rw [show l + (d + 1) = l + d + 1 by omega, hS.fo (l := l + d) (by omega)]
        omega
    have := key (h.c.yrLevel - l) (by omega)
    rw [show l + (h.c.yrLevel - l) = h.c.yrLevel by omega, hS.foT] at this
    exact this
  obtain ⟨a0, a1⟩ := h.coefs_load hS hm (i := ((h.c.levels.getD l default)).foldsOff + j) (by omega)
  rw [h.allRounds_getD hS hL hrl hl hj] at a0 a1
  refine ⟨?_, ?_⟩ <;> rw [loadHolds_mul_gen_pow]
  · rw [show 2 * ((h.c.levels.getD l default)).foldsOff + 2 * j = 2 * (((h.c.levels.getD l default)).foldsOff + j) by ring]; exact a0
  · rw [show 2 * ((h.c.levels.getD l default)).foldsOff + (2 * j + 1) = 2 * (((h.c.levels.getD l default)).foldsOff + j) + 1 by ring]
    exact a1

end OsHD

end
end LeanVM.Guest.Functions.Whir
