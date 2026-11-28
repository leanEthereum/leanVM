/-
  LeanVM.Guest.CoreMode.HeapLocItem

  The lean heap check's items, each sound against the rows live at its position: the witnesses' cells and runs
  written, a pointer's cell, a fact's side.
-/

module

public import LeanVM.Guest.CoreMode.HeapLocRow

/-!
# Items against the rows live at their position

`GoodAt T S q`: every row of `T` live at `q` has its fact at `q` (what `Sem.RowOk` gives where the path runs `q`).
Against it, each item kind of `HLoc.item` (`HeapLoc.lean`) gives its conclusion:

* `ptrIs_valW`: a pointer's cell (`ptrIs`), `side_valW`: a fact's side (`side`);
* the witnesses (kinds 0 to 5, `witItem`): `witItem_w`, the cell `c` written; kind 6, `cov_run`, the run
  `(c, r3, J, X)` written.

Some of the checker's tests add or subtract one on a cell (kind 5's lower bound `J + 1`, kind 6's `R.lo + 1`,
`Q.hi - 1`, `R.hi + 1`): the checker asks that the offset does not carry into the id (`NC`).
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Local
open LeanVM.Guest.Exec (natSeq natSeq_eq)

@[expose] public noncomputable section

/-- The fact of `F` row `r`. -/
def factOf (T : Tabs) (r : ℕ) : HFact := .lt (dec T (lane T.F (3 * r))) (dec T (lane T.F (3 * r + 1)))

/-- The fact of `E` row `r`. -/
def envOf (T : Tabs) (r : ℕ) : HFact := .env (lane T.E (3 * r)) (dec T (lane T.E (3 * r + 1)))

/-- The fact of `A` row `r`, `pk3 d a b`: `d`'s word is `a`'s plus `b`'s. -/
def sumOf (T : Tabs) (r : ℕ) : HFact :=
  .sum (lane T.A (2 * r) % 2097152) (baseC (lane T.A (2 * r) / 2097152 % 2097152))
    (baseC (lane T.A (2 * r) / 4398046511104))

/-- The row count of table `i`: `0` `W`, `1` `R`, `2` `F`, `3` `E`, `4` `A`, `5` `PF`, else `Q`. -/
def cnt (T : Tabs) : ℕ → ℕ
  | 0 => T.nW
  | 1 => T.nR
  | 2 => T.nF
  | 3 => T.nE
  | 4 => T.nA
  | 5 => T.nPF
  | _ => T.nQ

/-- The scope lane of row `r` of table `i`. -/
def scOf (T : Tabs) : ℕ → ℕ → ℕ
  | 0, r => lane T.W (3 * r + 1)
  | 1, r => lane T.R (5 * r + 4)
  | 2, r => lane T.F (3 * r + 2)
  | 3, r => lane T.E (3 * r + 2)
  | 4, r => lane T.A (2 * r + 1)
  | 5, r => lane T.PF (3 * r + 2)
  | _, r => lane T.Q (6 * r + 5)

/-- The fact of row `r` of table `i`. -/
def rowF (T : Tabs) : ℕ → ℕ → HFact
  | 0, r => .wv (dec T (lane T.W (3 * r))) (lane T.W (3 * r + 2))
  | 1, r => .run (runOf T r)
  | 2, r => factOf T r
  | 3, r => envOf T r
  | 4, r => sumOf T r
  | 5, r => pfOf T r
  | _, r => qOf T r

/-- **The `E` rows live at `q` hold there.** -/
def GoodE (T : Tabs) (S : Sem) (q : ℕ) : Prop := ∀ r < T.nE, live (lane T.E (3 * r + 2)) q = true → S.Hd (envOf T r) q

/-- **The rows live at `q` hold there.** -/
structure GoodAt (T : Tabs) (S : Sem) (q : ℕ) : Prop where
  W : ∀ r < T.nW, live (lane T.W (3 * r + 1)) q = true → S.Hd (.wv (dec T (lane T.W (3 * r))) (lane T.W (3 * r + 2))) q
  R : ∀ r < T.nR, live (lane T.R (5 * r + 4)) q = true → S.Hd (.run (runOf T r)) q
  F : ∀ r < T.nF, live (lane T.F (3 * r + 2)) q = true → S.Hd (factOf T r) q
  E : GoodE T S q
  A : ∀ r < T.nA, live (lane T.A (2 * r + 1)) q = true → S.Hd (sumOf T r) q
  PF : ∀ r < T.nPF, live (lane T.PF (3 * r + 2)) q = true → S.Hd (pfOf T r) q
  Q : ∀ r < T.nQ, live (lane T.Q (6 * r + 5)) q = true → S.Hd (qOf T r) q
  P : ∀ k < T.nP, S.Hd (.w (dec T (lane T.P k))) q

/-- Adding one to the cell `x` does not carry into its id. -/
def NC (x : ℕ) : Prop := x % 4294967296 + 1 < 4294967296

theorem nc_of {x : ℕ} (h : Nat.blt (Nat.mod x 4294967296) 4294967295 = true) : NC x := by
  have := blt_t h; unfold NC; simp only [nmod] at this; omega

theorem dec_succ {T : Tabs} {x : ℕ} (h : NC x) : dec T (x + 1) = (dec T x).shift 1 := by
  unfold NC at h
  have e1 : (x + 1) / 4294967296 = x / 4294967296 := by omega
  have e2 : (x + 1) % 4294967296 = x % 4294967296 + 1 := by omega
  simp only [dec, CCell.shift, e1, e2]

variable {T : Tabs} {S : Sem} {q : ℕ}

theorem isE_spec {r p v : ℕ} (h : isE T r p v = true) :
    r < T.nE ∧ lane T.E (3 * r) = v ∧ live (lane T.E (3 * r + 2)) p = true := by
  simp only [isE, Bool.and_eq_true] at h
  exact ⟨blt_t h.1.1, beq_t h.1.2, h.2⟩

theorem isF_spec {f p a b : ℕ} (h : isF T f p a b = true) :
    f < T.nF ∧ lane T.F (3 * f) = a ∧ lane T.F (3 * f + 1) = b ∧ live (lane T.F (3 * f + 2)) p = true := by
  simp only [isF, Bool.and_eq_true] at h
  exact ⟨blt_t h.1.1.1, beq_t h.1.1.2, beq_t h.1.2, h.2⟩

/-- An `E` row live at `q`: its value's word is its cell's. -/
theorem GoodE.env (hE : GoodE T S q) {r v : ℕ} (h : isE T r q v = true) :
    vw S.σ v = (dec T (lane T.E (3 * r + 1))).valW (vw S.σ) := by
  obtain ⟨h1, h2, h3⟩ := isE_spec h
  have := HFact.env_valW (hE r h1 h3)
  rwa [h2] at this

theorem GoodAt.env (hG : GoodAt T S q) {r v : ℕ} (h : isE T r q v = true) :
    vw S.σ v = (dec T (lane T.E (3 * r + 1))).valW (vw S.σ) := hG.E.env h

/-- An `F` row live at `q`, of sides `a`, `b`. -/
theorem GoodAt.lt (hG : GoodAt T S q) {f a b : ℕ} (h : isF T f q a b = true) :
    LtF (vw S.σ) (dec T a) (dec T b) := by
  obtain ⟨h1, h2, h3, h4⟩ := isF_spec h
  have := hG.F f h1 h4
  rw [factOf, h2, h3] at this
  exact this

/-- **A pointer's cell** (`ptrIs`): the word of the value `v` times `g^off`. -/
theorem ptrIs_valW (hG : GoodE T S q) {r v off c : ℕ} (h : ptrIs T q r v off c = true) :
    (dec T c).valW (vw S.σ) = vw S.σ v * ofK (addressOfIndex off) := by
  unfold ptrIs at h
  cases hr : Nat.beq r 1048575
  · rw [hr] at h
    simp only [Bool.cond_false, Bool.and_eq_true] at h
    rw [dec_plus h.2, valW_shift, ← hG.env h.1]
  · rw [hr] at h
    simp only [Bool.cond_true] at h
    rw [dec_isBase h, show (⟨[(v, 1)], off⟩ : CCell) = (baseC v).shift off by simp [baseC, CCell.shift], valW_shift,
      valW_baseC]

/-- The address of a pointer's cell: `cellAt`. -/
theorem ptrIs_addr (hG : GoodE T S q) {r v off c : ℕ} (h : ptrIs T q r v off c = true) :
    (dec T c).addr S.σ = cellAt S.σ (V.n v) off := by
  rw [addr_eq, CCell.addrW, ptrIs_valW hG h, cellAt, limb0_mul_ofK]; rfl

/-- **A fact's side** (`side`): the constant `v`, or the cell of a live row of the value `v`. -/
theorem side_valW (h0 : B0 T) (hG : GoodE T S q) {r v f : ℕ} (h : side T q r v f = true) :
    (r = 1048575 ∧ v < 4294967296 ∧ dec T f = ⟨[], v⟩) ∨
      (r ≠ 1048575 ∧ (dec T f).valW (vw S.σ) = vw S.σ v) := by
  unfold side at h
  cases hr : Nat.beq r 1048575
  · rw [hr] at h
    simp only [Bool.cond_false, Bool.and_eq_true] at h
    refine .inr ⟨fun e ↦ by rw [e] at hr; exact absurd hr (by decide), ?_⟩
    obtain ⟨h1, h2⟩ := h
    rw [← beq_t h2, hG.env h1]
  · rw [hr] at h
    simp only [Bool.cond_true, Bool.and_eq_true] at h
    have h1 := blt_t h.1
    rw [beq_t h.2]
    exact .inl ⟨beq_t hr, h1, dec_const h0 h1⟩

/-! ## Witnesses -/

theorem rows_R {r : ℕ} (h1 : r < T.nR) (h2 : live (lane T.R (5 * r + 4)) q = true) (hG : GoodAt T S q) :
    (HFact.run (runOf T r)).Holds S.rd (S.W q) S.σ := hG.R r h1 h2

/-- **A cell of a run** (`witItem`'s kinds 2, 3, 5, against a run row's lanes `rb`, `rS`, `rlo`, `rhi`): one of the
run's cells. Kind 5's lower bound `J + 1` does not carry. -/
theorem runIn (h0 : B0 T) (hp : prodsOk T = true) (hG : GoodAt T S q) {x k r2 c rb rS rlo rhi : ℕ}
    (hk : k = 2 ∨ k = 3 ∨ k = 5)
    (h : cond (Nat.beq k 2) (Nat.blt rlo 4294967296 && Nat.blt rhi 4294967296 && inRun c rb rS rlo rhi)
      (cond (Nat.beq k 3)
        (Nat.blt r2 T.nF && Nat.blt rlo 4294967296 && Nat.blt (lane T.F (3 * r2)) 4294967296 &&
          Nat.beq (lane T.F (3 * r2 + 1)) rhi && live (lane T.F (3 * r2 + 2)) q &&
          inRun c rb rS rlo (Nat.add (lane T.F (3 * r2)) 1))
      (cond (Nat.beq k 4)
        (sideR T q (fld x 129 1048576) (Nat.mod (fld x 305 18446744073709551616) 2097152) rlo &&
          sideR T q (fld x 149 1048576) (Nat.mod (Nat.div (fld x 305 18446744073709551616) 2097152) 2097152) rhi)
        (runItem T x k q r2 c rb rS rlo rhi))) = true) :
    RunSet (vw S.σ) (dec T rb) rS (dec T rlo) (dec T rhi) ((dec T c).addr S.σ) := by
  let R : PRun := ⟨dec T rb, rS, dec T rlo, dec T rhi⟩
  have hR : (HFact.run R).Holds S.rd (fun y ↦ RunSet (vw S.σ) R.base R.stride R.lo R.hi y) S.σ := fun _ hy ↦ hy
  show (HFact.w (dec T c)).Holds S.rd (fun y ↦ RunSet (vw S.σ) R.base R.stride R.lo R.hi y) S.σ
  rcases hk with rfl | rfl | rfl
  · simp only [show Nat.beq 2 2 = true from rfl, Bool.cond_true, Bool.and_eq_true] at h
    obtain ⟨⟨hlo, hhi⟩, hin⟩ := h
    have hlo := blt_t hlo; have hhi := blt_t hhi
    obtain ⟨-, j, hj1, hj2, hc⟩ := dec_inRun (T := T) hin
    exact HFact.w_of_runConst hR (by simp [R, dec_const h0 hlo]) (by simp [R, dec_const h0 hhi])
      (by simp [R, dec_const h0 hhi]; unfold capE; omega) (by simp [R, dec_const h0 hlo]; exact hj1)
      (by simp [R, dec_const h0 hhi]; exact hj2) hc
  · simp only [show Nat.beq 3 2 = false from rfl, show Nat.beq 3 3 = true from rfl, Bool.cond_false, Bool.cond_true,
      Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hr2, hlo⟩, hfa⟩, hb⟩, hlv2⟩, hin⟩ := h
    have hlo := blt_t hlo; have hfa := blt_t hfa
    obtain ⟨-, j, hj1, hj2, hc⟩ := dec_inRun (T := T) hin
    have hF := hG.F _ (blt_t hr2) hlv2
    rw [factOf, beq_t hb, dec_const h0 hfa] at hF
    exact HFact.w_of_runFact hR (by simp [R, dec_const h0 hlo]) (k := lane T.F (3 * r2))
      (by unfold capE; omega) hF (by simp [R, dec_const h0 hlo]; exact hj1) (by simp at hj2; omega) hc
  · simp only [show Nat.beq 5 2 = false from rfl, show Nat.beq 5 3 = false from rfl,
      show Nat.beq 5 4 = false from rfl, Bool.cond_false] at h
    unfold runItem at h
    simp only [natSeq_eq, show Nat.beq 5 5 = true from rfl, Bool.cond_true, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨⟨hM, ho⟩, hF⟩, hlo⟩ := h
    have ho := beq_t ho
    refine HFact.w_of_idx (J := dec T (fld x 169 18446744073709551616)) hR ?_ ?_ ?_
    · rw [valW_isM hp hM (by simpa [nmod, nadd, nmul] using ho), valW_mul, valW_pow]
    · exact hG.lt hF
    · rcases hlo with (hl | hl) | hl
      · left
        show (dec T rlo).bases = [] ∧ (dec T rlo).off = 0
        rw [beq_t hl, dec_const h0 (by norm_num)]
        exact ⟨rfl, rfl⟩
      · right; left; show (dec T rlo).valW _ = _; rw [beq_t hl]
      · right; right
        have := hG.lt hl.2
        rw [nadd, dec_succ (nc_of hl.1)] at this
        exact this

/-- The run of row `r` of `Q` (`b`) or `R`. -/
def rowRun (T : Tabs) (b : Bool) (r : ℕ) : PRun := cond b (qrOf T r) (runOf T r)

/-- **A cell of a run row** (kinds 2, 3, 5): row `r1` of `Q` (`hv = 1`) or `R`, below its count and live at `q`,
has the cell `c`. -/
theorem witItem_run (h0 : B0 T) (hp : prodsOk T = true) (hG : GoodAt T S q) {x k r1 c : ℕ}
    (hk : k = 2 ∨ k = 3 ∨ k = 5) (h : witItem T x k q r1 c = true) :
    r1 < cond (Nat.beq (fld x 301 16) 1) T.nQ T.nR ∧
      live (cond (Nat.beq (fld x 301 16) 1) (lane T.Q (6 * r1 + 5)) (lane T.R (5 * r1 + 4))) q = true ∧
      RunSet (vw S.σ) (rowRun T (Nat.beq (fld x 301 16) 1) r1).base (rowRun T (Nat.beq (fld x 301 16) 1) r1).stride
        (rowRun T (Nat.beq (fld x 301 16) 1) r1).lo (rowRun T (Nat.beq (fld x 301 16) 1) r1).hi
        ((dec T c).addr S.σ) := by
  have h0' : Nat.beq k 0 = false := by rcases hk with rfl | rfl | rfl <;> rfl
  have h1' : Nat.beq k 1 = false := by rcases hk with rfl | rfl | rfl <;> rfl
  have h6' : Nat.beq k 6 = false := by rcases hk with rfl | rfl | rfl <;> rfl
  unfold witItem at h
  simp only [h0', h1', h6', Bool.cond_false, natSeq_eq, bseq, Bool.not_false, Bool.and_true] at h
  cases hb : Nat.beq (fld x 301 16) 1 <;> rw [hb] at h <;>
    simp only [Bool.cond_true, Bool.cond_false, runLane, Bool.and_eq_true] at h <;> obtain ⟨⟨hr, hl⟩, h⟩ := h <;>
    exact ⟨blt_t hr, hl, runIn h0 hp hG hk h⟩

/-- **A witness** (kinds 0, 1, 2, 3, 5, `hv = 0`): the cell `c` written at `q`. -/
theorem witItem_w (h0 : B0 T) (hp : prodsOk T = true) (hG : GoodAt T S q) {x k r1 c : ℕ} (hk : k < 6)
    (hk4 : k ≠ 4) (hv : fld x 301 16 = 0) (h : witItem T x k q r1 c = true) : S.Hd (.w (dec T c)) q := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5) with rfl | rfl | hk'
  · unfold witItem at h
    simp only [show Nat.beq 0 0 = true from rfl, Bool.cond_true, Bool.and_eq_true] at h
    have := (hG.W r1 (blt_t h.1.1) h.2).1
    rwa [beq_t h.1.2] at this
  · unfold witItem at h
    simp only [show Nat.beq 1 0 = false from rfl, show Nat.beq 1 1 = true from rfl, Bool.cond_false, Bool.cond_true,
      Bool.and_eq_true] at h
    have := hG.P r1 (blt_t h.1)
    rwa [beq_t h.2] at this
  · obtain ⟨hr, hl, hin⟩ := witItem_run h0 hp hG hk' h
    rw [hv] at hr hl hin
    exact hG.R r1 hr hl _ hin

theorem dec_pred {x : ℕ} (h : 1 ≤ x % 4294967296) : dec T x = (dec T (x - 1)).shift 1 := by
  have e1 : (x - 1) / 4294967296 = x / 4294967296 := by omega
  have e2 : x % 4294967296 = (x - 1) % 4294967296 + 1 := by omega
  simp only [dec, CCell.shift, e1, e2]

/-- **A run inside a run**: the same base and stride, its bounds within. -/
theorem HFact.subR_of_cov {Q R : PRun} (hb : Q.base.valW (vw S.σ) = R.base.valW (vw S.σ)) (hS : Q.stride = R.stride)
    (hlo : LoLe (vw S.σ) Q R) (hhi : HiLe (vw S.σ) Q R) : S.Hd (.subR Q R) q := by
  rintro x ⟨ql, qh, j, hql, hqh, h1, h2, hx⟩
  obtain ⟨rl, hrl, hl⟩ := hlo ql hql
  obtain ⟨rh, hrh, hh⟩ := hhi qh hqh
  rw [hb, hS] at hx
  exact ⟨rl, rh, j, hrl, hrh, by omega, by omega, hx⟩

/-- **A run inside a run** (`runItem`'s coverage, kinds 6 and 26): the run `(c, r3, J, X)` inside the run
`(rb, rS, rlo, rhi)`, its bounds within by the case `lv` (lower) and `hv` (upper). `rlo + 1` (`lv = 2`), `X - 1`
(`hv = 3`), `rhi + 1` (`hv = 4`) do not carry. -/
theorem cov_sub (h0 : B0 T) (hG : GoodAt T S q) {x r2 c rb rS rlo rhi : ℕ}
    (h : runItem T x 6 q r2 c rb rS rlo rhi = true) :
    S.Hd (.subR ⟨dec T c, fld x 129 1048576, dec T (fld x 169 18446744073709551616),
      dec T (fld x 233 18446744073709551616)⟩ ⟨dec T rb, rS, dec T rlo, dec T rhi⟩) q := by
  unfold runItem at h
  simp only [natSeq_eq, show Nat.beq 6 5 = false from rfl, show Nat.beq 6 6 = true from rfl, Bool.cond_false,
    Bool.true_and, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hc, hS⟩, hlo⟩, hhi⟩ := h
  refine HFact.subR_of_cov (by rw [beq_t hc]) (beq_t hS) ?_ ?_
  · rcases cond_t hlo with ⟨e, hlo⟩ | ⟨-, hlo⟩
    · exact loLe_eq (by rw [beq_t hlo])
    rcases cond_t hlo with ⟨e, hlo⟩ | ⟨e, hlo⟩
    · simp only [Bool.and_eq_true] at hlo
      have h1 := blt_t hlo.1; have h2 := ble_t hlo.2
      exact loLe_const (by simp [dec_const h0 h1]) (by simp [dec_const h0 (lt_of_le_of_lt h2 h1)])
        (by simp [dec_const h0 h1, dec_const h0 (lt_of_le_of_lt h2 h1)]; exact h2)
        (by simp [dec_const h0 h1]; unfold capE; omega)
    · simp only [Bool.and_eq_true] at hlo
      obtain ⟨⟨⟨-, hnc⟩, hJ⟩, hF⟩ := hlo
      have hl := nc_of hnc
      refine loLe_succ (by rw [beq_t hJ, nadd, dec_succ hl]) (hG.lt hF)
  · rcases cond_t hhi with ⟨e, hhi⟩ | ⟨e0, hhi⟩
    · exact hiLe_eq (by rw [beq_t hhi])
    rcases cond_t hhi with ⟨e, hhi⟩ | ⟨e1, hhi⟩
    · simp only [Bool.and_eq_true] at hhi
      have h1 := blt_t hhi.1; have h2 := ble_t hhi.2
      exact hiLe_const (by simp [dec_const h0 (lt_of_le_of_lt h2 h1)]) (by simp [dec_const h0 h1])
        (by simp [dec_const h0 h1, dec_const h0 (lt_of_le_of_lt h2 h1)]; exact h2)
        (by simp [dec_const h0 h1]; unfold capE; omega)
    rcases cond_t hhi with ⟨e, hhi⟩ | ⟨e2, hhi⟩
    · exact hiLe_lt (hG.lt hhi)
    rcases cond_t hhi with ⟨e, hhi⟩ | ⟨e3, hhi⟩
    · simp only [Bool.and_eq_true] at hhi
      have hb := ble_t hhi.1
      simp only [nmod] at hb
      exact hiLe_pred (P := dec T (fld x 233 18446744073709551616 - 1)) (by rw [dec_pred hb]) (hG.lt hhi.2)
    rcases cond_t hhi with ⟨e, hhi⟩ | ⟨e4, hhi⟩
    · simp only [Bool.and_eq_true] at hhi
      have hn := nc_of hhi.1
      have := hG.lt hhi.2
      rw [nadd, dec_succ hn] at this
      exact hiLe_next this
    · simp only [Bool.and_eq_true] at hhi
      obtain ⟨⟨⟨⟨⟨⟨-, hr4⟩, hq⟩, hfa⟩, hle⟩, hb⟩, hlv4⟩ := hhi
      have hq := blt_t hq; have hfa := blt_t hfa; have hle := ble_t hle
      have hF := hG.F _ (blt_t hr4) hlv4
      rw [factOf, beq_t hb, dec_const h0 hfa] at hF
      exact hiLe_constFact (by simp [dec_const h0 hq]) (by simp [dec_const h0 hq]; unfold capE; omega)
        (by unfold capE; omega) (by simp [dec_const h0 hq]; simp at hle; omega) hF

/-- **A run inside a written run** (kind 6, `cov`): the run `(c, r3, J, X)` written at `q`, inside `R[r1]`. -/
theorem cov_run (h0 : B0 T) (hG : GoodAt T S q) {x r1 c : ℕ} (h : witItem T x 6 q r1 c = true) :
    S.Hd (.run ⟨dec T c, fld x 129 1048576, dec T (fld x 169 18446744073709551616),
      dec T (fld x 233 18446744073709551616)⟩) q := by
  unfold witItem at h
  simp only [natSeq_eq, show Nat.beq 6 0 = false from rfl, show Nat.beq 6 1 = false from rfl,
    show Nat.beq 6 4 = false from rfl, show Nat.beq 6 2 = false from rfl, show Nat.beq 6 3 = false from rfl,
    show Nat.beq 6 6 = true from rfl, bseq, Bool.not_true, Bool.and_false, Bool.cond_false, runLane,
    Bool.and_eq_true] at h
  obtain ⟨⟨hr1, hlv⟩, h⟩ := h
  exact HFact.run_of_subR (cov_sub h0 hG h) (hG.R r1 (blt_t hr1) hlv)

theorem def_qcov {x p r1 c : ℕ} (h : defItem T x 26 p r1 c = true) :
    dQcov T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq] at h; exact h

/-- **A pointer run inside a live pointer run** (kind 26, `qcov`): at each cell of the run `(c, r3, J, X)` the cells at
the offsets `[0, Z)` past its word written at `q`. -/
theorem qcov_ptr (h0 : B0 T) (hG : GoodAt T S q) {x : ℕ} (h : defItem T x 26 q (fld x 89 1048576)
    (fld x 25 18446744073709551616) = true) :
    S.Hd (.ptrRun ⟨dec T (fld x 25 18446744073709551616), fld x 129 1048576, dec T (fld x 169 18446744073709551616),
      dec T (fld x 233 18446744073709551616)⟩ (List.range (fld x 369 1048576))) q := by
  have h := def_qcov h
  simp only [dQcov, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hr1, hlv⟩, hk⟩, hc⟩ := h
  have hQ := hG.Q _ (blt_t hr1) hlv
  have hs := cov_sub h0 hG hc
  intro a ha y hy
  exact hQ a (hs a ha) y (ptrSet_mono (fun o ho ↦ List.mem_range.mpr
    (lt_of_lt_of_le (List.mem_range.mp ho) (ble_t hk))) hy)

/-! ## Rows a statement defines -/

/-- A power of `g` cancels. -/
theorem gpow_cancel {a b : E} {n : ℕ} (h : a * ofK (addressOfIndex n) = b * ofK (addressOfIndex n)) : a = b :=
  mul_right_cancel₀ (fun h0 ↦ gpow_ne_zero n (ofK_injective (h0.trans ofK_zero.symm))) h

/-- What a defining item says of the `E` row `r1`: below the count, of scope `X`, its fact holding. -/
def EDef (T : Tabs) (S : Sem) (x r1 : ℕ) : Prop :=
  r1 < T.nE ∧ lane T.E (3 * r1 + 2) = fld x 233 18446744073709551616 ∧ ∀ W, (envOf T r1).Holds S.rd W S.σ

/-- **A product** (kind 8, `mul d a b`, `c = pk3 d a b`): `E[r1]` is `d`'s monomial where `d = a·b`. -/
theorem defE_mul (hp : prodsOk T = true) (hG : GoodAt T S q) {x r1 c : ℕ} (h : defItem T x 8 q r1 c = true)
    (hev : S.σ (V.n (c % 2097152)) = S.σ (V.n (c / 2097152 % 2097152)) * S.σ (V.n (c / 4398046511104))) :
    EDef T S x r1 := by
  unfold defItem dLoad dMul dCopy dConst dFact dBase dDiv dHint dRun dRet dRdef dFac dAdd dSum dJoin dSrc at h
  simp only [natSeq_eq, show Nat.beq 8 7 = false from rfl, show Nat.beq 8 8 = true from rfl, Bool.cond_false,
    Bool.cond_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨blt_t h1, beq_t h2, fun W ↦ HFact.env_of_valW ?_⟩
  rw [beq_t h3, valW_isM hp h6 (by simpa [nmod, nadd] using beq_t h7), pow_one, ← hG.env h4, ← hG.env h5]
  exact hev

/-- **A copy** (kind 9, `c = pk2 d s`): `E[r1]` is `d`'s monomial where `d = s`. -/
theorem defE_copy (hG : GoodAt T S q) {x r1 c : ℕ} (h : defItem T x 9 q r1 c = true)
    (hev : S.σ (V.n (c % 2097152)) = S.σ (V.n (c / 2097152))) : EDef T S x r1 := by
  unfold defItem dLoad dMul dCopy dConst dFact dBase dDiv dHint dRun dRet dRdef dFac dAdd dSum dJoin dSrc at h
  simp only [natSeq_eq, show Nat.beq 9 7 = false from rfl, show Nat.beq 9 8 = false from rfl,
    show Nat.beq 9 9 = true from rfl, Bool.cond_false, Bool.cond_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨blt_t h1, beq_t h2, fun W ↦ HFact.env_of_valW ?_⟩
  rw [beq_t h3, beq_t h5, ← hG.env h4]
  exact hev

/-- **A constant** (kind 10, `const J (g^c)`): `E[r1]` is `J`'s monomial `g^c`. -/
theorem defE_const (h0 : B0 T) {x r1 c : ℕ} (h : defItem T x 10 q r1 c = true)
    (hev : S.σ (V.n (fld x 169 18446744073709551616)) = ofK (addressOfIndex c)) : EDef T S x r1 := by
  unfold defItem dLoad dMul dCopy dConst dFact dBase dDiv dHint dRun dRet dRdef dFac dAdd dSum dJoin dSrc at h
  simp only [natSeq_eq, show Nat.beq 10 7 = false from rfl, show Nat.beq 10 8 = false from rfl,
    show Nat.beq 10 9 = false from rfl, show Nat.beq 10 10 = true from rfl, Bool.cond_false, Bool.cond_true,
    Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨blt_t h1, beq_t h2, fun W ↦ ?_⟩
  unfold envOf
  rw [beq_t h4, beq_t h5, dec_const h0 (blt_t h3)]
  exact HFact.env_const hev

/-- **A base** (kind 13): `E[r1]`'s cell is its value's base, of scope `FULL`, its fact holding everywhere. -/
theorem defE_base {x r1 c : ℕ} (h : defItem T x 13 q r1 c = true) :
    r1 < T.nE ∧ lane T.E (3 * r1 + 2) = FULL ∧ ∀ rd W σ, (envOf T r1).Holds rd W σ := by
  unfold defItem dLoad dMul dCopy dConst dFact dBase dDiv dHint dRun dRet dRdef dFac dAdd dSum dJoin dSrc at h
  simp only [natSeq_eq, show Nat.beq 13 7 = false from rfl, show Nat.beq 13 8 = false from rfl,
    show Nat.beq 13 9 = false from rfl, show Nat.beq 13 10 = false from rfl, show Nat.beq 13 11 = false from rfl,
    show Nat.beq 13 13 = true from rfl, Bool.cond_false, Bool.cond_true, Bool.and_eq_true] at h
  refine ⟨blt_t h.1.1, beq_t h.2, fun rd W σ ↦ ?_⟩
  unfold envOf
  rw [dec_isBase h.1.2, show (⟨[(lane T.E (3 * r1), 1)], 0⟩ : CCell) = baseC (lane T.E (3 * r1)) from rfl]
  exact HFact.env_base _

/-- **A quotient** (kind 14, `mul d q b` or `mul d b q`, `c = pk3 q d b`, `b` a constant): `E[r1]` is `q`'s
monomial, `d`'s divided by `b`. -/
theorem defE_div (h0 : B0 T) (hG : GoodAt T S q) {x r1 c : ℕ} (h : defItem T x 14 q r1 c = true)
    (hev : S.σ (V.n (c / 2097152 % 2097152)) = S.σ (V.n (c % 2097152)) * S.σ (V.n (c / 4398046511104))) :
    EDef T S x r1 := by
  unfold defItem dLoad dMul dCopy dConst dFact dBase dDiv dHint dRun dRet dRdef dFac dAdd dSum dJoin dSrc at h
  simp only [natSeq_eq, show Nat.beq 14 7 = false from rfl, show Nat.beq 14 8 = false from rfl,
    show Nat.beq 14 9 = false from rfl, show Nat.beq 14 10 = false from rfl, show Nat.beq 14 11 = false from rfl,
    show Nat.beq 14 13 = false from rfl, show Nat.beq 14 14 = true from rfl, Bool.cond_false, Bool.cond_true,
    Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨blt_t h1, beq_t h2, fun W ↦ HFact.env_of_valW ?_⟩
  have hb := hG.env h5
  rw [dec_const h0 (blt_t h6), valW_const] at hb
  have hd := hG.env h4
  rw [dec_plus h7, valW_shift] at hd
  rw [beq_t h3]
  refine gpow_cancel (n := lane T.E (3 * fld x 129 1048576 + 1)) ?_
  rw [← hd, ← hb]
  exact hev.symm

/-- **A load's cell** (kind 7, a pointer's, `lv = 0`): the pointer's cell plus `r3`; `W[r4]`, if one, that cell
of scope `X`. -/
theorem defW_load (hG : GoodAt T S q) {x r1 c : ℕ} (h : defItem T x 7 q r1 c = true) (hlv : fld x 297 16 = 0) :
    (dec T c).addr S.σ = cellAt S.σ (V.n (fld x 109 1048576)) (fld x 129 1048576) ∧
      (fld x 149 1048576 ≠ 1048575 → fld x 149 1048576 < T.nW ∧ lane T.W (3 * fld x 149 1048576) = c ∧
        lane T.W (3 * fld x 149 1048576 + 1) = fld x 233 18446744073709551616 ∧
        lane T.W (3 * fld x 149 1048576 + 2) = fld x 305 18446744073709551616) := by
  unfold defItem dLoad at h
  simp only [natSeq_eq, show Nat.beq 7 7 = true from rfl, Bool.cond_true, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hc, hw⟩ := h
  rw [hlv, show Nat.beq 0 1 = false from rfl, show Nat.beq 0 2 = false from rfl, Bool.cond_false,
    Bool.false_or] at hc
  refine ⟨ptrIs_addr hG.E hc, fun hn ↦ ?_⟩
  rcases hw with hw | hw
  · exact absurd (beq_t hw) hn
  · exact ⟨blt_t hw.1.1.1, beq_t hw.1.1.2, beq_t hw.1.2, beq_t hw.2⟩

/-- **The rows live at `q`, each holding there, and the preconditions' rows.** -/
theorem goodAt_of (h : ∀ i ≤ 6, ∀ r < cnt T i, live (scOf T i r) q = true → S.Hd (rowF T i r) q)
    (hP : ∀ k < T.nP, S.Hd (.w (dec T (lane T.P k))) q) : GoodAt T S q where
  W r h1 h2 := h 0 (by omega) r h1 h2
  R r h1 h2 := h 1 (by omega) r h1 h2
  F r h1 h2 := h 2 (by omega) r h1 h2
  E r h1 h2 := h 3 (by omega) r h1 h2
  A r h1 h2 := h 4 (by omega) r h1 h2
  PF r h1 h2 := h 5 (by omega) r h1 h2
  Q r h1 h2 := h 6 (by omega) r h1 h2
  P := hP

/-- **A heap hint's run** (kind 15, `hint` writing `len = J` words from `ptr·g^r3`): `R[r1]` is the run of its
cells, of scope `X`. -/
theorem defR_hint (h0 : B0 T) (hG : GoodAt T S q) {x r1 c : ℕ} (h : defItem T x 15 q r1 c = true) :
    r1 < T.nR ∧ lane T.R (5 * r1 + 4) = fld x 233 18446744073709551616 ∧
      ∀ W : K → Prop, (∀ k < fld x 169 18446744073709551616, W (cellAt S.σ (V.n c) (fld x 129 1048576 + k))) →
        (HFact.run (runOf T r1)).Holds S.rd W S.σ := by
  unfold defItem dLoad dMul dCopy dConst dFact dBase dDiv dHint dRun dRet dRdef dFac dAdd dSum dJoin dSrc at h
  simp only [natSeq_eq, show Nat.beq 15 7 = false from rfl, show Nat.beq 15 8 = false from rfl,
    show Nat.beq 15 9 = false from rfl, show Nat.beq 15 10 = false from rfl, show Nat.beq 15 11 = false from rfl,
    show Nat.beq 15 13 = false from rfl, show Nat.beq 15 14 = false from rfl, show Nat.beq 15 15 = true from rfl,
    Bool.cond_false, Bool.cond_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨h5, h6⟩⟩, h7⟩ := h
  refine ⟨blt_t h1, beq_t h7, fun W hW y hy ↦ ?_⟩
  obtain ⟨ylo, yhi, j, hl, hh, hj1, hj2, rfl⟩ := hy
  simp only [runOf] at hl hh ⊢
  rw [beq_t h4, dec_const h0 (by norm_num), rep_const (by unfold capE; norm_num), Option.some.injEq] at hl
  rw [beq_t h6, dec_const h0 (blt_t h5), rep_const (by have := blt_t h5; unfold capE; omega),
    Option.some.injEq] at hh
  have hb := ptrIs_valW hG.E h2
  rw [beq_t h3, hb]
  have := hW j (by omega)
  rw [cellAt] at this
  convert this using 1
  rw [one_mul, mul_assoc, ← ofK_mul, addressOfIndex, addressOfIndex, ← pow_add, ← addressOfIndex, limb0_mul_ofK]
  rfl

end

end LeanVM.Guest.CoreMode.HLoc
