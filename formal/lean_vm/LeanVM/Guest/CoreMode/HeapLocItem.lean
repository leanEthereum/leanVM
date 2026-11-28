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
  `(c, r3, J, X)` written; kind 26, `qcov_ptr`, the pointer run, its offsets within `Q[r1]`'s or `QR[r1]`'s.

Some of the checker's tests add or subtract one on a cell (kind 5's lower bound `J + 1`, kind 6's `R.lo + 1`,
`Q.hi - 1`, `R.hi + 1`): the checker asks that the offset does not carry into the id (`NC`).
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Local
open LeanVM.Guest.Exec (natSeq natSeq_eq)

@[expose] public noncomputable section

/-- A fact under the guard `G`: itself (`0`), or where value `G - 1` is nonzero. -/
def guardF : ℕ → HFact → HFact
  | 0, f => f
  | v + 1, f => .imp (.nonzero v) f

/-- The fact of `F` row `r`, by its lane `t`: `a`'s exponent below `b`'s (`t` even) or `a`'s exponent (`t` odd), under
the guard `t / 2`. -/
def factOf (T : Tabs) (r : ℕ) : HFact :=
  guardF (lane T.F (4 * r + 3) / 2)
    (if lane T.F (4 * r + 3) % 2 = 0 then .lt (dec T (lane T.F (4 * r))) (dec T (lane T.F (4 * r + 1)))
    else .ex (dec T (lane T.F (4 * r))))

/-- The fact of `E` row `r`. -/
def envOf (T : Tabs) (r : ℕ) : HFact := .env (lane T.E (3 * r)) (dec T (lane T.E (3 * r + 1)))

/-- The fact of `A` row `r`, `pk3 d a b`: `d`'s word is `a`'s plus `b`'s. -/
def sumOf (T : Tabs) (r : ℕ) : HFact :=
  .sum (lane T.A (2 * r) % 2097152) (baseC (lane T.A (2 * r) / 2097152 % 2097152))
    (baseC (lane T.A (2 * r) / 4398046511104))

/-- The fact of `EQ` row `r`: the words of its cells `a` and `b` are one. -/
def eqOf (T : Tabs) (r : ℕ) : HFact := .eq (dec T (lane T.EQ (3 * r))) (dec T (lane T.EQ (3 * r + 1)))

/-- The row count of table `i`: `0` `W`, `1` `R`, `2` `F`, `3` `E`, `4` `A`, `5` `PF`, `6` `Q`, else `EQ`. -/
def cnt (T : Tabs) : ℕ → ℕ
  | 0 => T.nW
  | 1 => T.nR
  | 2 => T.nF
  | 3 => T.nE
  | 4 => T.nA
  | 5 => T.nPF
  | 6 => T.nQ
  | _ => T.nEQ

/-- The scope lane of row `r` of table `i`. -/
def scOf (T : Tabs) : ℕ → ℕ → ℕ
  | 0, r => lane T.W (3 * r + 1)
  | 1, r => lane T.R (5 * r + 4)
  | 2, r => lane T.F (4 * r + 2)
  | 3, r => lane T.E (3 * r + 2)
  | 4, r => lane T.A (2 * r + 1)
  | 5, r => lane T.PF (3 * r + 2)
  | 6, r => lane T.Q (6 * r + 5)
  | _, r => lane T.EQ (3 * r + 2)

/-- The fact of row `r` of table `i`. -/
def rowF (T : Tabs) : ℕ → ℕ → HFact
  | 0, r => .wv (dec T (lane T.W (3 * r))) (lane T.W (3 * r + 2))
  | 1, r => .run (runOf T r)
  | 2, r => factOf T r
  | 3, r => envOf T r
  | 4, r => sumOf T r
  | 5, r => pfOf T r
  | 6, r => qOf T r
  | _, r => eqOf T r

/-- **The `E` rows live at `q` hold there.** -/
def GoodE (T : Tabs) (S : Sem) (q : ℕ) : Prop := ∀ r < T.nE, live (lane T.E (3 * r + 2)) q = true → S.Hd (envOf T r) q

/-- **The rows live at `q` hold there**, the preconditions' rows, the entry pointer runs' ranges. -/
structure GoodAt (T : Tabs) (S : Sem) (q : ℕ) : Prop where
  W : ∀ r < T.nW, live (lane T.W (3 * r + 1)) q = true → S.Hd (.wv (dec T (lane T.W (3 * r))) (lane T.W (3 * r + 2))) q
  R : ∀ r < T.nR, live (lane T.R (5 * r + 4)) q = true → S.Hd (.run (runOf T r)) q
  F : ∀ r < T.nF, live (lane T.F (4 * r + 2)) q = true → S.Hd (factOf T r) q
  E : GoodE T S q
  A : ∀ r < T.nA, live (lane T.A (2 * r + 1)) q = true → S.Hd (sumOf T r) q
  PF : ∀ r < T.nPF, live (lane T.PF (3 * r + 2)) q = true → S.Hd (pfOf T r) q
  Q : ∀ r < T.nQ, live (lane T.Q (6 * r + 5)) q = true → S.Hd (qOf T r) q
  EQ : ∀ r < T.nEQ, live (lane T.EQ (3 * r + 2)) q = true → S.Hd (eqOf T r) q
  P : ∀ k < T.nP, S.Hd (.w (dec T (lane T.P k))) q
  QR : ∀ r < T.nQR, S.Hd (qrngOf T r) q

/-- **An item's guard holds** (`Y`, `guardOk`): `0`, or `v + 1` where value `v` is nonzero. -/
def Gd (S : Sem) (G : ℕ) : Prop := ∀ v, G = v + 1 → S.σ (V.n v) ≠ 0

theorem gd_zero (S : Sem) : Gd S 0 := fun _ h ↦ absurd h (by omega)

/-- A conditional call's guard holds where the call is entered. -/
theorem gd_guardOf {S : Sem} {cv : V} (h : ¬S.σ cv = 0) : Gd S (guardOf cv) := by
  intro v hv
  unfold guardOf at hv
  split at hv
  · rename_i n hn
    obtain rfl : n = v := by omega
    rw [vnum_eq hn] at h
    exact h
  · omega

/-- The kinds that carry a guard (`guardOk`). -/
def GdK (k : ℕ) : Prop := k = 3 ∨ k = 5 ∨ k = 6 ∨ k = 11 ∨ k = 18 ∨ k = 26 ∨ k = 31

/-- **An item's guard holds**, if its kind `k` carries one. -/
def GdX (S : Sem) (k x : ℕ) : Prop := GdK k → Gd S (fld x 305 18446744073709551616)

/-- An item the walk accepts at a site of guard `gq` (`guardOk`), where that guard holds. -/
theorem gdX_of {S : Sem} {gq x : ℕ} (h : guardOk gq x = true) (hg : Gd S gq) : GdX S (x % 32) x := by
  intro hk
  have hk' : (Nat.beq (x % 32) 3 || Nat.beq (x % 32) 5 || Nat.beq (x % 32) 6 || Nat.beq (x % 32) 11 ||
      Nat.beq (x % 32) 18 || Nat.beq (x % 32) 26 || Nat.beq (x % 32) 31) = true := by
    unfold GdK at hk; rcases hk with hk | hk | hk | hk | hk | hk | hk <;> simp [hk]
  simp only [guardOk, natSeq_eq, nmod, hk', Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
  rcases h with h | h
  · rw [beq_t h]; exact gd_zero S
  · rw [beq_t h]; exact hg

/-- A guarded fact holds where its guard does. -/
theorem guardF_of {rd : Reader} {W : K → Prop} {σ : Val} {G : ℕ} {f : HFact}
    (hg : ∀ v, G = v + 1 → σ (V.n v) ≠ 0) (h : (guardF G f).Holds rd W σ) : f.Holds rd W σ := by
  cases G with
  | zero => exact h
  | succ v => exact h (hg v rfl)

/-- A guarded fact from the fact where its guard holds. -/
theorem guardF_intro {rd : Reader} {W : K → Prop} {σ : Val} {G : ℕ} {f : HFact}
    (h : (∀ v, G = v + 1 → σ (V.n v) ≠ 0) → f.Holds rd W σ) : (guardF G f).Holds rd W σ := by
  cases G with
  | zero => exact h fun _ e ↦ absurd e (by omega)
  | succ v => exact fun hv ↦ h fun _ e ↦ by cases e; exact hv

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

theorem ltF_spec {G f p : ℕ} (h : ltF T G f p = true) :
    f < T.nF ∧ (lane T.F (4 * f + 3) = 0 ∨ 0 < G ∧ lane T.F (4 * f + 3) = 2 * G) ∧
      live (lane T.F (4 * f + 2)) p = true := by
  simp only [ltF, natSeq_eq, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨blt_t h1, h2.imp beq_t fun h ↦ ⟨blt_t h.1, beq_t h.2⟩, h3⟩

theorem isF_spec {G f p a b : ℕ} (h : isF T G f p a b = true) :
    ltF T G f p = true ∧ lane T.F (4 * f) = a ∧ lane T.F (4 * f + 1) = b := by
  simp only [isF, Bool.and_eq_true] at h
  exact ⟨h.1.1, beq_t h.1.2, beq_t h.2⟩

/-- An `E` row live at `q`: its value's word is its cell's. -/
theorem GoodE.env (hE : GoodE T S q) {r v : ℕ} (h : isE T r q v = true) :
    vw S.σ v = (dec T (lane T.E (3 * r + 1))).valW (vw S.σ) := by
  obtain ⟨h1, h2, h3⟩ := isE_spec h
  have := HFact.env_valW (hE r h1 h3)
  rwa [h2] at this

theorem GoodAt.env (hG : GoodAt T S q) {r v : ℕ} (h : isE T r q v = true) :
    vw S.σ v = (dec T (lane T.E (3 * r + 1))).valW (vw S.σ) := hG.E.env h

/-- **An equation row live at `q`** (`isEq`): the words of its cells `a` and `b` are one. -/
theorem GoodAt.eq (hG : GoodAt T S q) {r a b : ℕ} (h : isEq T r q a b = true) :
    (dec T a).valW (vw S.σ) = (dec T b).valW (vw S.σ) := by
  simp only [isEq, natSeq_eq, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨hr, hl⟩, h⟩ := h
  have he : (dec T (lane T.EQ (3 * r))).valW (vw S.σ) = (dec T (lane T.EQ (3 * r + 1))).valW (vw S.σ) :=
    hG.EQ r (blt_t hr) hl
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← beq_t h1, ← beq_t h2]; exact he
  · rw [← beq_t h1, ← beq_t h2]; exact he.symm

/-- **An order row live at `q`** (`ltF`), under a guard that holds. -/
theorem GoodAt.ltF (hG : GoodAt T S q) {G f : ℕ} (h : ltF T G f q = true) (hg : Gd S G) :
    LtF (vw S.σ) (dec T (lane T.F (4 * f))) (dec T (lane T.F (4 * f + 1))) := by
  obtain ⟨h1, ht, h3⟩ := ltF_spec h
  have hF := hG.F f h1 h3
  unfold factOf at hF
  rcases ht with ht | ⟨-, ht⟩ <;> rw [ht] at hF
  · exact hF
  · simp only [Nat.mul_div_cancel_left _ (show 0 < 2 by omega), Nat.mul_mod_right, ↓reduceIte] at hF
    exact guardF_of hg hF

/-- An order row live at `q`, of sides `a`, `b`, under a guard that holds. -/
theorem GoodAt.lt (hG : GoodAt T S q) {G f a b : ℕ} (h : isF T G f q a b = true) (hg : Gd S G) :
    LtF (vw S.σ) (dec T a) (dec T b) := by
  obtain ⟨h1, h2, h3⟩ := isF_spec h
  rw [← h2, ← h3]
  exact hG.ltF h1 hg

/-- **A cell whose word has an exponent** (`hasExp`): a constant, or a side of a live fact row under a guard that
holds. -/
theorem GoodAt.exp (h0 : B0 T) (hG : GoodAt T S q) {G r m : ℕ} (h : hasExp T G q r m = true) (hg : Gd S G) :
    ∃ y, rep ((dec T m).valW (vw S.σ)) = some y := by
  simp only [hasExp, natSeq_eq, nmod, ndiv, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with hm | ⟨⟨⟨hr, hl⟩, ht⟩, hs⟩
  · have hm := blt_t hm
    rw [dec_const h0 hm]
    exact ⟨m, rep_const (by unfold capE; omega)⟩
  have hF := hG.F r (blt_t hr) hl
  unfold factOf at hF
  have hF := guardF_of (fun v e ↦ by
    rcases ht with ht | ⟨hG0, ht⟩
    · rw [beq_t ht] at e; omega
    · rw [beq_t ht] at e; exact hg v e) hF
  rcases hs with hs | ⟨he, hs⟩
  · rw [← beq_t hs]
    split at hF
    · obtain ⟨ya, -, ha, -, -⟩ := hF; exact ⟨ya, ha⟩
    · exact hF
  · simp only [beq_t he, ↓reduceIte] at hF
    rw [← beq_t hs]
    obtain ⟨-, yb, -, hb, -⟩ := hF
    exact ⟨yb, hb⟩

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

/-- **A run bound's side** (`sideO`): the constant `v`, or the cell of a live row of the value `v` plus `o`. -/
theorem sideO_valW (h0 : B0 T) (hG : GoodE T S q) {r v o f : ℕ} (h : sideO T q r v o f = true) :
    (r = 1048575 ∧ v < 4294967296 ∧ dec T f = ⟨[], v⟩) ∨
      (r ≠ 1048575 ∧ (dec T f).valW (vw S.σ) = vw S.σ v * ofK (addressOfIndex o)) := by
  unfold sideO at h
  cases hr : Nat.beq r 1048575
  · rw [hr] at h
    simp only [Bool.cond_false, Bool.and_eq_true] at h
    refine .inr ⟨fun e ↦ by rw [e] at hr; exact absurd hr (by decide), ?_⟩
    rw [dec_plus h.2, valW_shift, ← hG.env h.1]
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
    (hk : k = 2 ∨ k = 3 ∨ k = 5) (hg : GdX S k x)
    (h : cond (Nat.beq k 2) (Nat.blt rlo 4294967296 && Nat.blt rhi 4294967296 && inRun c rb rS rlo rhi)
      (cond (Nat.beq k 3)
        (ltF T (fld x 305 18446744073709551616) r2 q && Nat.blt rlo 4294967296 &&
          Nat.blt (lane T.F (4 * r2)) 4294967296 && Nat.beq (lane T.F (4 * r2 + 1)) rhi &&
          cond (Nat.beq (fld x 297 16) 0) (inRun c rb rS rlo (Nat.add (lane T.F (4 * r2)) 1))
            (Nat.beq (fld x 297 16) 1 && Nat.ble 1 (fld x 169 18446744073709551616) &&
              Nat.ble (Nat.add (Nat.sub (fld x 169 18446744073709551616) 1) rlo) (lane T.F (4 * r2)) &&
              isM T (fld x 129 1048576) c rb rhi rS &&
              Nat.beq (Nat.add (Nat.mod c 4294967296) (Nat.mul rS (fld x 169 18446744073709551616)))
                (Nat.add (Nat.mod rb 4294967296) (Nat.mul rS (Nat.mod rhi 4294967296)))))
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
    obtain ⟨⟨⟨⟨hl, hlo⟩, hfa⟩, hb⟩, hin⟩ := h
    have hlo := blt_t hlo; have hfa := blt_t hfa
    have hF := hG.ltF hl (hg (.inl rfl))
    rw [beq_t hb, dec_const h0 hfa] at hF
    rcases cond_t hin with ⟨-, hin⟩ | ⟨-, hin⟩
    · obtain ⟨-, j, hj1, hj2, hc⟩ := dec_inRun (T := T) hin
      exact HFact.w_of_runFact hR (by simp [R, dec_const h0 hlo]) (k := lane T.F (4 * r2))
        (by unfold capE; omega) hF (by simp [R, dec_const h0 hlo]; exact hj1) (by simp at hj2; omega) hc
    · simp only [Bool.and_eq_true] at hin
      obtain ⟨⟨⟨⟨-, hk1⟩, hk⟩, hM⟩, ho⟩ := hin
      have hk1 := ble_t hk1; have hk := ble_t hk
      obtain ⟨ya, yb, ha, hb', hab⟩ := hF
      rw [rep_const (by unfold capE; omega), Option.some.injEq] at ha
      subst ha
      simp only [nadd, nsub] at hk
      have e := valW_isM_back hp hM (by simpa [nadd, nmul, nmod] using beq_t ho) (vw S.σ)
      refine HFact.w_of_runIdx hR (j := yb - fld x 169 18446744073709551616) (rep_nil' (by simp [R, dec_const h0 hlo])
        (by simp [R, dec_const h0 hlo]; unfold capE; omega)) hb' (by simp [R, dec_const h0 hlo]; omega) (by omega)
        (gpow_cancel (n := rS * fld x 169 18446744073709551616) ?_)
      rw [e, (rep_spec hb').2, mul_assoc, ← ofK_mul, ← ofK_pow, addressOfIndex, addressOfIndex, addressOfIndex,
        ← pow_add, ← pow_mul, ← mul_add, Nat.sub_add_cancel (by omega), mul_comm yb]
  · simp only [show Nat.beq 5 2 = false from rfl, show Nat.beq 5 3 = false from rfl,
      show Nat.beq 5 4 = false from rfl, Bool.cond_false] at h
    unfold runItem at h
    simp only [natSeq_eq, show Nat.beq 5 5 = true from rfl, Bool.cond_true, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨⟨hM, ho⟩, hF⟩, hlo⟩ := h
    have ho := beq_t ho
    refine HFact.w_of_idx (J := dec T (fld x 169 18446744073709551616)) hR ?_ ?_ ?_
    · rw [valW_isM hp hM (by simpa [nmod, nadd, nmul] using ho), valW_mul, valW_pow]
    · exact hG.lt hF (hg (.inr (.inl rfl)))
    · rcases hlo with (hl | hl) | hl
      · left
        show (dec T rlo).bases = [] ∧ (dec T rlo).off = 0
        rw [beq_t hl, dec_const h0 (by norm_num)]
        exact ⟨rfl, rfl⟩
      · right; left; show (dec T rlo).valW _ = _; rw [beq_t hl]
      · right; right
        have := hG.lt hl.2 (hg (.inr (.inl rfl)))
        rw [nadd, dec_succ (nc_of hl.1)] at this
        exact this

/-- The run of row `r` of `Q` (`b`) or `R`. -/
def rowRun (T : Tabs) (b : Bool) (r : ℕ) : PRun := cond b (qrOf T r) (runOf T r)

/-- **A cell of a run row** (kinds 2, 3, 5, `hv ≠ 2`): row `r1` of `Q` (`hv = 1`) or `R`, below its count and live
at `q`, has the cell `c`. -/
theorem witItem_run (h0 : B0 T) (hp : prodsOk T = true) (hG : GoodAt T S q) {x k r1 c : ℕ}
    (hk : k = 2 ∨ k = 3 ∨ k = 5) (hv : fld x 301 16 ≠ 2) (hg : GdX S k x) (h : witItem T x k q r1 c = true) :
    r1 < cond (Nat.beq (fld x 301 16) 1) T.nQ T.nR ∧
      live (cond (Nat.beq (fld x 301 16) 1) (lane T.Q (6 * r1 + 5)) (lane T.R (5 * r1 + 4))) q = true ∧
      RunSet (vw S.σ) (rowRun T (Nat.beq (fld x 301 16) 1) r1).base (rowRun T (Nat.beq (fld x 301 16) 1) r1).stride
        (rowRun T (Nat.beq (fld x 301 16) 1) r1).lo (rowRun T (Nat.beq (fld x 301 16) 1) r1).hi
        ((dec T c).addr S.σ) := by
  have h0' : Nat.beq k 0 = false := by rcases hk with rfl | rfl | rfl <;> rfl
  have h1' : Nat.beq k 1 = false := by rcases hk with rfl | rfl | rfl <;> rfl
  have h6' : Nat.beq k 6 = false := by rcases hk with rfl | rfl | rfl <;> rfl
  unfold witItem at h
  simp only [h0', h1', h6', beq_ne hv, Bool.and_false, Bool.cond_false, natSeq_eq, bseq, Bool.not_false,
    Bool.and_true] at h
  cases hb : Nat.beq (fld x 301 16) 1 <;> rw [hb] at h <;>
    simp only [Bool.cond_true, Bool.cond_false, runLane, Bool.and_eq_true] at h <;> obtain ⟨⟨hr, hl⟩, h⟩ := h <;>
    exact ⟨blt_t hr, hl, runIn h0 hp hG hk hg h⟩

/-- **A cell of a run witnessed next** (kind 3, `hv = 2`, `derItem`): a cell of the run `(X, r4, Z, F[r2].b)`, its
membership kind 3's (`runIn`), its lower bound `Z` at most `F[r2].a`, below `2^32`. -/
theorem der_in (h0 : B0 T) (hp : prodsOk T = true) (hG : GoodAt T S q) {x r1 c : ℕ} (hv : fld x 301 16 = 2)
    (hg : GdX S 3 x) (h : witItem T x 3 q r1 c = true) :
    RunSet (vw S.σ) (dec T (fld x 233 18446744073709551616)) (fld x 149 1048576) (dec T (fld x 369 1048576))
      (dec T (lane T.F (4 * fld x 109 1048576 + 1))) ((dec T c).addr S.σ) := by
  unfold witItem at h
  simp only [natSeq_eq, show Nat.beq 3 0 = false from rfl, show Nat.beq 3 1 = false from rfl,
    show Nat.beq 3 3 = true from rfl, hv, show Nat.beq 2 2 = true from rfl, Bool.and_self, Bool.cond_false,
    Bool.cond_true, derItem, Bool.and_eq_true] at h
  obtain ⟨⟨hl, hfa⟩, hin⟩ := h
  have hlo : fld x 369 1048576 < 4294967296 := by
    have := blt_t hfa
    rcases cond_t hin with ⟨-, hin⟩ | ⟨-, hin⟩
    · simp only [inRun, natSeq_eq, Bool.and_eq_true] at hin
      have := ble_t hin.1.2; have := blt_t hin.2; simp only [nadd] at *; omega
    · simp only [Bool.and_eq_true] at hin
      have := ble_t hin.1.1.2; simp only [nadd, nsub] at *; omega
  refine runIn h0 hp hG (k := 3) (r2 := fld x 109 1048576) (rb := fld x 233 18446744073709551616)
    (rS := fld x 149 1048576) (rlo := fld x 369 1048576) (.inr (.inl rfl)) hg ?_
  simp only [show Nat.beq 3 2 = false from rfl, show Nat.beq 3 3 = true from rfl, Bool.cond_false, Bool.cond_true,
    Bool.and_eq_true]
  exact ⟨⟨⟨⟨hl, Nat.blt_eq.mpr hlo⟩, hfa⟩, Nat.beq_refl _⟩, hin⟩

/-- **A witness** (kinds 0, 1, 2, 3, 5, `hv = 0`): the cell `c` written at `q`. -/
theorem witItem_w (h0 : B0 T) (hp : prodsOk T = true) (hG : GoodAt T S q) {x k r1 c : ℕ} (hk : k < 6)
    (hk4 : k ≠ 4) (hg : GdX S k x) (hv : fld x 301 16 = 0) (h : witItem T x k q r1 c = true) :
    S.Hd (.w (dec T c)) q := by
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
  · obtain ⟨hr, hl, hin⟩ := witItem_run h0 hp hG hk' (by omega) hg h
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
    (hg : Gd S (fld x 305 18446744073709551616)) (h : runItem T x 6 q r2 c rb rS rlo rhi = true) :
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
      refine loLe_succ (by rw [beq_t hJ, nadd, dec_succ hl]) (hG.lt hF hg)
  · rcases cond_t hhi with ⟨e, hhi⟩ | ⟨e0, hhi⟩
    · exact hiLe_eq (by rw [beq_t hhi])
    rcases cond_t hhi with ⟨e, hhi⟩ | ⟨e1, hhi⟩
    · simp only [Bool.and_eq_true] at hhi
      have h1 := blt_t hhi.1; have h2 := ble_t hhi.2
      exact hiLe_const (by simp [dec_const h0 (lt_of_le_of_lt h2 h1)]) (by simp [dec_const h0 h1])
        (by simp [dec_const h0 h1, dec_const h0 (lt_of_le_of_lt h2 h1)]; exact h2)
        (by simp [dec_const h0 h1]; unfold capE; omega)
    rcases cond_t hhi with ⟨e, hhi⟩ | ⟨e2, hhi⟩
    · exact hiLe_lt (hG.lt hhi hg)
    rcases cond_t hhi with ⟨e, hhi⟩ | ⟨e3, hhi⟩
    · simp only [Bool.and_eq_true] at hhi
      have hb := ble_t hhi.1
      simp only [nmod] at hb
      exact hiLe_pred (P := dec T (fld x 233 18446744073709551616 - 1)) (by rw [dec_pred hb]) (hG.lt hhi.2 hg)
    rcases cond_t hhi with ⟨e, hhi⟩ | ⟨e4, hhi⟩
    · simp only [Bool.and_eq_true] at hhi
      have hn := nc_of hhi.1
      have := hG.lt hhi.2 hg
      rw [nadd, dec_succ hn] at this
      exact hiLe_next this
    · simp only [Bool.and_eq_true] at hhi
      obtain ⟨⟨⟨⟨⟨-, hl⟩, hq⟩, hfa⟩, hle⟩, hb⟩ := hhi
      have hq := blt_t hq; have hfa := blt_t hfa; have hle := ble_t hle
      have hF := hG.ltF hl hg
      rw [beq_t hb, dec_const h0 hfa] at hF
      exact hiLe_constFact (by simp [dec_const h0 hq]) (by simp [dec_const h0 hq]; unfold capE; omega)
        (by unfold capE; omega) (by simp [dec_const h0 hq]; simp at hle; omega) hF

/-- **A run inside a written run** (kind 6, `cov`): the run `(c, r3, J, X)` written at `q`, inside `R[r1]`. -/
theorem cov_run (h0 : B0 T) (hG : GoodAt T S q) {x r1 c : ℕ} (hg : Gd S (fld x 305 18446744073709551616))
    (h : witItem T x 6 q r1 c = true) :
    S.Hd (.run ⟨dec T c, fld x 129 1048576, dec T (fld x 169 18446744073709551616),
      dec T (fld x 233 18446744073709551616)⟩) q := by
  unfold witItem at h
  simp only [natSeq_eq, show Nat.beq 6 0 = false from rfl, show Nat.beq 6 1 = false from rfl,
    show Nat.beq 6 4 = false from rfl, show Nat.beq 6 2 = false from rfl, show Nat.beq 6 3 = false from rfl,
    show Nat.beq 6 6 = true from rfl, bseq, Bool.not_true, Bool.and_false, Bool.false_and, Bool.cond_false, runLane,
    Bool.and_eq_true] at h
  obtain ⟨⟨hr1, hlv⟩, h⟩ := h
  exact HFact.run_of_subR (cov_sub h0 hG hg h) (hG.R r1 (blt_t hr1) hlv)

theorem def_qcov {x p r1 c : ℕ} (h : defItem T x 26 p r1 c = true) :
    dQcov T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq] at h; exact h

/-- **A pointer run inside a live pointer run** (kind 26, `qcov`): at each cell of the run `(c, r3, J, X)` the cells at
the offsets `[Vl, Z)` past its word written at `q`, within `Q[r1]`'s `[0, k)` or (`Vh = 1`) `QR[r1]`'s range. -/
theorem qcov_ptr (h0 : B0 T) (hG : GoodAt T S q) {x : ℕ} (hg : Gd S (fld x 305 18446744073709551616))
    (h : defItem T x 26 q (fld x 89 1048576) (fld x 25 18446744073709551616) = true) :
    S.Hd (.ptrRun ⟨dec T (fld x 25 18446744073709551616), fld x 129 1048576, dec T (fld x 169 18446744073709551616),
      dec T (fld x 233 18446744073709551616)⟩
      (List.range' (fld x 389 4294967296) (fld x 369 1048576 - fld x 389 4294967296))) q := by
  have h := def_qcov h
  simp only [dQcov, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hr1, hlv⟩, hk⟩, hc⟩ := h
  have hs := cov_sub h0 hG hg hc
  intro a ha y hy
  rcases cond_t hk with ⟨-, hk⟩ | ⟨-, hk⟩
  · simp only [Bool.and_eq_true] at hk
    obtain ⟨⟨hr, ha'⟩, hb'⟩ := hk
    refine hG.QR _ (blt_t hr) a (hs a ha) y (ptrSet_mono (fun o ho ↦ ?_) hy)
    have := List.mem_range'_1.mp ho
    exact List.mem_range'_1.mpr ⟨by have := ble_t ha'; omega, by have := ble_t hb'; omega⟩
  · exact hG.Q _ (blt_t hr1) hlv a (hs a ha) y (ptrSet_mono (fun o ho ↦ List.mem_range.mpr
      (by have := List.mem_range'_1.mp ho; have := ble_t hk; omega)) hy)

/-! ## Rows a statement defines -/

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
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩ := h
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
theorem defW_load (hE : GoodE T S q) {x r1 c : ℕ} (h : defItem T x 7 q r1 c = true) (hlv : fld x 297 16 = 0) :
    (dec T c).addr S.σ = cellAt S.σ (V.n (fld x 109 1048576)) (fld x 129 1048576) ∧
      (fld x 149 1048576 ≠ 1048575 → fld x 149 1048576 < T.nW ∧ lane T.W (3 * fld x 149 1048576) = c ∧
        lane T.W (3 * fld x 149 1048576 + 1) = fld x 233 18446744073709551616 ∧
        lane T.W (3 * fld x 149 1048576 + 2) = fld x 305 18446744073709551616) := by
  unfold defItem dLoad at h
  simp only [natSeq_eq, show Nat.beq 7 7 = true from rfl, Bool.cond_true, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨hc, hw⟩, -⟩, -⟩ := h
  rw [hlv, show Nat.beq 0 1 = false from rfl, show Nat.beq 0 2 = false from rfl, Bool.cond_false,
    Bool.false_or] at hc
  refine ⟨ptrIs_addr hE hc, fun hn ↦ ?_⟩
  rcases hw with hw | hw
  · exact absurd (beq_t hw) hn
  · exact ⟨blt_t hw.1.1.1, beq_t hw.1.1.2, beq_t hw.1.2, beq_t hw.2⟩

/-- **The rows live at `q`, each holding there, the preconditions' rows and the entry pointer runs' ranges.** -/
theorem goodAt_of (h : ∀ i ≤ 7, ∀ r < cnt T i, live (scOf T i r) q = true → S.Hd (rowF T i r) q)
    (hP : ∀ k < T.nP, S.Hd (.w (dec T (lane T.P k))) q) (hQR : ∀ r < T.nQR, S.Hd (qrngOf T r) q) :
    GoodAt T S q where
  W r h1 h2 := h 0 (by omega) r h1 h2
  R r h1 h2 := h 1 (by omega) r h1 h2
  F r h1 h2 := h 2 (by omega) r h1 h2
  E r h1 h2 := h 3 (by omega) r h1 h2
  A r h1 h2 := h 4 (by omega) r h1 h2
  PF r h1 h2 := h 5 (by omega) r h1 h2
  Q r h1 h2 := h 6 (by omega) r h1 h2
  EQ r h1 h2 := h 7 (by omega) r h1 h2
  P := hP
  QR := hQR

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


/-! ## Dead arms and sources by an arm's selector -/

/-- A constant cell's word has its exponent. -/
theorem rep_dec_const (h0 : B0 T) {c : ℕ} (hc : c < 4294967296) (w : ℕ → E) : rep ((dec T c).valW w) = some c := by
  rw [dec_const h0 hc, valW_const]
  exact rep_of (by unfold capE; omega)

/-- A kind 18 item of `lv` 6 or 7 passes `dDead`. -/
theorem def_dead {x p r1 c : ℕ} (h : defItem T x 18 p r1 c = true) (hlv : 6 ≤ fld x 297 16) :
    dDead T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq] at h
  have h' : (!Nat.ble 6 (fld x 297 16) || dDead T x p r1 c (fld x 109 1048576) (fld x 129 1048576)
    (fld x 233 18446744073709551616)) = true := h
  have hb : Nat.ble 6 (fld x 297 16) = true := Nat.ble_eq.mpr hlv
  rw [hb] at h'
  simpa using h'

/-- **What `dDead` checks**: the arm dead (`deadOk`), and a row of `W` or `R` of scope `X` at `lv = 7`. -/
theorem dDead_parts {x p r1 c r2 r3 X : ℕ} (h : dDead T x p r1 c r2 r3 X = true) :
    deadOk T p r2 r3 (fld x 149 1048576) = true ∧
      (fld x 297 16 = 7 → fld x 301 16 = 0 → r1 < T.nW ∧ lane T.W (3 * r1 + 1) = X) ∧
      (fld x 297 16 = 7 → fld x 301 16 = 1 → r1 < T.nR ∧ lane T.R (5 * r1 + 4) = X) := by
  unfold dDead at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  refine ⟨h.1, fun h7 h0 ↦ ?_, fun h7 h1 ↦ ?_⟩
  · rcases h.2 with h6 | ⟨-, h'⟩
    · rw [h7] at h6; cases h6
    · rw [h0, show Nat.beq 0 0 = true from rfl, Bool.cond_true] at h'
      simp only [Bool.and_eq_true] at h'
      exact ⟨blt_t h'.1, beq_t h'.2⟩
  · rcases h.2 with h6 | ⟨-, h'⟩
    · rw [h7] at h6; cases h6
    · rw [h1, show Nat.beq 1 0 = false from rfl, Bool.cond_false] at h'
      simp only [Bool.and_eq_true] at h'
      exact ⟨blt_t h'.1.2, beq_t h'.2⟩

/-- **A dead arm's rows contradict** where they are live (`deadOk`): its selector's word is `g^j` and its cell `m`'s,
`m`'s exponent below a constant at most `j`. -/
theorem dead_false (h0 : B0 T) (hG : GoodAt T S q) {r2 r3 r4 : ℕ} (h : deadOk T q r2 r3 r4 = true) : False := by
  simp only [deadOk, natSeq_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h4, hj⟩, h2⟩, hf⟩, hle⟩ := h
  have hj := blt_t hj
  have hle := ble_t hle
  have e4 := hG.env h4
  have e2 := hG.env h2
  obtain ⟨hF, ha, -⟩ := isF_spec hf
  obtain ⟨hr3, ht, hl⟩ := ltF_spec hF
  have hfa := hG.F _ hr3 hl
  have ht0 : lane T.F (4 * r3 + 3) = 0 := by omega
  simp only [Sem.Hd, factOf, ht0, Nat.zero_div, guardF, Nat.zero_mod, ite_true, HFact.Holds, LtF] at hfa
  obtain ⟨ya, yb, hya, hyb, hlt⟩ := hfa
  rw [ha, ← e2, e4, rep_dec_const h0 hj] at hya
  rw [rep_dec_const h0 (by omega)] at hyb
  cases hya; cases hyb; omega

/-- **A source by an arm's selector** (`srcSub`): its rows, and, the selector's word `g^j` (`E[r3]`), the source's
run gives the join row's. -/
theorem srcSub_parts (h0 : B0 T) {x r1 c r2 r3 : ℕ} (h : srcSub T x r1 c r2 r3 = true) :
    r2 < T.nR ∧ r3 < T.nE ∧ lane T.E (3 * r3 + 2) / 1048576 = c ∧
      live (lane T.E (3 * r3 + 2)) (c / 1048576) = true ∧ lane T.R (5 * r2 + 4) / 1048576 = c ∧
      fld x 149 1048576 < T.nE ∧ live (lane T.E (3 * fld x 149 1048576 + 2)) (c / 1048576) = true ∧
      ∀ rd W σ, (envOf T r3).Holds rd W σ → (envOf T (fld x 149 1048576)).Holds rd W σ →
        (rowF T 1 r2).Holds rd W σ → (rowF T 1 r1).Holds rd W σ := by
  simp only [srcSub, natSeq_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hj⟩, he⟩, hl⟩, h4⟩, hb⟩, hbase⟩, hS⟩, hlo1⟩, hlo⟩, hhi2⟩, hhi⟩, hsc⟩ := h
  obtain ⟨h4n, h4v, h4l⟩ := isE_spec h4
  refine ⟨blt_t h2, blt_t h3, beq_t he, hl, beq_t hsc, h4n, h4l, fun rd W σ h3' h4' h2' ↦ ?_⟩
  have hv := HFact.env_valW h3'
  rw [dec_const h0 (blt_t hj), valW_const] at hv
  have hm := HFact.env_valW h4'
  rw [h4v, hv] at hm
  have hd : fld x 369 1048576 < 1048576 := Nat.mod_lt _ (by norm_num)
  simp only [rowF, HFact.Holds, runOf, RunF, RunSet] at h2' ⊢
  rw [beq_t hbase, beq_t hS] at h2'
  intro y ⟨ylo, yhi, jj, hylo, hyhi, hle, hlt, hy⟩
  rw [rep_dec_const h0 (blt_t hlo1)] at hylo
  rw [dec_plus hb, valW_shift, ← hm, ← gpow_add, rep_of (by have := blt_t hj; unfold capE; omega)] at hyhi
  cases hylo; cases hyhi
  have := ble_t hlo
  have := ble_t hhi
  exact h2' y ⟨_, _, jj, rep_dec_const h0 (by have := blt_t hlo1; omega) _, rep_dec_const h0 (blt_t hhi2) _,
    by omega, by omega, hy⟩

/-- `W` rows `r`, … `r + n - 1` (`ptsGo`). -/
theorem ptsGo_spec {c b S r : ℕ} : ∀ {n : ℕ}, ptsGo T c b S r n = true → ∀ i < n,
    r + i < T.nW ∧ plus b (S * i) (lane T.W (3 * (r + i))) = true ∧ lane T.W (3 * (r + i) + 1) / 1048576 = c
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    have h' : (ptsGo T c b S r n && Nat.blt (r + n) T.nW && plus b (S * n) (lane T.W (3 * (r + n))) &&
      Nat.beq (Nat.div (lane T.W (3 * (r + n) + 1)) 1048576) c) = true := h
    simp only [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ptsGo_spec h'.1.1.1 i hi
    · exact ⟨blt_t h'.1.1.2, h'.1.2, beq_t h'.2⟩

/-- **A source by an arm's selector, of points** (`srcPts`): its rows, and, the selector's word `g^j` (`E[r3]`), the
points' rows give the join row's run. -/
theorem srcPts_parts (h0 : B0 T) {x r1 c r2 r3 : ℕ} (h : srcPts T x r1 c r2 r3 = true) :
    r3 < T.nE ∧ lane T.E (3 * r3 + 2) / 1048576 = c ∧ live (lane T.E (3 * r3 + 2)) (c / 1048576) = true ∧
      fld x 149 1048576 < T.nE ∧ live (lane T.E (3 * fld x 149 1048576 + 2)) (c / 1048576) = true ∧
      (∀ i < fld x 389 4294967296, r2 + i < T.nW ∧ lane T.W (3 * (r2 + i) + 1) / 1048576 = c) ∧
      ∀ rd W σ, (envOf T r3).Holds rd W σ → (envOf T (fld x 149 1048576)).Holds rd W σ →
        (∀ i < fld x 389 4294967296, (rowF T 0 (r2 + i)).Holds rd W σ) → (rowF T 1 r1).Holds rd W σ := by
  simp only [srcPts, natSeq_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h3⟩, hj⟩, he⟩, hl⟩, h4⟩, hb⟩, hlo⟩, hn⟩, hgo⟩ := h
  have hg := ptsGo_spec hgo
  obtain ⟨h4n, h4v, h4l⟩ := isE_spec h4
  refine ⟨blt_t h3, beq_t he, hl, h4n, h4l, fun i hi ↦ ⟨(hg i hi).1, (hg i hi).2.2⟩, fun rd W σ h3' h4' hw ↦ ?_⟩
  have hv := HFact.env_valW h3'
  rw [dec_const h0 (blt_t hj), valW_const] at hv
  have hm := HFact.env_valW h4'
  rw [h4v, hv] at hm
  have hd : fld x 369 1048576 < 1048576 := Nat.mod_lt _ (by norm_num)
  simp only [rowF, HFact.Holds, runOf, RunF, RunSet]
  intro y ⟨ylo, yhi, jj, hylo, hyhi, hle, hlt, hy⟩
  rw [beq_t hlo, rep_dec_const h0 (by norm_num)] at hylo
  rw [dec_plus hb, valW_shift, ← hm, ← gpow_add, rep_of (by have := blt_t hj; unfold capE; omega)] at hyhi
  cases hylo; cases hyhi
  have hjn : jj < fld x 389 4294967296 := by have := ble_t hn; omega
  have hW := hw jj hjn
  simp only [rowF, HFact.Holds] at hW
  have hw1 := hW.1
  rw [dec_plus (hg jj hjn).2.1, addr_eq, CCell.addrW, valW_shift] at hw1
  rw [hy]
  exact hw1

end

end LeanVM.Guest.CoreMode.HLoc
