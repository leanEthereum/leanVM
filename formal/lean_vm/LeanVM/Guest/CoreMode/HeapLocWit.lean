/-
  LeanVM.Guest.CoreMode.HeapLocWit

  What the lean heap walk's items at a position establish: each witness's cell or run written, a product's factors,
  and so each needed signature cell and run at the statement's slots.
-/

module

public import LeanVM.Guest.CoreMode.HeapLocCall
public import LeanVM.Guest.CoreMode.HeapLocFact

/-!
# Witnesses

`ExObl`: what the items after an expectation establish at `q` (`steps_obl`), given the rows live there and the
branch conditions and residuals (`PathOk`): a witness's cell written (`witAt_w`: kinds 0 to 5, `witItem_w`, kind 4
through a residual, `sub_w`; kind 18 among a residual's cells; kind 30 past the word at a pointer run's cell), a run
written (kind 6, `cov_run`; kind 27 point by point, `ptsEx_obl`, `pts_obl`), a cell of a pointer run (`.mem`), a
pointer run (kind 26), a product's word its factors' (kind 23). So each point, run, pointer fact and pointer run a
statement needs is written at its slots (`steps_pre`).
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Local
open LeanVM.Guest.Exec (natSeq_eq)

@[expose] public noncomputable section

/-- **What a site's witnesses rest on** besides its live rows: the branch conditions of the frames around it, the
residuals. -/
def PathOk (g : G) (S : Sem) (fs : List Fr) : Prop :=
  (∀ cd ∈ pathOf fs, cd.Holds S.σ) ∧ ∀ r ∈ g.res, r.Holds S.σ

/-- **What the items after an expectation establish** at `q`. -/
def ExObl (T : Tabs) (S : Sem) (q : ℕ) : Ex → Prop
  | .wit c => S.Hd (.w (dec T c)) q
  | .witR c0 S' lo hi => S.Hd (.run ⟨dec T c0, S', dec T lo, dec T hi⟩) q
  | .witQ c0 S' lo hi k => k < 1048576 ∧ S.Hd (.ptrRun ⟨dec T c0, S', dec T lo, dec T hi⟩ (List.range k)) q
  | .pts c S' n => ∀ j < n, S.W q (((dec T c).shift (S' * j)).addr S.σ)
  | .cells l nx => (∀ cc ∈ l, S.W q (cc.addrW (vw S.σ))) ∧ ExObl T S q nx
  | .mem c r nx => (r < T.nQ ∧ live (lane T.Q (6 * r + 5)) q = true ∧
      RunSet (vw S.σ) (qrOf T r).base (qrOf T r).stride (qrOf T r).lo (qrOf T r).hi ((dec T c).addr S.σ)) ∧
      ExObl T S q nx
  | .fac l acc fin nx => (dec T fin).valW (vw S.σ) = (dec T acc).valW (vw S.σ) * facW S.σ l ∧ ExObl T S q nx
  | _ => True

variable {g : G} {S : Sem} {q : ℕ}

theorem exObl_srcEx (r lv : ℕ) (l : List (ℕ × ℕ × Bool)) : ExObl g.T S q (srcEx r lv l) := by
  unfold srcEx; split <;> trivial

theorem exObl_cellsEx {l : List CCell} {nx : Ex} (h : ExObl g.T S q (cellsEx l nx)) :
    (∀ cc ∈ l, S.W q (cc.addrW (vw S.σ))) ∧ ExObl g.T S q nx := by
  unfold cellsEx at h
  split at h
  · exact ⟨fun _ h ↦ (by cases h), h⟩
  · exact h

theorem shift_shift (c : CCell) (a b : ℕ) : (c.shift a).shift b = c.shift (a + b) := by
  simp [CCell.shift, Nat.add_assoc]

theorem shift_zero (c : CCell) : c.shift 0 = c := by simp [CCell.shift]

/-- **A cell in a residual's run** (kind 4, `subJ`): the run of `R[r1]`, live, holds the cell `c` where the residual
does. -/
theorem sub_w (h0 : B0 g.T) (hG : GoodAt g.T S q) {fs : List Fr} (hpo : PathOk g S fs) {x : ℕ}
    (hIx : item g.T x = true) (hxq : fld x 5 1048576 = q) (hk : x % 32 = 4) (hv : fld x 301 16 = 0)
    (hJ : subJ g (pathOf fs) x = true) : S.Hd (.w (dec g.T (fld x 25 18446744073709551616))) q := by
  have h := item_wit hIx (by omega)
  rw [hk] at h
  unfold witItem at h
  simp only [show Nat.beq 4 0 = false from rfl, show Nat.beq 4 1 = false from rfl, show Nat.beq 4 6 = false from rfl,
    show Nat.beq 4 2 = false from rfl, show Nat.beq 4 3 = false from rfl, show Nat.beq 4 4 = true from rfl, hv,
    show Nat.beq 0 1 = false from rfl, bseq, Bool.false_and, Bool.cond_false, Bool.cond_true, natSeq_eq, runLane,
    Bool.and_eq_true] at h
  obtain ⟨⟨hr1, hlv⟩, hlo, hhi⟩ := h
  unfold subJ at hJ
  split at hJ
  · rename_i r hr
    split at hJ
    · rename_i cc qr hu
      simp only [natSeq_eq, Bool.and_eq_true] at hJ
      obtain ⟨⟨⟨⟨hc, hb⟩, hs⟩, hil⟩, hih⟩ := hJ
      have hres := unU_ok hpo.1 hu (hpo.2 r (List.mem_of_getElem? (by rw [← nth_eq]; exact hr)))
      have hR := hG.R _ (blt_t hr1) (hxq ▸ hlv)
      refine hR _ ?_
      rw [addr_eq, CCell.addrW, valW_cellV hc]
      have := (runSet_congr (valW_cellV hb S.σ).symm (side_idx h0 hG.E (hxq ▸ hlo) hil)
        (side_idx h0 hG.E (hxq ▸ hhi) hih) (S := qr.stride)).mp hres
      rw [← beq_t hs] at this
      exact this
    · cases hJ
  · cases hJ

/-- **A read's witness** (`witOne`): the cell `cw` written at `q`. -/
theorem witOne_w (h0 : B0 g.T) (hp : prodsOk g.T = true) (hG : GoodAt g.T S q) {fs : List Fr} (hpo : PathOk g S fs)
    {x cw : ℕ} (hIx : item g.T x = true) (hxq : fld x 5 1048576 = q) (h : witOne g fs x cw = true) :
    S.Hd (.w (dec g.T cw)) q := by
  unfold witOne at h
  simp only [natSeq_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hk, hv⟩, hc⟩, h4⟩ := h
  rw [← beq_t hc]
  by_cases e4 : x % 32 = 4
  · rcases h4 with h4 | h4
    · exact absurd e4 (beq_f h4)
    · exact sub_w h0 hG hpo hIx hxq e4 (beq_t hv) h4
  · subst hxq
    exact witItem_w h0 hp hG (blt_t hk) e4 (beq_t hv) (item_wit hIx (blt_t hk |>.trans (by norm_num)))

/-- **A witness, then `nx`** (`witAt`): the cell `cw` written at `q`, from what is expected after it. -/
theorem witAt_w (h0 : B0 g.T) (hp : prodsOk g.T = true) (hG : GoodAt g.T S q) {fs : List Fr} (hpo : PathOk g S fs)
    {x cw : ℕ} {nx e : Ex} (hIx : item g.T x = true) (hxq : fld x 5 1048576 = q) (h : witAt g fs x cw nx = some e)
    (he : ExObl g.T S q e) : S.Hd (.w (dec g.T cw)) q ∧ ExObl g.T S q nx := by
  rcases witAt_cases h with ⟨h1, rfl⟩ | ⟨hk, hc, l, hl, rfl⟩ | ⟨hk, hc, rfl⟩
  · exact ⟨witOne_w h0 hp hG hpo hIx hxq h1, he⟩
  · obtain ⟨hall, hnx⟩ := exObl_cellsEx he
    refine ⟨?_, hnx⟩
    unfold permJ at hl
    split at hl
    · rename_i r hr
      split at hl
      · rename_i cc cs hu
        obtain ⟨hcv, hl⟩ := cond_some hl
        cases hl
        obtain ⟨c', hc', heq⟩ := unU_ok hpo.1 hu (hpo.2 r (List.mem_of_getElem? (by rw [← nth_eq]; exact hr)))
        show S.W q ((dec g.T cw).addr S.σ)
        rw [← hc, addr_eq, CCell.addrW, valW_cellV hcv, ← CCell.addrW, heq]
        exact hall c' hc'
      · cases hl
    · cases hl
  · obtain ⟨⟨hr1, hlv, hin⟩, hnx⟩ := he
    refine ⟨?_, hnx⟩
    have hd := item_k hIx hk (by omega)
    unfold defItem dPfr at hd
    simp only [natSeq_eq, show Nat.beq 30 7 = false from rfl, show Nat.beq 30 8 = false from rfl,
      show Nat.beq 30 9 = false from rfl, show Nat.beq 30 10 = false from rfl, show Nat.beq 30 11 = false from rfl,
      show Nat.beq 30 13 = false from rfl, show Nat.beq 30 14 = false from rfl, show Nat.beq 30 15 = false from rfl,
      show Nat.beq 30 19 = false from rfl, show Nat.beq 30 20 = false from rfl, show Nat.beq 30 22 = false from rfl,
      show Nat.beq 30 21 = false from rfl, show Nat.beq 30 23 = false from rfl, show Nat.beq 30 24 = false from rfl,
      show Nat.beq 30 25 = false from rfl, show Nat.beq 30 16 = false from rfl, show Nat.beq 30 12 = false from rfl,
      show Nat.beq 30 26 = false from rfl, show Nat.beq 30 28 = false from rfl, show Nat.beq 30 29 = false from rfl,
      show Nat.beq 30 30 = true from rfl, Bool.or_false, Bool.cond_false, Bool.cond_true,
      Bool.and_eq_true] at hd
    obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, hoff⟩, hr2⟩, hlw⟩, hY⟩, hYl⟩, hbase⟩ := hd
    have hY := blt_t hY
    have hw := (hG.W _ (blt_t hr2) (hxq ▸ hlw)).2 (fld x 305 18446744073709551616 - 1) (by rw [beq_t hYl]; omega)
    have hQ := hG.Q _ hr1 hlv
    rw [← hc]
    refine hQ _ hin _ ⟨_, hw, fld x 25 18446744073709551616 % 4294967296, List.mem_range.mpr (blt_t hoff), ?_⟩
    rw [dec_isBase hbase, addr_eq, CCell.addrW, CCell.valW]
    simp only [prodW, pow_one, mul_one]
    rw [limb0_mul_ofK]
    rfl

/-- **The witnesses of a run's cells from `c`, `S` apart** (`ptsNext`): the first written, the rest from what is
expected after it. -/
theorem pts_obl {c S' n : ℕ} {nx : Ex} (h : ptsNext c S' n = some nx) (hw : S.Hd (.w (dec g.T c)) q)
    (hnx : ExObl g.T S q nx) : ExObl g.T S q (.pts c S' n) := by
  intro j hj
  unfold ptsNext at h
  rcases cond_or h with ⟨h1, h⟩ | ⟨-, h⟩
  · obtain rfl : j = 0 := by have := beq_t h1; omega
    rw [Nat.mul_zero, shift_zero]
    exact hw
  · obtain ⟨hpl, h⟩ := cond_some h
    cases h
    cases j with
    | zero => rw [Nat.mul_zero, shift_zero]; exact hw
    | succ j =>
      have := hnx j (by simp only [nsub] at *; omega)
      have hd : dec g.T (Nat.add c S') = (dec g.T c).shift S' := dec_plus hpl
      rw [hd, shift_shift] at this
      rwa [show S' + S' * j = S' * (j + 1) by ring] at this

/-- **A run of constant bounds met point by point** (kind 27, `ptsEx`): written, from its cells' witnesses. -/
theorem ptsEx_obl (h0 : B0 g.T) {c S' lo hi : ℕ} {e : Ex} (hlo : lo < 4294967296) (hhi : hi < 4294967296)
    (h : ptsEx c S' lo hi = some e) (he : ExObl g.T S q e) :
    S.Hd (.run ⟨dec g.T c, S', dec g.T lo, dec g.T hi⟩) q := by
  rintro x ⟨ylo, yhi, j, h1, h2, h3, h4, rfl⟩
  simp only [dec_const h0 hlo, dec_const h0 hhi] at h1 h2
  rw [rep_const (by unfold capE; omega), Option.some.injEq] at h1 h2
  subst h1 h2
  unfold ptsEx at h
  rcases cond_or h with ⟨h5, -⟩ | ⟨-, h⟩
  · have := ble_t h5; omega
  rw [natSeq_eq] at h
  obtain ⟨hpl, h⟩ := cond_some h
  cases h
  have := he (j - lo) (by simp only [nsub]; omega)
  have hd : dec g.T (Nat.add c (Nat.mul S' lo)) = (dec g.T c).shift (S' * lo) := dec_plus hpl
  rw [hd, shift_shift, show S' * lo + S' * (j - lo) = S' * j by
    rw [← Nat.mul_add]; congr 1; omega, addr_eq, CCell.addrW, valW_shift] at this
  exact this

/-- **An item discharges what was expected before it**, given what is expected after it. -/
theorem one_obl (h0 : B0 g.T) (hp : prodsOk g.T = true) (hG : GoodAt g.T S q) {fs : List Fr} (hpo : PathOk g S fs)
    {so : Option Stmt} {c : Ctx} {pp : List Fr} {cn : Cn} {cu : Cur} {ex : Ex} {x : ℕ} {cn' : Cn} {cu' : Cur} {ex' : Ex}
    (ho : one g q (siOf g q c so) c pp fs cn cu ex x = some (cn', cu', ex')) (hIx : item g.T x = true) (hxq : fld x 5
        1048576 = q)
    (h : ExObl g.T S q ex') : ExObl g.T S q ex := by
  cases one_view ho with
  | wit he => exact (witAt_w h0 hp hG hpo hIx hxq he h).1
  | pts hn he =>
    obtain ⟨hw, hnx⟩ := witAt_w h0 hp hG hpo hIx hxq he h
    exact pts_obl hn hw hnx
  | ptsR _ _ _ hlo hhi he => exact ptsEx_obl h0 hlo hhi he h
  | mem hk hv hc hr =>
    obtain ⟨hr1, hl, hin⟩ := witItem_run h0 hp hG hk (hxq ▸ item_wit hIx (by omega))
    rw [hv, show Nat.beq 1 1 = true from rfl] at hr1 hl hin
    rw [← hc, ← hr]
    exact ⟨⟨hr1, hl, hin⟩, h⟩
  | cells hcv hw =>
    obtain ⟨hall, hnx⟩ := exObl_cellsEx h
    refine ⟨fun c' hc' ↦ ?_, hnx⟩
    rcases List.mem_cons.mp hc' with rfl | hc'
    · have := witOne_w h0 hp hG hpo hIx hxq hw
      show S.W q _
      rw [CCell.addrW, ← valW_cellV hcv, ← CCell.addrW, ← addr_eq]
      exact this
    · exact hall c' hc'
  | witR hk hc hS hlo hhi =>
    subst hxq
    have := cov_run h0 hG (hk ▸ item_wit hIx (by omega))
    rw [hc, hS, hlo, hhi] at this
    exact this
  | witQ hk hc hS hlo hhi hZ =>
    subst hxq
    have := qcov_ptr h0 hG (item_k hIx hk (by omega))
    rw [hc, hS, hlo, hhi, hZ] at this
    exact ⟨hZ ▸ fld_lt _ _ _ (by norm_num), this⟩
  | facEnd hk hY hX hZ hJ hfin =>
    subst hxq
    have := fac_valW hp hG.E (item_k hIx hk (by omega))
    rw [hY, hX, hZ, hJ, hfin] at this
    exact ⟨by rw [this]; simp only [facW, mul_one], h⟩
  | facMid _ hk hY hX hZ hJ =>
    subst hxq
    have := fac_valW hp hG.E (item_k hIx hk (by omega))
    rw [hY, hX, hZ, hJ] at this
    exact ⟨by rw [h.1, this]; simp only [facW]; ring, h.2⟩
  | _ => trivial

/-- **The items after an expectation establish it.** -/
theorem steps_obl (h0 : B0 g.T) (hp : prodsOk g.T = true) (hG : GoodAt g.T S q) {fs : List Fr}
    (hpo : PathOk g S fs) {so : Option Stmt} {c : Ctx} {pp : List Fr} {L : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex} {cnE
        : Cn} {cuE : Cur}
    (h : Steps g q so c pp fs L cn cu ex cnE cuE) (hI : ∀ y ∈ L, item g.T y = true ∧ fld y 5 1048576 = q) :
    ExObl g.T S q ex := by
  induction h with
  | nil => trivial
  | cons ho _ ih =>
    have hx := hI _ (List.mem_cons_self ..)
    exact one_obl h0 hp hG hpo ho hx.1 hx.2 (ih fun y hy ↦ hI y (List.mem_cons_of_mem _ hy))

/-- **A signature run at a site** (`sigRun`, kind 19): its base, bounds at the slots' words; what follows is the
expectation `nx`, after a product base's factors. -/
theorem sigRun_valW (h0 : B0 g.T) (hE : GoodE g.T S q) {sl : ℕ → Option (ℕ × ℕ)} {w : ℕ → E}
    (hsl : SlotOk S.σ sl w) {s' : CRun} {x : ℕ} {nx e : Ex} (hs : sigRun sl s' x nx = some e)
    (hd : dRun g.T x q (fld x 89 1048576) (fld x 25 18446744073709551616) (fld x 109 1048576) (fld x 129 1048576)
      (fld x 233 18446744073709551616) = true) (ho : ExObl g.T S q e) :
    (dec g.T (fld x 25 18446744073709551616)).valW (vw S.σ) = s'.base.valW w ∧
      (dec g.T (fld x 169 18446744073709551616)).valW (vw S.σ) = (idxC s'.lo).valW w ∧
      (dec g.T (fld x 233 18446744073709551616)).valW (vw S.σ) = (idxC s'.hi).valW w ∧ ExObl g.T S q nx := by
  unfold sigRun at hs
  obtain ⟨hidx, hs⟩ := cond_none hs
  simp only [Bool.and_eq_true] at hidx
  unfold dRun at hd
  simp only [natSeq_eq, Bool.and_eq_true, Bool.or_eq_true] at hd
  obtain ⟨⟨hb, hlo⟩, hhi⟩ := hd
  have hc : CellChk g.T q (cond (Nat.beq (Nat.mod (fld x 301 16) 2) 1) 2 0) (fld x 89 1048576)
      (Nat.mod (fld x 305 18446744073709551616) 2097152) (fld x 149 1048576) (fld x 25 18446744073709551616) = true :=
          by
    unfold CellChk
    cases hodd : Nat.beq (Nat.mod (fld x 301 16) 2) 1
    · rcases hb with hb | hb
      · rw [hodd] at hb; cases hb
      · show (Nat.beq 0 2 || ptrIs g.T q _ _ _ _) = true
        rw [hb, Bool.or_true]
    · rfl
  refine ⟨sigCellX_valW h0 hE hsl hs hc fun _ fl he ↦ by rw [he] at ho; exact ho.1,
    sigIdx_valW h0 hE hsl hidx.1 hlo, sigIdx_valW h0 hE hsl hidx.2 hhi, ?_⟩
  rcases sigCellX_cases hs with ⟨-, -, fl, -, -, rfl⟩ | ⟨-, -, rfl⟩
  exacts [ho.2, ho]

/-- **What a statement's needed lists say** at the slots' words `w`: each point, run, pointer fact and pointer run
written at `q`. -/
def NeedOk (S : Sem) (q : ℕ) (w : ℕ → E) (cu : Cur) : Prop :=
  (∀ y ∈ cu.pa, S.W q (y.addrW w)) ∧ (∀ y ∈ cu.ra, y.F (S.W q) w) ∧
    (∀ y ∈ cu.pp, ∀ x, PtrSet S.rd (y.1.addrW w) y.2 x → S.W q x) ∧
    (∀ y ∈ cu.qa, ∀ a, y.1.Set w a → ∀ x, PtrSet S.rd a y.2 x → S.W q x)

theorem needOk_done {w : ℕ → E} {cu : Cur} (h : cu.done = true) : NeedOk S q w cu := by
  obtain ⟨h1, h2, h3, h4⟩ := Cur.done_spec h
  rw [NeedOk, h1, h2, h3, h4]
  exact ⟨fun _ h ↦ (by cases h), fun _ h ↦ (by cases h), fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩

/-- **The points, runs, pointer facts and pointer runs a statement needs are written at its slots**: each one its
items take from its needed lists (`PreV`), all taken by the end. -/
theorem steps_pre (h0 : B0 g.T) (hp : prodsOk g.T = true) (hG : GoodAt g.T S q) {fs : List Fr}
    (hpo : PathOk g S fs) {s : Stmt} {c : Ctx} {pp : List Fr} {sl : ℕ → Option (ℕ × ℕ)} {w : ℕ → E} (hsl : SlotOk S.σ
        sl w)
    (hv : ∀ cn cu x cn' cu' e, stmtItem g q s c cn cu x (x % 32) = some (cn', cu', e) →
      PreV sl cn cu x (x % 32) cn' cu' e ∨ cu.done = true ∨
        (cu'.pa = cu.pa ∧ cu'.ra = cu.ra ∧ cu'.pp = cu.pp ∧ cu'.qa = cu.qa)) :
    ∀ {L : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex} {cnE : Cn} {cuE : Cur},
      Steps g q (some s) c pp fs L cn cu ex cnE cuE → (∀ y ∈ L, item g.T y = true ∧ fld y 5 1048576 = q) →
      cuE.done = true → NeedOk S q w cu
  | _, _, _, _, _, _, .nil _ _, _, hd => needOk_done hd
  | _, cn, cu, _, _, _, .cons (x := x) (cn1 := cn1) (cu1 := cu1) (ex1 := ex1) ho hst, hI, hd => by
    have hx := hI _ (List.mem_cons_self ..)
    have hI' : ∀ y ∈ _, item g.T y = true ∧ fld y 5 1048576 = q := fun y hy ↦ hI y (List.mem_cons_of_mem _ hy)
    have ih := steps_pre h0 hp hG hpo hsl hv hst hI' hd
    have hob := steps_obl h0 hp hG hpo hst hI'
    have hcell : ∀ {cc : CCell} {lv v off : ℕ} {nx e : Ex}, sigCellX sl cc lv v off (fld x 25 18446744073709551616) nx =
        some e → CellChk g.T q lv (fld x 89 1048576) v off (fld x 25 18446744073709551616) = true →
        ExObl g.T S q e → (dec g.T (fld x 25 18446744073709551616)).valW (vw S.σ) = cc.valW w ∧ ExObl g.T S q nx :=
      fun he hc hob ↦ ⟨sigCellX_valW h0 hG.E hsl he hc fun _ fl he' ↦ by rw [he'] at hob; exact hob.1, by
        rcases sigCellX_cases he with ⟨-, -, fl, -, -, rfl⟩ | ⟨-, -, rfl⟩
        exacts [hob.2, hob]⟩
    cases one_view ho with
    | stmt _ _ _ hss h =>
      cases hss
      rcases hv _ _ _ _ _ _ h with h | hd' | ⟨h1, h2, h3, h4⟩
      · cases h with
        | @pt s' pa e hpa hk _ _ he =>
          rw [Cur.setPa_eq] at ih
          obtain ⟨iha, ihr, ihp, ihq⟩ := ih
          refine ⟨fun y hy ↦ ?_, ihr, ihp, ihq⟩
          rw [hpa] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · have hdl := def_load (item_k hx.1 hk (by omega))
            simp only [dLoad, natSeq_eq, Bool.and_eq_true] at hdl
            obtain ⟨hval, hw⟩ := hcell he (hx.2 ▸ hdl.1) hob
            show S.W q (y.addrW w)
            rw [CCell.addrW, ← hval, ← CCell.addrW, ← addr_eq]
            exact hw
          · exact iha y hy
        | @run s' ra e hpa hra hk hlv he =>
          rw [Cur.setRa_eq] at ih
          obtain ⟨iha, ihr, ihp, ihq⟩ := ih
          refine ⟨iha, fun y hy ↦ ?_, ihp, ihq⟩
          rw [hra] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · obtain ⟨hb, hl, hh, hw⟩ := sigRun_valW h0 hG.E hsl he (hx.2 ▸ def_run (item_k hx.1 hk (by omega))) hob
            exact fun z hz ↦ hw z ((runSet_congr hb hl hh).mpr hz)
          · exact ihr y hy
        | @pf s' offs pp' e hpa hra hpp hk hZ he =>
          rw [Cur.setPp_eq] at ih
          obtain ⟨iha, ihr, ihp, ihq⟩ := ih
          refine ⟨iha, ihr, fun y hy ↦ ?_, ihq⟩
          rw [hpp] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · have hd := def_pf (item_k hx.1 hk (by omega))
            simp only [dPf, natSeq_eq, Bool.and_eq_true] at hd
            obtain ⟨hc, hd⟩ := hd
            obtain ⟨hval, hnx⟩ := hcell he (hx.2 ▸ (siteCell_eq .. ▸ hc)) hob
            have hZl : fld x 369 1048576 < 1048576 := fld_lt _ _ _ (by norm_num)
            intro z hz
            rw [CCell.addrW, ← hval, ← CCell.addrW, ← addr_eq] at hz
            have hz := ptrSet_mono (l' := List.range (fld x 369 1048576))
              (fun o ho ↦ List.mem_range.mpr (rngOf_lt hZ.symm hZl ho)) hz
            cases hb : Nat.beq (fld x 301 16) 1
            · rw [hb, Bool.cond_false] at hd
              simp only [Bool.and_eq_true] at hd
              obtain ⟨⟨⟨hr4, hcl⟩, hle⟩, hlv⟩ := hd
              refine hG.PF _ (blt_t hr4) (hx.2 ▸ hlv) z ?_
              rw [beq_t hcl]
              exact ptrSet_mono (fun o ho ↦ List.mem_range.mpr (lt_of_lt_of_le (List.mem_range.mp ho)
                (ble_t hle))) hz
            · rw [hb, Bool.cond_true] at hd
              rw [hb, Bool.cond_true] at hnx
              simp only [Bool.and_eq_true] at hd
              obtain ⟨⟨hr4, hle⟩, hlv⟩ := hd
              obtain ⟨⟨-, -, hin⟩, -⟩ := hnx
              exact hG.Q _ (blt_t hr4) (hx.2 ▸ hlv) _ hin z (ptrSet_mono (fun o ho ↦ List.mem_range.mpr
                (lt_of_lt_of_le (List.mem_range.mp ho) (ble_t hle))) hz)
          · exact ihp y hy
        | @q s' offs qa' e hpa hra hpp hqa hk hlv he =>
          rw [Cur.setQa_eq] at ih
          obtain ⟨iha, ihr, ihp, ihq⟩ := ih
          refine ⟨iha, ihr, ihp, fun y hy ↦ ?_⟩
          rw [hqa] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · obtain ⟨hb, hl, hh, hZ, hw⟩ := sigRun_valW h0 hG.E hsl he (hx.2 ▸ def_run (item_k hx.1 hk (by omega))) hob
            intro a ha z hz
            exact hw a ((runSet_congr hb hl hh).mpr ha) z
              (ptrSet_mono (fun o ho ↦ List.mem_range.mpr (rngOf_lt rfl hZ ho)) hz)
          · exact ihq y hy
      · exact needOk_done hd'
      · rw [NeedOk, ← h1, ← h2, ← h3, ← h4]; exact ih
    | _ => exact ih

end

end LeanVM.Guest.CoreMode.HLoc
