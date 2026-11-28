/-
  LeanVM.Guest.CoreMode.HeapLocWit

  What the lean heap walk's items at a position establish: each witness's cell or run written, a product's factors,
  and so each needed signature cell and run at the statement's slots.
-/

module

public import LeanVM.Guest.CoreMode.HeapLocCall

/-!
# Witnesses

`ExObl`: what the items after an expectation establish at `q` (`steps_obl`): a witness's cell (kinds 0 to 5,
`witItem_w`) or run (kind 6, `cov_run`) written, a product's word its factors' (kind 23). So each point and run a
statement needs (its cursors `pa`, `ra`, consumed by `fin`) is written at its slots (`steps_pre`).
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Local
open LeanVM.Guest.Exec (natSeq_eq)

@[expose] public noncomputable section

/-- **What the items after an expectation establish** at `q`. -/
def ExObl (T : Tabs) (S : Sem) (q : ℕ) : Ex → Prop
  | .wit c => S.Hd (.w (dec T c)) q
  | .witR c0 S' lo hi => S.Hd (.run ⟨dec T c0, S', dec T lo, dec T hi⟩) q
  | .fac l acc fin nx => (dec T fin).valW (vw S.σ) = (dec T acc).valW (vw S.σ) * facW S.σ l ∧ ExObl T S q nx
  | _ => True

variable {g : G} {S : Sem} {q : ℕ}

theorem exObl_srcEx (r lv : ℕ) (l : List (ℕ × ℕ × Bool)) : ExObl g.T S q (srcEx r lv l) := by
  unfold srcEx; split <;> trivial

/-- **An item discharges what was expected before it**, given what is expected after it. -/
theorem one_obl (h0 : B0 g.T) (hp : prodsOk g.T = true) (hS0 : g.T.nS = 0) (hG : GoodAt g.T S q) {so : Option Stmt}
    {c : Ctx} {pp fs : List Fr} {cn : Cn} {cu : Cur} {ex : Ex} {x : ℕ} {cn' : Cn} {cu' : Cur} {ex' : Ex}
    (ho : one g q so c pp fs cn cu ex x = some (cn', cu', ex')) (hIx : item g.T x = true) (hxq : fld x 5 1048576 = q)
    (h : ExObl g.T S q ex') : ExObl g.T S q ex := by
  subst hxq
  cases one_view ho with
  | wit hk hc =>
    rw [← hc]
    exact witItem_w h0 hp hS0 hG hk (item_wit hIx (by omega))
  | witR hk hc hS hlo hhi =>
    have := cov_run h0 hG (hk ▸ item_wit hIx (by omega))
    rw [hc, hS, hlo, hhi] at this
    exact this
  | facEnd hk hY hX hZ hJ hfin =>
    have := fac_valW hp hG.E (item_k hIx hk (by omega))
    rw [hY, hX, hZ, hJ, hfin] at this
    exact ⟨by rw [this]; simp only [facW, mul_one], h⟩
  | facMid _ hk hY hX hZ hJ =>
    have := fac_valW hp hG.E (item_k hIx hk (by omega))
    rw [hY, hX, hZ, hJ] at this
    exact ⟨by rw [h.1, this]; simp only [facW]; ring, h.2⟩
  | _ => trivial

/-- **The items after an expectation establish it.** -/
theorem steps_obl (h0 : B0 g.T) (hp : prodsOk g.T = true) (hS0 : g.T.nS = 0) (hG : GoodAt g.T S q)
    {so : Option Stmt} {c : Ctx} {pp fs : List Fr} {L : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex} {cnE : Cn} {cuE : Cur}
    (h : Steps g q so c pp fs L cn cu ex cnE cuE) (hI : ∀ y ∈ L, item g.T y = true ∧ fld y 5 1048576 = q) :
    ExObl g.T S q ex := by
  induction h with
  | nil => trivial
  | cons ho _ ih =>
    have hx := hI _ (List.mem_cons_self ..)
    exact one_obl h0 hp hS0 hG ho hx.1 hx.2 (ih fun y hy ↦ hI y (List.mem_cons_of_mem _ hy))

/-- **A signature run at a site** (`sigRun`, kind 19): its base, bounds at the slots' words; what follows is the
expectation `nx`, after a product base's factors. -/
theorem sigRun_valW (h0 : B0 g.T) (hE : GoodE g.T S q) {sl : ℕ → Option (ℕ × ℕ)} {w : ℕ → E}
    (hsl : SlotOk S.σ sl w) {s' : CRun} {x : ℕ} {nx e : Ex} (hs : sigRun sl s' x nx = some e)
    (hd : dRun g.T x q (fld x 25 1048576) (fld x 105 18446744073709551616) (fld x 45 1048576) (fld x 65 1048576)
      (fld x 233 18446744073709551616) = true) (ho : ExObl g.T S q e) :
    (dec g.T (fld x 105 18446744073709551616)).valW (vw S.σ) = s'.base.valW w ∧
      (dec g.T (fld x 169 18446744073709551616)).valW (vw S.σ) = (idxC s'.lo).valW w ∧
      (dec g.T (fld x 233 18446744073709551616)).valW (vw S.σ) = (idxC s'.hi).valW w ∧ ExObl g.T S q nx := by
  unfold sigRun at hs
  simp only [natSeq_eq] at hs
  obtain ⟨hidx, hs⟩ := cond_none hs
  simp only [Bool.and_eq_true] at hidx
  unfold dRun at hd
  simp only [natSeq_eq, Bool.and_eq_true, Bool.or_eq_true] at hd
  obtain ⟨⟨hb, hlo⟩, hhi⟩ := hd
  have hc : CellChk g.T q (cond (Nat.beq (Nat.mod (fld x 301 16) 2) 1) 2 0) (fld x 25 1048576)
      (Nat.mod (fld x 305 18446744073709551616) 2097152) (fld x 85 1048576) (fld x 105 18446744073709551616) = true := by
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

/-- **The points and runs a statement needs are written at its slots**: each one its items take from `pa`, `ra`
(`PreV`), all taken by the end (`fin`). -/
theorem steps_pre (h0 : B0 g.T) (hp : prodsOk g.T = true) (hS0 : g.T.nS = 0) (hG : GoodAt g.T S q) {s : Stmt}
    {c : Ctx} {pp fs : List Fr} {sl : ℕ → Option (ℕ × ℕ)} {w : ℕ → E} (hsl : SlotOk S.σ sl w)
    (hv : ∀ cn cu x cn' cu' e, stmtItem g q s c cn cu x (x % 32) = some (cn', cu', e) →
      PreV sl cn cu x (x % 32) cn' cu' e ∨ (cu.pa = [] ∧ cu.ra = []) ∨ (cu'.pa = cu.pa ∧ cu'.ra = cu.ra)) :
    ∀ {L : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex} {cnE : Cn} {cuE : Cur},
      Steps g q (some s) c pp fs L cn cu ex cnE cuE → (∀ y ∈ L, item g.T y = true ∧ fld y 5 1048576 = q) →
      cuE.pa = [] → cuE.ra = [] → (∀ y ∈ cu.pa, S.W q (y.addrW w)) ∧ ∀ y ∈ cu.ra, y.F (S.W q) w
  | _, _, _, _, _, _, .nil _ _, _, ha, hr => by rw [ha, hr]; exact ⟨fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
  | _, cn, cu, _, _, _, .cons (x := x) (cn1 := cn1) (cu1 := cu1) (ex1 := ex1) ho hst, hI, ha, hr => by
    have hx := hI _ (List.mem_cons_self ..)
    have hI' : ∀ y ∈ _, item g.T y = true ∧ fld y 5 1048576 = q := fun y hy ↦ hI y (List.mem_cons_of_mem _ hy)
    obtain ⟨iha, ihr⟩ := steps_pre h0 hp hS0 hG hsl hv hst hI' ha hr
    have keep : cu1 = cu → (∀ y ∈ cu.pa, S.W q (y.addrW w)) ∧ ∀ y ∈ cu.ra, y.F (S.W q) w := by
      rintro rfl; exact ⟨iha, ihr⟩
    cases one_view ho with
    | stmt _ _ _ hss h =>
      cases hss
      rcases hv _ _ _ _ _ _ h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases h with
        | @pt s' pa e hpa hk _ _ he =>
          refine ⟨fun y hy ↦ ?_, ihr⟩
          rw [hpa] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · have hob := steps_obl h0 hp hS0 hG hst hI'
            have hdl := def_load (item_k hx.1 hk (by omega))
            simp only [dLoad, natSeq_eq, Bool.and_eq_true] at hdl
            have hval := sigCellX_valW h0 hG.E hsl he (hx.2 ▸ hdl.1) fun _ fl he' ↦ by rw [he'] at hob; exact hob.1
            have hw : S.Hd (.w (dec g.T (fld x 105 18446744073709551616))) q := by
              rcases sigCellX_cases he with ⟨-, -, fl, -, -, rfl⟩ | ⟨-, -, rfl⟩
              exacts [hob.2, hob]
            show S.W q (y.addrW w)
            rw [CCell.addrW, ← hval, ← CCell.addrW, ← addr_eq]
            exact hw
          · exact iha y hy
        | @run s' ra e hpa hra hk hlv he =>
          refine ⟨fun y hy ↦ (by rw [hpa] at hy; cases hy), fun y hy ↦ ?_⟩
          rw [hra] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · obtain ⟨hb, hl, hh, hw⟩ := sigRun_valW h0 hG.E hsl he (hx.2 ▸ def_run (item_k hx.1 hk (by omega)))
              (steps_obl h0 hp hS0 hG hst hI')
            exact fun z hz ↦ hw z ((runSet_congr hb hl hh).mpr hz)
          · exact ihr y hy
      · rw [h1, h2]; exact ⟨fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
      · refine ⟨fun y hy ↦ iha y (h1 ▸ hy), fun y hy ↦ ihr y (h2 ▸ hy)⟩
    | _ => exact keep rfl

end

end LeanVM.Guest.CoreMode.HLoc
