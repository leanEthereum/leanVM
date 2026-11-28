/-
  LeanVM.Guest.CoreMode.HeapLocLoop

  A loop helper the lean heap check accepts meets the heap check's interface (`HeapCSpec`).
-/

module

public import LeanVM.Guest.CoreMode.HeapLocSound
public import LeanVM.Guest.Memory.LoopPath

/-!
# `okLoop` meets `HeapCSpec`

A loop helper's body ends `callIf c f (i' :: ps)` then `ret []`, its termination fact `(counter, end)`. Its walk is
an accepted body's (`reads_of`, `good_of`); at its `ret`, each own guarantee point and run is met by the items
(`steps_loopRet`, `LoopNeed`): at the parameters, at the exit slots (`exitSlot`: the end, parameter `1`, replaced by
the next counter `i'`) for one not over the counter, or, a run `[counter, end)` over a base not over the counter,
its point at the counter. On the path (`Res.loop_tail`): not entered, the next counter is the end, so the exit slots
are the parameters; entered, the tail call guarantees each guarantee not over the counter at the parameters, and the
run from the next counter (`loop_post`). `okLoop_spec`: `HeapCSpec`.
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Local
open LeanVM.Guest.Exec (natSeq_eq PowTree)

@[expose] public noncomputable section

/-! ## The return's items -/

/-- **What a loop helper's return items give** at the slots' words `wp` (the parameters) and `wx` (the exit slots):
each guarantee point and run written at the parameters, or, the end parameter `1` and it not over the counter, at
the exit slots, or a run `[counter, end)` over a base not over the counter, its point at the counter. -/
def LoopNeed (S : Sem) (q : ℕ) (wp wx : ℕ → E) (ei : CIdx) (cu : Cur) : Prop :=
  (∀ y ∈ cu.pa, S.W q (y.addrW wp) ∨ (ei = .val 1 ∧ noSlot0 y = true ∧ S.W q (y.addrW wx))) ∧
  ∀ r ∈ cu.ra, r.F (S.W q) wp ∨ (ei = .val 1 ∧ noSlot0R r = true ∧ r.F (S.W q) wx) ∨
    (r.lo = .val 0 ∧ r.hi = ei ∧ noSlot0 r.base = true ∧
      S.W q ((⟨(0, r.stride) :: r.base.bases, r.base.off⟩ : CCell).addrW wp))

variable {g : G} {S : Sem} {q : ℕ}

/-- **A loop helper's return items meet its guarantees** (`LoopNeed`), every point and run taken by the end; its
pointer facts and runs needed are left as they were. -/
theorem steps_loopRet (h0 : B0 g.T) (hp : prodsOk g.T = true) (hG : GoodAt g.T S q) {fs : List Fr}
    (hpo : PathOk g S fs) {ip : ℕ} {ei : CIdx} (hlp : g.lp = some (ip, ei)) {wp wx : ℕ → E}
    (hslp : SlotOk S.σ (retSlot g.m []) wp) (hslx : SlotOk S.σ (exitSlot g.m ip) wx) {vs : List V} {c : Ctx}
    {pp : List Fr} : ∀ {L : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex} {cnE : Cn} {cuE : Cur},
      Steps g q (some (.ret vs)) c pp fs L cn cu ex cnE cuE → (∀ y ∈ L, item g.T y = true ∧ fld y 5 1048576 = q) →
      cuE.pa = [] → cuE.ra = [] → LoopNeed S q wp wx ei cu ∧ cuE.pp = cu.pp ∧ cuE.qa = cu.qa
  | _, _, _, _, _, _, .nil _ _, _, ha, hr => by
    unfold LoopNeed
    rw [ha, hr]
    exact ⟨⟨fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩, rfl, rfl⟩
  | _, cn, cu, _, _, cuE, .cons (x := x) (cn1 := cn1) (cu1 := cu1) (ex1 := ex1) ho hst, hI, ha, hr => by
    have hx := hI _ (List.mem_cons_self ..)
    have hI' : ∀ y ∈ _, item g.T y = true ∧ fld y 5 1048576 = q := fun y hy ↦ hI y (List.mem_cons_of_mem _ hy)
    obtain ⟨⟨iha, ihr⟩, ihp, ihq⟩ := steps_loopRet h0 hp hG hpo hlp hslp hslx hst hI' ha hr
    have hob := steps_obl h0 hp hG hpo hst hI'
    have hcell : ∀ {sl : ℕ → Option (ℕ × ℕ)} {w : ℕ → E}, SlotOk S.σ sl w → ∀ {cc : CCell} {lv v off : ℕ} {e : Ex},
        sigCellX sl cc lv v off (fld x 25 18446744073709551616) (.wit (fld x 25 18446744073709551616)) = some e →
        CellChk g.T q lv (fld x 89 1048576) v off (fld x 25 18446744073709551616) = true → ExObl g.T S q e →
        S.W q (cc.addrW w) := by
      intro sl w hsl cc lv v off e he hc hob
      have hval := sigCellX_valW h0 hG.E hsl he hc fun _ fl he' ↦ by rw [he'] at hob; exact hob.1
      have hw : S.Hd (.w (dec g.T (fld x 25 18446744073709551616))) q := by
        rcases sigCellX_cases he with ⟨-, -, fl, -, -, rfl⟩ | ⟨-, -, rfl⟩
        exacts [hob.2, hob]
      rw [CCell.addrW, ← hval, ← CCell.addrW, ← addr_eq]
      exact hw
    have keep : cu1 = cu → LoopNeed S q wp wx ei cu ∧ cuE.pp = cu.pp ∧ cuE.qa = cu.qa := fun he ↦ by
      subst he; exact ⟨⟨iha, ihr⟩, ihp, ihq⟩
    cases one_view ho with
    | stmt _ _ _ hss h =>
      cases hss
      cases stmtItem_view h with
      | ret _ hl => rw [hlp] at hl; cases hl
      | loopRet _ hl hv =>
        rw [hlp] at hl
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hl)
        cases hv with
        | @pt s' pa sl e hpa hk _ _ hs he =>
          rw [Cur.setPa_eq] at iha ihp ihq
          refine ⟨⟨fun y hy ↦ ?_, ihr⟩, ihp, ihq⟩
          rw [hpa] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · have hdl := def_load (item_k hx.1 hk (by omega))
            simp only [dLoad, natSeq_eq, Bool.and_eq_true] at hdl
            rcases hs with rfl | ⟨he1, hn, rfl⟩
            · exact .inl (hcell hslp he (hx.2 ▸ hdl.1) hob)
            · exact .inr ⟨he1, hn, hcell hslx he (hx.2 ▸ hdl.1) hob⟩
          · exact iha y hy
        | @run s' ra sl e hpa hra hk _ hs he =>
          rw [Cur.setRa_eq] at ihr ihp ihq
          refine ⟨⟨iha, fun y hy ↦ ?_⟩, ihp, ihq⟩
          rw [hra] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · have hd := hx.2 ▸ def_run (item_k hx.1 hk (by omega))
            rcases hs with rfl | ⟨he1, hn, rfl⟩
            · obtain ⟨hb, hl, hh, hw⟩ := sigRun_valW h0 hG.E hslp he hd hob
              exact .inl fun z hz ↦ hw z ((runSet_congr hb hl hh).mpr hz)
            · obtain ⟨hb, hl, hh, hw⟩ := sigRun_valW h0 hG.E hslx he hd hob
              exact .inr (.inl ⟨he1, hn, fun z hz ↦ hw z ((runSet_congr hb hl hh).mpr hz)⟩)
          · exact ihr y hy
        | @acc s' ra e hpa hra hk _ _ hlo hhi hnb he =>
          rw [Cur.setRa_eq] at ihr ihp ihq
          refine ⟨⟨iha, fun y hy ↦ ?_⟩, ihp, ihq⟩
          rw [hra] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · have hdl := def_load (item_k hx.1 hk (by omega))
            simp only [dLoad, natSeq_eq, Bool.and_eq_true] at hdl
            exact .inr (.inr ⟨hlo, hhi, hnb, hcell hslp he (hx.2 ▸ hdl.1) hob⟩)
          · exact ihr y hy
      | load h1 => cases h1
      | loadW h1 => cases h1
      | log2 h1 => cases h1
      | mul h1 => cases h1
      | copy h1 => rcases h1 with h1 | h1 <;> cases h1
      | const h1 => cases h1
      | add h1 => cases h1
      | hint h1 => cases h1
      | call h1 => cases h1
      | callIf h1 => cases h1
    | _ => exact keep rfl

/-! ## The path at the tail -/

theorem valW_noSlot0 {c : CCell} (hc : noSlot0 c = true) {w w' : ℕ → E} (h : ∀ b, b ≠ 0 → w b = w' b) :
    c.valW w = c.valW w' := valW_congr fun b hb ↦ h _ fun e ↦ by
  have := List.all_eq_true.mp hc b hb
  simp [e] at this

theorem idx_noSlot0 {i : CIdx} (hi : noSlot0I i = true) {w w' : ℕ → E} (h : ∀ b, b ≠ 0 → w b = w' b) :
    (idxC i).valW w = (idxC i).valW w' := by
  cases i with
  | num n => rfl
  | val v =>
    rw [idxC, valW_baseC, valW_baseC]
    exact h v fun e ↦ by rw [e] at hi; cases hi
  | mono c => exact valW_noSlot0 hi h

theorem set_noSlot0 {r : CRun} (hr : noSlot0R r = true) {w w' : ℕ → E} (h : ∀ b, b ≠ 0 → w b = w' b) {x : K} :
    r.Set w x ↔ r.Set w' x := by
  simp only [noSlot0R, Bool.and_eq_true] at hr
  exact runSet_congr (valW_noSlot0 hr.1.1 h) (idx_noSlot0 hr.1.2 h) (idx_noSlot0 hr.2 h)

end

end LeanVM.Guest.CoreMode.HLoc
