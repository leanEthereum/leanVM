/-
  LeanVM.Guest.CoreMode.HeapLocDefC

  The rows a call of the lean heap walk defines hold after it: its callee's guarantee cells and runs, its returned
  words' monomials; with the atoms', every defined row (`rows_ok`'s `hdef`).
-/

module

public import LeanVM.Guest.CoreMode.HeapLocCall

/-!
# Rows defined by calls

At a call `call f args rets` that runs, the callee's guarantees at the call's slots are written after it, and its
returned words are the callee's monomials (`EvM`, where the calls before have them). So the rows its items define
hold from the next position: a guarantee cell (`W`, kind 7), a returned word's monomial (`E`, kind 20), a guarantee
run (`R`, kind 21 after kind 19). At a conditional call, a guarantee run whose bounds are the guard's operands
(`R`): the call entered, the callee guarantees it; not entered, its bounds are one word. `def_ok`: every defined row.
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Local
open LeanVM.Guest.Exec (natSeq_eq)

@[expose] public noncomputable section

variable {g : G} {S : Sem}

theorem dRdef_run {T : Tabs} {x p r1 c r2 r3 X : ℕ} (h : dRdef T x p r1 c r2 r3 X = true) :
    runOf T r1 = ⟨dec T c, r3, dec T (fld x 169 18446744073709551616), dec T X⟩ := by
  simp only [dRdef, Bool.and_eq_true] at h
  simp only [runOf]
  rw [beq_t h.1.1.1.1.2, beq_t h.1.1.1.2, beq_t h.1.1.2, beq_t h.1.2]

theorem sigCellX_fac_ne {sl : ℕ → Option (ℕ × ℕ)} {cc : CCell} {lv v off c : ℕ} {nx : Ex} {fl : List (ℕ × ℕ × ℕ)}
    (h : sigCellX sl cc lv v off c nx = some (.fac fl cc.off c nx)) (hlv : lv = 2) : fl ≠ [] := by
  rcases sigCellX_cases h with ⟨-, -, fl', hne, -, he⟩ | ⟨h2, -, -⟩
  · cases he; exact hne
  · exact absurd hlv h2

/-- The call event at a run position is among those before the next one: its callee's returned words. -/
theorem evM_call (hS : S.Ok) {q : ℕ} {f : String} {args rets : List V} {c : Ctx}
    (hat : S.At q (.call f args rets) c) (hr : S.Runs q) (hm : S.HM (q + 1)) :
    RetMOk (S.sigOf f) (args.map S.σ) (rets.map S.σ) :=
  (hm _ (mem_before (mem_walkP hat hr (walkP_ne_stuck hS.ns) (e := .call f args rets) rfl) (Nat.lt_succ_self q))).1

/-- **The row a call's item defines holds after it.** -/
theorem call_def (W : Wk g S.ss) (hS : S.Ok) (h0 : B0 g.T) (hp : prodsOk g.T = true) (hnW : g.T.nW ≤ 1048575)
    (hsig : g.sigOf = S.sigOf) {i r q : ℕ} {f : String} {args rets : List V} {c : Ctx} (hi : i ≤ 4)
    (hrc : r < cnt g.T i) (hd : DefAt W i r q (.call f args rets) c) (hG : GoodAt g.T S q) (hr : S.Runs q)
    (hm : S.HM (q + 1)) : S.Hd (rowF g.T i r) (q + 1) := by
  obtain ⟨hat, fs, cn1, cu1, ex1, x, cn2, cu2, ex2, L1, L2, cnE, cuE, -, hx, hL1, hL2, hxq, hpa, ho, e1, e2, hst, h11,
    h13, h16⟩ := hd
  have hIx := W.hI x hx
  have hRM := evM_call hS hat hr hm
  rw [← hsig] at hRM
  have hsl := slotOk_call S.σ hRM
  have hW : ∀ y, PostSet S.rd (g.sigOf f) ((args ++ rets).map S.σ) y → S.W (q + 1) y := fun y hy ↦
    wAt_call hat hr hS.ns (by rw [← hsig]; exact hy)
  have hI1 : ∀ y ∈ L1, item g.T y = true ∧ fld y 5 1048576 = q := fun y hy ↦ ⟨W.hI y (hL1 y hy).1, (hL1 y hy).2⟩
  have hI2 : ∀ y ∈ L2, item g.T y = true ∧ fld y 5 1048576 = q := fun y hy ↦ ⟨W.hI y (hL2 y hy).1, (hL2 y hy).2⟩
  cases one_view ho with
  | wit => omega
  | witR => omega
  | facEnd => omega
  | facMid => omega
  | src => omega
  | fact hk => exact absurd hk h11
  | base hk => exact absurd hk h13
  | joinW hk => exact absurd hk h16
  | joinR hk => exact absurd hk h16
  | rdef hk h25 hc0 hS' hlo hhi _ =>
    obtain rfl := bump_idx (bump_r1 cn1) hi (by rw [e1, e2])
    obtain rfl : fld x 25 1048576 = r := h25.trans e1
    have hex := path_call (P := fun R ↦ (HFact.run R).Holds S.rd (S.W (q + 1)) S.σ) h0 hp hG.E hsl
      (fun s' hs' _ hR hb hl hh ↦ run_of_post hW hs' hR hb hl hh) hpa hI1
    have h := def_rdef (item_k hIx hk (by omega))
    show (HFact.run (runOf g.T (fld x 25 1048576))).Holds S.rd (S.W (q + 1)) S.σ
    rw [dRdef_run h, hc0, hS', hlo, hhi]
    exact hex
  | stmt _ _ _ hs h' =>
    have hv := stmtItem_view h'
    clear h'
    cases hs
    cases hv with
    | call h1 hc =>
      cases h1
      cases hc with
      | pre h => rw [preV_cn h] at e2; omega
      | postR => omega
      | @post s' pb e _ _ hk hsk _ h85 _ he =>
        obtain rfl := bump_idx (bump_w1 cn1) hi (by rw [e1, e2])
        obtain rfl : fld x 85 1048576 = r := h85.trans e1
        have hs' : s' ∈ (g.sigOf f).post := (path_cur hpa).pb _ (skipTo_mem hsk).1
        have hdl := def_load (item_k hIx hk (by omega))
        simp only [dLoad, natSeq_eq, Bool.and_eq_true, Bool.or_eq_true] at hdl
        obtain ⟨hc, hw⟩ := hdl
        have hrow : lane g.T.W (2 * fld x 85 1048576) = fld x 105 18446744073709551616 := by
          rcases hw with hw | hw
          · exact absurd (beq_t hw) (by have : fld x 85 1048576 < g.T.nW := hrc; omega)
          · exact beq_t hw.1.2
        have hval := sigCellX_valW h0 hG.E hsl he (hxq ▸ hc) fun h2 fl hfl ↦ by
          subst hfl
          exact (steps_fac hp hG.E (sigCellX_fac_ne he h2) hst hI2).1
        show S.W (q + 1) ((dec g.T (lane g.T.W (2 * fld x 85 1048576))).addr S.σ)
        rw [hrow, addr_eq, CCell.addrW, hval]
        exact hW _ (.inl (.inl ⟨s', hs', rfl⟩))
      | @retM j s' mb v e _ _ hk hsk hnth h25 _ hvJ he =>
        obtain rfl := bump_idx (bump_e1 cn1) hi (by rw [e1, e2])
        obtain rfl : fld x 25 1048576 = r := h25.trans e1
        have hjs : (j, s') ∈ (g.sigOf f).retM := (path_cur hpa).mb _ (skipTo_mem hsk).1
        have hdr := def_iret (item_k hIx hk (by omega))
        simp only [dRet, natSeq_eq, Bool.and_eq_true] at hdr
        obtain ⟨⟨⟨⟨hc, -⟩, hJ⟩, hcell⟩, -⟩ := hdr
        have hval := sigCellX_valW h0 hG.E (slotOk_arg S.σ args []) he (hxq ▸ hc) fun h2 fl hfl ↦ by
          subst hfl
          exact (steps_fac hp hG.E (sigCellX_fac_ne he h2) hst hI2).1
        rw [List.append_nil] at hval
        have hret := hRM j s' hjs
        rw [nth_eq] at hnth
        rw [List.getElem?_map, hnth, Option.map_some, Option.some.injEq, vIs_eq hvJ] at hret
        show (envOf g.T (fld x 25 1048576)).Holds S.rd (S.W (q + 1)) S.σ
        unfold envOf
        refine HFact.env_of_valW ?_
        rw [beq_t hJ, beq_t hcell, hval]
        exact hret
    | load h1 => cases h1
    | loadW h1 => cases h1
    | log2 h1 => cases h1
    | mul h1 => cases h1
    | copy h1 => rcases h1 with h1 | h1 <;> cases h1
    | const h1 => cases h1
    | add h1 => cases h1
    | hint h1 => cases h1
    | callIf h1 => cases h1
    | ret h1 => cases h1
    | loopRet h1 => cases h1

end

end LeanVM.Guest.CoreMode.HLoc
