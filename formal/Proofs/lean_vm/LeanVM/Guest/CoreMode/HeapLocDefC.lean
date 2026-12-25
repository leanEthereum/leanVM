/-
  LeanVM.Guest.CoreMode.HeapLocDefC

  The rows a call of the lean heap walk defines hold after it: its callee's guarantee cells and runs, its returned
  words' monomials; with the atoms', every defined row (`rows_ok`'s `hdef`).
-/

module

import LeanVM.Guest.CoreMode.HeapLocCall
import LeanVM.Guest.CoreMode.HeapLocWit
public import LeanVM.Guest.CoreMode.HeapLocDef
import LeanVM.Guest.CoreMode.HeapLocFact

/-!
# Rows defined by calls

At a call `call f args rets` that runs, the callee's guarantees at the call's slots are written after it, and its
returned words are the callee's monomials (`EvM`, where the calls before have them). So the rows its items define
hold from the next position: a guarantee cell (`W`, kind 7), a returned word's monomial (`E`, kind 20), a guarantee
run (`R`, kind 21 after kind 19). At a conditional call, a guarantee run whose bounds are the guard's operands
(`R`): the call entered, the callee guarantees it; not entered, its bounds are one word. At a return, a frame run
cell guaranteed at return (`W`, `ret_def`), written once the path has run it. `def_ok`: every defined row.
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Local
open LeanVM.Guest.Exec (natSeq_eq)

@[expose] public noncomputable section

variable {g : G} {S : Sem}

theorem dRdef_run {T : Tabs} {x p r1 c r2 r3 X : ℕ} (h : dRdef T x p r1 c r2 r3 X = true) :
    runOf T r1 = ⟨dec T c, r3, dec T (fld x 169 18446744073709551616), dec T X⟩ := by
  simp only [dRdef, Bool.and_eq_true] at h
  simp only [runOf]
  rw [beq_t h.1.1.1.1.2, beq_t h.1.1.1.2, beq_t h.1.1.2, beq_t h.1.2]

theorem dQd_run {T : Tabs} {x p r1 c r2 r3 X : ℕ} (h : dQd T x p r1 c r2 r3 X = true) :
    qrOf T r1 = ⟨dec T c, r3, dec T (fld x 169 18446744073709551616), dec T X⟩ ∧
      lane T.Q (6 * r1 + 4) = fld x 149 1048576 := by
  simp only [dQd, Bool.and_eq_true] at h
  simp only [qrOf]
  rw [beq_t h.1.1.1.1.1.2, beq_t h.1.1.1.1.2, beq_t h.1.1.1.2, beq_t h.1.1.2]
  exact ⟨rfl, beq_t h.1.2⟩

/-- **A pointer run a call guarantees** (`postPR`), instantiated at its slots, its offsets `[0, rngGot offs)`, is
written where its guarantees are. -/
theorem ptrRun_of_post {rd : Reader} {σ : Val} {W : K → Prop} {G : HSig} {ws : List E}
    (hW : ∀ x, PostSet rd G ws x → W x) {s' : CRun} {offs : List ℕ} (hs' : (s', offs) ∈ G.postPR) {R : PRun}
    (hS : R.stride = s'.stride) (hb : R.base.valW (vw σ) = s'.base.valW (slotW ws))
    (hl : R.lo.valW (vw σ) = (idxC s'.lo).valW (slotW ws)) (hh : R.hi.valW (vw σ) = (idxC s'.hi).valW (slotW ws)) :
    (HFact.ptrRun R (List.range (rngGot offs))).Holds rd W σ := fun a ha x hx ↦
  hW x (.inr (.inl (.inr ⟨(s', offs), hs', a, by rw [CRun.Set, ← hS]; exact (runSet_congr hb hl hh).mp ha,
    ptrSet_mono (fun o ho ↦ rngGot_mem (List.mem_range.mp ho)) hx⟩)))

theorem sigCellX_fac_ne {sl : ℕ → Option (ℕ × ℕ)} {cc : CCell} {lv v off c : ℕ} {nx : Ex} {fl : List (ℕ × ℕ × ℕ)}
    (h : sigCellX sl cc lv v off c nx = some (.fac fl cc.off c nx)) (hlv : lv = 2) : fl ≠ [] := by
  rcases sigCellX_cases h with ⟨-, -, fl', hne, -, he⟩ | ⟨h2, -, -⟩
  · cases he; exact hne
  · exact absurd hlv h2

/-- The call event at a run position is among those before the next one: its callee's returned words and
equations at return. -/
theorem evM_call (hS : S.Ok) {q : ℕ} {f : FnId} {args rets : List V} {c : Ctx}
    (hat : S.At q (.call f args rets) c) (hr : S.Runs q) (hm : S.HM (q + 1)) :
    EvM S.sigOf S.rd S.σ (.call f args rets) :=
  hm _ (mem_before (mem_walkP hat hr (walkP_ne_stuck hS.ns) (e := .call f args rets) rfl) (Nat.lt_succ_self q))

/-- **The row a call's item defines holds after it.** -/
theorem call_def (W : Wk g S.ss) (hS : S.Ok) (h0 : B0 g.T) (hp : prodsOk g.T = true) (hnW : g.T.nW ≤ 1048575)
    (hsig : g.sigOf = S.sigOf) (hres : ∀ r ∈ g.res, r.Holds S.σ) (hroot : ∀ cd ∈ g.root, cd.Holds S.σ) {i r q : ℕ}
    {f : FnId} {args rets : List V} {c : Ctx} (hi : i ≤ 7)
    (hrc : r < cnt g.T i) (hd : DefAt W i r q (.call f args rets) c) (hG : GoodAt g.T S q) (hr : S.Runs q)
    (hm : S.HM (q + 1)) : S.Hd (rowF g.T i r) (q + 1) := by
  obtain ⟨hat, fs, cn1, cu1, ex1, x, cn2, cu2, ex2, L1, L2, cnE, cuE, hin, hx, hL1, hL2, hxq, hpa, ho, e1, e2, hst, h11,
    h13, h16, h9, h10⟩ := hd
  have hIx := W.hI x hx
  have hev := evM_call hS hat hr hm
  have hRM := hev.1
  rw [← hsig] at hRM
  have hsl := slotOk_call S.σ hRM
  have hW : ∀ y, PostSet S.rd (g.sigOf f) ((args ++ rets).map S.σ) y → S.W (q + 1) y := fun y hy ↦
    .inl (wAt_call hat hr hS.ns (by rw [← hsig]; exact hy))
  have hI1 : ∀ y ∈ L1, item g.T y = true ∧ fld y 5 1048576 = q := fun y hy ↦ ⟨W.hI y (hL1 y hy).1, (hL1 y hy).2⟩
  have hI2 : ∀ y ∈ L2, item g.T y = true ∧ fld y 5 1048576 = q := fun y hy ↦ ⟨W.hI y (hL2 y hy).1, (hL2 y hy).2⟩
  cases one_view ho with
  | wit => omega
  | witR => omega
  | witQ => omega
  | pts => omega
  | runs => omega
  | ptsP => omega
  | ptsQ => omega
  | mem => omega
  | cells => omega
  | facEnd => omega
  | facMid => omega
  | src => omega
  | fact hk => exact absurd hk h11
  | base hk => exact absurd hk h13
  | eqn hk hlv => exact absurd hlv (h9 hk)
  | sel hk hlv => exact absurd hlv (h10 hk)
  | joinW hk => exact absurd hk h16
  | joinR hk => exact absurd hk h16
  | rdef hk h25 hc0 hS' hlo hhi _ =>
    obtain rfl := bump_idx (bump_r cn1) hi (by rw [e1, e2])
    obtain rfl : fld x 89 1048576 = r := h25.trans e1
    have hex := path_call (P := fun R ↦ (HFact.run R).Holds S.rd (S.W (q + 1)) S.σ) (Pq := fun _ _ ↦ True) h0 hp
      hG.E hsl (fun s' hs' _ hR hb hl hh ↦ run_of_post hW hs' hR hb hl hh) (fun _ _ _ _ _ _ _ _ ↦ trivial) hpa hI1
    have h := def_rdef (item_k hIx hk (by omega))
    show (HFact.run (runOf g.T (fld x 89 1048576))).Holds S.rd (S.W (q + 1)) S.σ
    rw [dRdef_run h, hc0, hS', hlo, hhi]
    exact hex
  | qdef hk h25 hc0 hS' hlo hhi hk' _ =>
    obtain rfl := bump_idx (bump_q cn1) hi (by rw [e1, e2])
    obtain rfl : fld x 89 1048576 = r := h25.trans e1
    have hex := path_call (P := fun _ ↦ True)
      (Pq := fun R k ↦ (HFact.ptrRun R (List.range k)).Holds S.rd (S.W (q + 1)) S.σ) h0 hp hG.E hsl
      (fun _ _ _ _ _ _ _ ↦ trivial) (fun s' offs hs' _ hR hb hl hh ↦ ptrRun_of_post hW hs' hR hb hl hh) hpa hI1
    obtain ⟨hq, hn⟩ := dQd_run (def_qd (item_k hIx hk (by omega)))
    show (HFact.ptrRun (qrOf g.T (fld x 89 1048576)) (List.range (lane g.T.Q (6 * fld x 89 1048576 + 4)))).Holds
      S.rd (S.W (q + 1)) S.σ
    rw [hq, hn, hc0, hS', hlo, hhi, hk']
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
      | postQ => omega
      | deadW hk hlv =>
        exact (dead_false h0 hG (dDead_parts (def_dead (hxq ▸ item_k hIx hk (by omega)) (by omega))).1).elim
      | deadR hk hlv =>
        exact (dead_false h0 hG (dDead_parts (def_dead (hxq ▸ item_k hIx hk (by omega)) (by omega))).1).elim
      | drun hk _ h89 =>
        obtain rfl := bump_idx (bump_r cn1) hi (by rw [e1, e2])
        obtain rfl : fld x 89 1048576 = r := h89.trans e1
        have hpo : PathOk g S fs :=
          ⟨fun cd hcd ↦ (List.mem_append.mp hcd).elim (hroot cd) (pathOf_ok hin hr cd), hres⟩
        have hob := steps_obl h0 hp hG hpo hst (gd_zero S) hI2
        have h := def_rdef (item_k hIx hk (by omega))
        show (HFact.run (runOf g.T (fld x 89 1048576))).Holds S.rd (S.W (q + 1)) S.σ
        rw [dRdef_run h]
        exact hob.1.mono (Nat.le_succ q)
      | @postP s' offs fb e _ hk hsk hJ h85 _ he hv1 =>
        obtain rfl := bump_idx (bump_pf cn1) hi (by rw [e1, e2])
        obtain rfl : fld x 149 1048576 = r := h85.trans e1
        have hs' : (s', offs) ∈ (g.sigOf f).postP := (path_cur hpa).fb _ (skipTo_mem hsk).1
        have hd := def_pfd (item_k hIx hk (by omega)) hv1
        simp only [dPfd, natSeq_eq, Bool.and_eq_true] at hd
        obtain ⟨⟨⟨⟨hc, -⟩, hcl⟩, hJl⟩, -⟩ := hd
        have hval := sigCellX_valW h0 hG.E hsl he (hxq ▸ (siteCell_eq .. ▸ hc)) fun h2 fl hfl ↦ by
          subst hfl
          exact (steps_fac hp hG.E (sigCellX_fac_ne he h2) hst hI2).1
        show (pfOf g.T (fld x 149 1048576)).Holds S.rd (S.W (q + 1)) S.σ
        intro y hy
        rw [beq_t hcl, beq_t hJl, hJ, addr_eq, CCell.addrW, hval] at hy
        exact hW y (.inr (.inl (.inl ⟨(s', offs), hs',
          ptrSet_mono (fun o ho ↦ rngGot_mem (List.mem_range.mp ho)) hy⟩)))
      | @eqd a b e _ hk hv1 hab hb hJ h85 _ he =>
        obtain rfl := bump_idx (bump_eq cn1) hi (by rw [e1, e2])
        obtain rfl : fld x 149 1048576 = r := h85.trans e1
        have hd := def_eqd (item_k hIx hk (by omega)) hv1
        simp only [dEqd, natSeq_eq, Bool.and_eq_true] at hd
        obtain ⟨⟨⟨⟨⟨hc, hJl⟩, -⟩, hca⟩, hcb⟩, -⟩ := hd
        have hval := sigCellX_valW h0 hG.E hsl he (hxq ▸ (siteCell_eq .. ▸ hc)) fun h2 fl hfl ↦ by
          subst hfl
          exact (steps_fac hp hG.E (sigCellX_fac_ne he h2) hst hI2).1
        rw [nth_eq] at hab
        have heq : a.valW (slotW ((args ++ rets).map S.σ)) = b.valW (slotW ((args ++ rets).map S.σ)) :=
          hev.2.2 (a, b) (hsig ▸ List.mem_of_getElem? hab)
        show (dec g.T (lane g.T.EQ (3 * fld x 149 1048576))).valW (vw S.σ) =
          (dec g.T (lane g.T.EQ (3 * fld x 149 1048576 + 1))).valW (vw S.σ)
        rw [beq_t hca, beq_t hcb, hval, dec_const h0 (blt_t hJl), hJ, heq, valW_const]
        obtain ⟨bb, bo⟩ := b
        cases hb
        exact valW_const bo
      | @post s' pb e _ hk hsk _ h85 _ hY0 he =>
        obtain rfl := bump_idx (bump_w cn1) hi (by rw [e1, e2])
        obtain rfl : fld x 149 1048576 = r := h85.trans e1
        have hs' : s' ∈ (g.sigOf f).post := (path_cur hpa).pb _ (skipTo_mem hsk).1
        have hdl := def_load (item_k hIx hk (by omega))
        simp only [dLoad, natSeq_eq, Bool.and_eq_true, Bool.or_eq_true] at hdl
        obtain ⟨⟨⟨hc, hw⟩, -⟩, -⟩ := hdl
        obtain ⟨hrow, hvl⟩ : lane g.T.W (3 * fld x 149 1048576) = fld x 25 18446744073709551616 ∧
            lane g.T.W (3 * fld x 149 1048576 + 2) = fld x 305 18446744073709551616 := by
          rcases hw with hw | hw
          · exact absurd (beq_t hw) (by have : fld x 149 1048576 < g.T.nW := hrc; omega)
          · exact ⟨beq_t hw.1.1.2, beq_t hw.2⟩
        have hval := sigCellX_valW h0 hG.E hsl he (hxq ▸ hc) fun h2 fl hfl ↦ by
          subst hfl
          exact (steps_fac hp hG.E (sigCellX_fac_ne he h2) hst hI2).1
        show (HFact.wv (dec g.T (lane g.T.W (3 * fld x 149 1048576))) (lane g.T.W (3 * fld x 149 1048576 + 2))).Holds
          S.rd (S.W (q + 1)) S.σ
        rw [hrow, hvl, hY0]
        refine ⟨?_, fun k hk ↦ absurd hk (by omega)⟩
        rw [addr_eq, CCell.addrW, hval]
        exact hW _ (.inl (.inl ⟨s', hs', rfl⟩))
      | @retM j s' mb v e _ hk hsk hnth h25 _ hvJ he =>
        obtain rfl := bump_idx (bump_e cn1) hi (by rw [e1, e2])
        obtain rfl : fld x 89 1048576 = r := h25.trans e1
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
        show (envOf g.T (fld x 89 1048576)).Holds S.rd (S.W (q + 1)) S.σ
        unfold envOf
        refine HFact.env_of_valW ?_
        rw [beq_t hJ, beq_t hcell, hval]
        exact hret
    | load h1 => cases h1
    | loadW h1 => cases h1
    | loadE h1 => cases h1
    | log2 h1 => cases h1
    | mul h1 => cases h1
    | copy h1 => rcases h1 with h1 | h1 <;> cases h1
    | const h1 => cases h1
    | add h1 => cases h1
    | hint h1 => cases h1
    | callIf h1 => cases h1
    | ret h1 => cases h1
    | loopRet h1 => cases h1

/-- **A run with bounds of one word is written**: it has no cell. -/
theorem run_empty {rd : Reader} {σ : Val} {W : K → Prop} {R : PRun}
    (h : R.lo.valW (vw σ) = R.hi.valW (vw σ)) : (HFact.run R).Holds rd W σ := by
  rintro x ⟨ylo, yhi, j, h1, h2, h3, h4, -⟩
  rw [h, h2] at h1
  cases h1
  omega

/-- **A pointer run with bounds of one word is written**: it has no cell. -/
theorem ptrRun_empty {rd : Reader} {σ : Val} {W : K → Prop} {R : PRun} {offs : List ℕ}
    (h : R.lo.valW (vw σ) = R.hi.valW (vw σ)) : (HFact.ptrRun R offs).Holds rd W σ := by
  rintro a ⟨ylo, yhi, j, h1, h2, h3, h4, -⟩
  rw [h, h2] at h1
  cases h1
  omega

/-- **The row a conditional call's item defines holds after it**: a guarantee run with the guard's operands as
bounds. -/
theorem callIf_def (W : Wk g S.ss) (hS : S.Ok) (h0 : B0 g.T) (hp : prodsOk g.T = true) (hsig : g.sigOf = S.sigOf)
    {i r q : ℕ} {cv : V} {f : FnId} {args : List V} {c : Ctx} (hi : i ≤ 7)
    (hd : DefAt W i r q (.callIf cv f args) c) (hG : GoodAt g.T S q) (hr : S.Runs q) :
    S.Hd (rowF g.T i r) (q + 1) := by
  obtain ⟨hat, fs, cn1, cu1, ex1, x, cn2, cu2, ex2, L1, L2, cnE, cuE, -, hx, hL1, -, hxq, hpa, ho, e1, e2, -, h11,
    h13, h16, h9, h10⟩ := hd
  have hIx := W.hI x hx
  have hI1 : ∀ y ∈ L1, item g.T y = true ∧ fld y 5 1048576 = q := fun y hy ↦ ⟨W.hI y (hL1 y hy).1, (hL1 y hy).2⟩
  cases one_view ho with
  | wit => omega
  | witR => omega
  | witQ => omega
  | pts => omega
  | runs => omega
  | ptsP => omega
  | ptsQ => omega
  | mem => omega
  | cells => omega
  | facEnd => omega
  | facMid => omega
  | src => omega
  | fact hk => exact absurd hk h11
  | base hk => exact absurd hk h13
  | eqn hk hlv => exact absurd hlv (h9 hk)
  | sel hk hlv => exact absurd hlv (h10 hk)
  | joinW hk => exact absurd hk h16
  | joinR hk => exact absurd hk h16
  | qdef hk h25 hc0 hS' hlo hhi hk' _ =>
    obtain rfl := bump_idx (bump_q cn1) hi (by rw [e1, e2])
    obtain rfl : fld x 89 1048576 = r := h25.trans e1
    have hex := (path_callIf (P := fun _ ↦ True)
      (Pq := fun R k ↦ (HFact.ptrRun R (List.range k)).Holds S.rd (S.W (q + 1)) S.σ) h0 hp hG
      (slotOk_arg S.σ args []) (fun _ _ _ _ _ _ _ _ ↦ trivial) (fun s' offs hs' R hR hb hl hh hsum ↦ ?_) rfl hpa
      hI1).2
    · obtain ⟨hq, hn⟩ := dQd_run (def_qd (item_k hIx hk (by omega)))
      show (HFact.ptrRun (qrOf g.T (fld x 89 1048576)) (List.range (lane g.T.Q (6 * fld x 89 1048576 + 4)))).Holds
        S.rd (S.W (q + 1)) S.σ
      rw [hq, hn, hc0, hS', hlo, hhi, hk']
      exact hex
    · by_cases h0' : S.σ cv = 0
      · exact ptrRun_empty (char2_eq (hsum ▸ h0'))
      · refine ptrRun_of_post (fun y hy ↦ ?_) hs' hR hb hl hh
        have hev : EvAt S.σ (.callIf cv f args) (.call f args []) := .inr (by simp [h0'])
        have hy' : PostSet S.rd (S.sigOf f) ((args ++ []).map S.σ) y := by
          rw [← hsig, List.append_nil]; rw [List.append_nil] at hy; exact hy
        exact .inl (wAt_after hat hr hS.ns hev hy')
  | rdef hk h25 hc0 hS' hlo hhi _ =>
    obtain rfl := bump_idx (bump_r cn1) hi (by rw [e1, e2])
    obtain rfl : fld x 89 1048576 = r := h25.trans e1
    have hex := (path_callIf (P := fun R ↦ (HFact.run R).Holds S.rd (S.W (q + 1)) S.σ) (Pq := fun _ _ ↦ True) h0 hp hG
      (slotOk_arg S.σ args []) (fun s' hs' R hR hb hl hh hsum ↦ ?_) (fun _ _ _ _ _ _ _ _ _ ↦ trivial) rfl hpa hI1).2
    · have h := def_rdef (item_k hIx hk (by omega))
      show (HFact.run (runOf g.T (fld x 89 1048576))).Holds S.rd (S.W (q + 1)) S.σ
      rw [dRdef_run h, hc0, hS', hlo, hhi]
      exact hex
    · by_cases h0' : S.σ cv = 0
      · exact run_empty (char2_eq (hsum ▸ h0'))
      · refine run_of_post (fun y hy ↦ ?_) hs' hR hb hl hh
        have hev : EvAt S.σ (.callIf cv f args) (.call f args []) := .inr (by simp [h0'])
        have hy' : PostSet S.rd (S.sigOf f) ((args ++ []).map S.σ) y := by
          rw [← hsig, List.append_nil]; rw [List.append_nil] at hy; exact hy
        exact .inl (wAt_after hat hr hS.ns hev hy')
  | stmt _ _ _ hs h' =>
    have hv := stmtItem_view h'
    clear h'
    cases hs
    cases hv with
    | callIf h1 hc =>
      cases h1
      cases hc with
      | pre h => rw [preV_cn h] at e2; omega
      | sum =>
        have := bump_idx (bump_s cn1 _) hi (by rw [e1, e2])
        omega
      | run => omega
      | runQ => omega
    | load h1 => cases h1
    | loadW h1 => cases h1
    | loadE h1 => cases h1
    | log2 h1 => cases h1
    | mul h1 => cases h1
    | copy h1 => rcases h1 with h1 | h1 <;> cases h1
    | const h1 => cases h1
    | add h1 => cases h1
    | hint h1 => cases h1
    | call h1 => cases h1
    | ret h1 => cases h1
    | loopRet h1 => cases h1

/-- **The row a return's item defines holds there**: a frame run cell guaranteed at return (`fasItem`), written
once the path has run the return. -/
theorem ret_def (W : Wk g S.ss) (hp : prodsOk g.T = true) (hnW : g.T.nW ≤ 1048575) (hfas : g.fas = S.H.fas)
    {i r q : ℕ} {vs : List V} {c : Ctx} (hi : i ≤ 7) (hrc : r < cnt g.T i) (hd : DefAt W i r q (.ret vs) c)
    (hE : GoodE g.T S q) (hr : S.Runs q) : i = 0 ∧ S.Hd (rowF g.T i r) q := by
  obtain ⟨hat, fs, cn1, cu1, ex1, x, cn2, cu2, ex2, L1, L2, cnE, cuE, -, hx, hL1, -, hxq, hpa, ho, e1, e2, -, h11,
    h13, h16, h9, h10⟩ := hd
  have hIx := W.hI x hx
  have hI1 : ∀ y ∈ L1, item g.T y = true ∧ fld y 5 1048576 = q := fun y hy ↦ ⟨W.hI y (hL1 y hy).1, (hL1 y hy).2⟩
  have hs1 : ∀ f args rets, Stmt.ret vs ≠ .call f args rets := fun _ _ _ h ↦ by cases h
  have hs2 : ∀ cv f args, Stmt.ret vs ≠ .callIf cv f args := fun _ _ _ h ↦ by cases h
  cases one_view ho with
  | wit => omega
  | witR => omega
  | witQ => omega
  | pts => omega
  | runs => omega
  | ptsP => omega
  | ptsQ => omega
  | mem => omega
  | cells => omega
  | facEnd => omega
  | facMid => omega
  | src => omega
  | fact hk => exact absurd hk h11
  | base hk => exact absurd hk h13
  | eqn hk hlv => exact absurd hlv (h9 hk)
  | sel hk hlv => exact absurd hlv (h10 hk)
  | joinW hk => exact absurd hk h16
  | joinR hk => exact absurd hk h16
  | rdef => exact (path_noCall (S := S) (P := fun _ ↦ False) (Pq := fun _ _ ↦ True) hp hE hs1 hs2 hpa hI1).elim
  | qdef => exact (path_noCall (S := S) (P := fun _ ↦ True) (Pq := fun _ _ ↦ False) hp hE hs1 hs2 hpa hI1).elim
  | stmt _ _ _ hss h' =>
    cases hss
    cases stmtItem_view h' with
    | ret _ _ h =>
      cases h with
      | @fas kp j hk _ hz hlv h109 h129 h85 _ hY =>
        obtain rfl := bump_idx (bump_w cn1) hi (by rw [e1, e2])
        obtain rfl : fld x 149 1048576 = r := h85.trans e1
        subst hxq
        have hl := defW_load hE (item_k hIx hk (by omega)) hlv
        obtain ⟨-, hc, -, hv⟩ := hl.2 (by have : fld x 149 1048576 < g.T.nW := hrc; omega)
        refine ⟨rfl, ?_⟩
        show (HFact.wv (dec g.T (lane g.T.W (3 * fld x 149 1048576))) (lane g.T.W (3 * fld x 149 1048576 + 2))).Holds
          S.rd (S.W (fld x 5 1048576)) S.σ
        rw [hc, hv, hY]
        refine ⟨.inr ⟨⟨_, le_rfl, vs, c, hat, hr⟩, (kp, j), ?_, ?_⟩, fun k hk ↦ absurd hk (by omega)⟩
        · exact hfas ▸ fasAt_mem hz
        · rw [hl.1, h109, h129]
      | pre h => rw [preV_cn h] at e2; omega
      | eq => have := bump_idx (bump_k cn1 _) hi (by rw [e1, e2]); omega
      | retM => omega
      | pb => omega
      | rb => omega
    | loopRet _ _ h => rw [loopRetV_cn h] at e2; omega
    | load h1 => cases h1
    | loadW h1 => cases h1
    | loadE h1 => cases h1
    | log2 h1 => cases h1
    | mul h1 => cases h1
    | copy h1 => rcases h1 with h1 | h1 <;> cases h1
    | const h1 => cases h1
    | add h1 => cases h1
    | hint h1 => cases h1
    | call h1 => cases h1
    | callIf h1 => cases h1

/-- **No row is defined at a branch.** -/
theorem noDef (hp : prodsOk g.T = true) {i r q : ℕ} {s : Stmt} {c : Ctx} (hs : ∀ a, s ≠ .atom a)
    (hs1 : ∀ f args rets, s ≠ .call f args rets) (hs2 : ∀ cv f args, s ≠ .callIf cv f args)
    (hs3 : ∀ vs, s ≠ .ret vs) (W : Wk g S.ss) (hd : DefAt W i r q s c) (hG : GoodAt g.T S q) : False := by
  obtain ⟨hat, fs, cn1, cu1, ex1, x, cn2, cu2, ex2, L1, L2, cnE, cuE, -, hx, hL1, -, hxq, hpa, ho, e1, e2, -, h11,
    h13, h16, h9, h10⟩ := hd
  have hI1 : ∀ y ∈ L1, item g.T y = true ∧ fld y 5 1048576 = q := fun y hy ↦ ⟨W.hI y (hL1 y hy).1, (hL1 y hy).2⟩
  cases one_view ho with
  | wit => omega
  | witR => omega
  | witQ => omega
  | pts => omega
  | runs => omega
  | ptsP => omega
  | ptsQ => omega
  | mem => omega
  | cells => omega
  | facEnd => omega
  | facMid => omega
  | src => omega
  | fact hk => exact absurd hk h11
  | base hk => exact absurd hk h13
  | eqn hk hlv => exact absurd hlv (h9 hk)
  | sel hk hlv => exact absurd hlv (h10 hk)
  | joinW hk => exact absurd hk h16
  | joinR hk => exact absurd hk h16
  | rdef => exact path_noCall (S := S) (P := fun _ ↦ False) (Pq := fun _ _ ↦ True) hp hG.E hs1 hs2 hpa hI1
  | qdef => exact path_noCall (S := S) (P := fun _ ↦ True) (Pq := fun _ _ ↦ False) hp hG.E hs1 hs2 hpa hI1
  | stmt _ _ _ hss h' =>
    cases hss
    cases stmtItem_view h' with
    | ret h1 => exact hs3 _ h1
    | loopRet h1 => exact hs3 _ h1
    | load h1 => exact hs _ h1
    | loadW h1 => exact hs _ h1
    | loadE h1 => exact hs _ h1
    | log2 h1 => exact hs _ h1
    | mul h1 => exact hs _ h1
    | copy h1 => rcases h1 with h1 | h1 <;> exact hs _ h1
    | const h1 => exact hs _ h1
    | add h1 => exact hs _ h1
    | hint h1 => exact hs _ h1
    | call h1 => exact hs1 _ _ _ h1
    | callIf h1 => exact hs2 _ _ _ h1

/-- **Every row a statement defines holds after it** (`rows_ok`'s `hdef`). -/
theorem def_ok (W : Wk g S.ss) (hS : S.Ok) (hgw : GwOk g.own S.rd S.σ) (hpw : g.pows.Ok) (h0 : B0 g.T)
    (hp : prodsOk g.T = true) (hnW : g.T.nW ≤ 1048575) (hsig : g.sigOf = S.sigOf) (hfas : g.fas = S.H.fas)
    (hres : ∀ r ∈ g.res, r.Holds S.σ) (hroot : ∀ cd ∈ g.root, cd.Holds S.σ)
    {i r q : ℕ} {s : Stmt} {c : Ctx} (hi : i ≤ 7) (hrc : r < cnt g.T i) (hd : DefAt W i r q s c)
    (hG : GoodAt g.T S q) (hr : S.Runs q) (hm : S.HM (q + 1)) : S.Hd (rowF g.T i r) (q + 1) := by
  cases s with
  | atom a => exact atom_def W hS hgw hpw h0 hp hi hd hG hr
  | call f args rets => exact call_def W hS h0 hp hnW hsig hres hroot hi hrc hd hG hr hm
  | callIf cv f args => exact callIf_def W hS h0 hp hsig hi hd hG hr
  | ret vs => exact (ret_def W hp hnW hfas hi hrc hd hG.E hr).2.mono (Nat.le_succ q)
  | _ => exact (noDef hp (fun _ h ↦ by cases h) (fun _ _ _ h ↦ by cases h) (fun _ _ _ h ↦ by cases h)
      (fun _ h ↦ by cases h) W hd hG).elim

end

end LeanVM.Guest.CoreMode.HLoc
