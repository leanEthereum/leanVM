/-
  LeanVM.Guest.CoreMode.HeapLocSound

  A body the lean heap check accepts meets the heap check's interface (`HeapCSpec`).
-/

module

import LeanVM.Guest.CoreMode.HeapLocReads
public import LeanVM.Guest.CoreMode.HeapLocBody
import LeanVM.Guest.CoreMode.HeapCSplit
import LeanVM.Guest.CoreMode.HeapCRet
public import LeanVM.Guest.CoreMode.HeapCSpec
import LeanVM.Guest.CoreMode.HeapLocFact
import LeanVM.Guest.CoreMode.HeapLocSpec
import LeanVM.Guest.Bridge.Track
import LeanVM.Guest.Memory.StaticSound

/-!
# `okBody` meets `HeapCSpec`

On a returning path of a body `okBody` accepts (walked as `bodyC`), its events holding: every event's needs are
written before it (`reads_of`: a load's read, a `log2Ceil`'s heap bits, a call's or an entered conditional call's
preconditions), and the guarantees, those over values included, the returned words' monomials and the equations hold
at return (`ret_of`), the guarantees written by the events or among the frame run cells (`FAW`, `fax_faw`).
`okBody_spec`: `HeapCSpec`; `okSplit_spec`, a body split at a selector, by its arms (`HeapCSpec.of_arms`);
`okSel_spec`, a body checked arm by arm at a dispatch's selector, the certificate shared: each arm's walk from the root
`arm x r` (`okArm_spec`, `reads_of` and `ret_of` from the root's conditions), the dispatch running (`selRuns_sel`).
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Local
open LeanVM.Guest.Exec (natSeq_eq PowTree)

@[expose] public noncomputable section

/-! ## The needs a statement's items take -/

theorem call_pre_view {g : G} {q : ℕ} {f : FnId} {args rets : List V} {c : Ctx} :
    ∀ cn cu x cn' cu' e, stmtItem g q (.call f args rets) c cn cu x (x % 32) = some (cn', cu', e) →
      PreV (gSlot args (gargsOf g.ga f args)) cn cu x (x % 32) cn' cu' e ∨ cu.done = true ∨
        (cu'.pa = cu.pa ∧ cu'.ra = cu.ra ∧ cu'.pp = cu.pp ∧ cu'.qa = cu.qa) := by
  intro cn cu x cn' cu' e h
  have hv := stmtItem_view h
  clear h
  cases hv with
  | call h1 hc =>
    cases h1
    cases hc with
    | pre h => exact .inl h
    | post h => exact .inr (.inl h)
    | postR h => exact .inr (.inl h)
    | postQ h => exact .inr (.inl h)
    | postP h => exact .inr (.inl h)
    | eqd h => exact .inr (.inl h)
    | retM h => exact .inr (.inl h)
    | deadW => exact .inr (.inr ⟨rfl, rfl, rfl, rfl⟩)
    | deadR => exact .inr (.inr ⟨rfl, rfl, rfl, rfl⟩)
    | drun => exact .inr (.inr ⟨rfl, rfl, rfl, rfl⟩)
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

theorem callIf_pre_view {g : G} {q : ℕ} {cv : V} {f : FnId} {args : List V} {c : Ctx} :
    ∀ cn cu x cn' cu' e, stmtItem g q (.callIf cv f args) c cn cu x (x % 32) = some (cn', cu', e) →
      PreV (gSlot args (gargsOf g.ga f args)) cn cu x (x % 32) cn' cu' e ∨ cu.done = true ∨
        (cu'.pa = cu.pa ∧ cu'.ra = cu.ra ∧ cu'.pp = cu.pp ∧ cu'.qa = cu.qa) := by
  intro cn cu x cn' cu' e h
  have hv := stmtItem_view h
  clear h
  cases hv with
  | callIf h1 hc =>
    cases h1
    cases hc with
    | pre h => exact .inl h
    | sum => exact .inr (.inr ⟨rfl, rfl, rfl, rfl⟩)
    | run h => exact .inr (.inl h)
    | runQ h => exact .inr (.inl h)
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

theorem ret_pre_view {g : G} (hlp : g.lp = none) {q : ℕ} {vs : List V} {c : Ctx} :
    ∀ cn cu x cn' cu' e, stmtItem g q (.ret vs) c cn cu x (x % 32) = some (cn', cu', e) →
      PreV (retSlot g.m vs) cn cu x (x % 32) cn' cu' e ∨ cu.done = true ∨
        (cu'.pa = cu.pa ∧ cu'.ra = cu.ra ∧ cu'.pp = cu.pp ∧ cu'.qa = cu.qa) := by
  intro cn cu x cn' cu' e h
  have hv := stmtItem_view h
  clear h
  cases hv with
  | ret h1 _ hr =>
    cases h1
    cases hr with
    | fas => exact .inr (.inr ⟨rfl, rfl, rfl, rfl⟩)
    | pre h => exact .inl h
    | retM h => exact .inr (.inl h)
    | pb h => exact .inr (.inl h)
    | rb h => exact .inr (.inl h)
    | eq h => exact .inr (.inl h)
  | loopRet _ hl => rw [hlp] at hl; cases hl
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

/-- **A call's needs met**: its callee's preconditions written at its argument and ghost words, its ghosts naming
no word at a cell. -/
theorem callReq_ok {sigOf : FnId → HSig} {H : HCert} {rd : Reader} {σ : Val} {W : K → Prop} {f : FnId}
    {args : List V} {ws : ℕ → E} (hws : ws = slotW (args.map σ ++ gargsW H σ f args))
    (hpre : (∀ y ∈ (sigOf f).pre, W (y.addrW ws)) ∧ (∀ y ∈ (sigOf f).preR, y.F W ws) ∧
      (∀ y ∈ (sigOf f).preP, ∀ x, PtrSet rd (y.1.addrW ws) y.2 x → W x) ∧
      (∀ y ∈ (sigOf f).prePR, ∀ a, y.1.Set ws a → ∀ x, PtrSet rd a y.2 x → W x))
    (hcf : callFin (sigOf f) (gargsOf H.gargs f args) = true) : CallReq sigOf H rd σ W f args := by
  subst hws
  simp only [callFin, Bool.and_eq_true, List.isEmpty_iff] at hcf
  obtain ⟨h1, h2, h3, h4⟩ := hpre
  refine ⟨fun k hk ↦ (by rw [callDers, hcf.2] at hk; cases hk), fun _ ↦ ⟨beq_t hcf.1, ⟨h1, h2⟩, ?_⟩⟩
  rintro x (⟨y, hy, hx⟩ | ⟨y, hy, a, ha, hx⟩)
  exacts [h3 y hy x hx, h4 y hy a ha x hx]

variable {T : Tabs} {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {n : ℕ} {ends I : List ℕ}

theorem semOf_ok {rd : Reader} {σ : Val} {es : List Ev} {vs : List V} (hk : ∀ a, H.kindOk a = true)
    (hw : Memory.walk σ f.body = .ret es vs) (hh : ∀ e ∈ es, e.Holds rd σ) : (semOf sigOf H rd σ f).Ok where
  ns := by
    show Memory.walk σ (bodyC H.dups f.body) ≠ _
    rw [walk_bodyC, hw]; intro h; cases h
  hold := by
    show ∀ e ∈ (Memory.walk σ (bodyC H.dups f.body)).evs, _
    rw [walk_bodyC, hw]; exact hh
  kd := hk

/-- **Every event's needs are written before it** on a returning path of a walked body, given the rows live at each
position it runs. -/
theorem reads_of {R : List CCond} (W : Wk (gRoot T pows sigOf f H R) (bodyC H.dups f.body))
    (he : entryOk T n f.params.length H = true) {rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : Memory.walk σ f.body = .ret es vs) (hres : ResF H σ) (hroot : ∀ cd ∈ R, cd.Holds σ)
    (hG : ∀ q, (semOf sigOf H rd σ f).Runs q → (semOf sigOf H rd σ f).HM q → GoodAt T (semOf sigOf H rd σ f) q) :
    ReadsOkP sigOf H rd σ (f.params.map σ) es := by
  obtain ⟨ht, hp, -, -, -, -, -, hK, hk⟩ := entryOk_parts he
  obtain ⟨h0, -, -⟩ := tabsOk_parts ht
  have key := readsOkP_of_pos (sigOf := sigOf) (H := H) (rd := rd) (σ := σ) (ws0 := f.params.map σ) (p := 0)
    (ss := bodyC H.dups f.body) ⟨sizeL (bodyC H.dups f.body), 1048575, 0⟩ fun q s c' hat hr e hev hM ↦ ?_
  · rwa [walk_bodyC, hw] at key
  have hG := hG q hr hM
  obtain ⟨pp, fs, L, cnE, cuE, hin, hst, hI, hfin⟩ := pos_steps W hat
  have hpo : PathOk (gRoot T pows sigOf f H R) (semOf sigOf H rd σ f) fs := ⟨pathG_ok hroot hin hr, hres⟩
  have hs : ∀ vs, s ≠ .ret vs := by rintro vs rfl; exact hev.elim
  refine ReqOk.mono (fun x hx ↦ Sem.W_wAt (S := semOf sigOf H rd σ f) hat hr hs hx) ?_
  cases s with
  | atom a =>
    subst hev
    rintro - x hx
    unfold Reads at hx
    split at hx
    · rename_i d ptr off
      obtain ⟨hsome, rfl⟩ := hx
      have hsome : (readWitT H.readT d ptr off).isSome = true := hsome
      refine steps_load (g := gRoot T pows sigOf f H R) h0 hp hG hpo (fun i hv ↦ ?_) hst hI rfl fun hk0 ↦ ?_
      · cases hn : notRead (gRoot T pows sigOf f H R) d ptr off i hv
        · rfl
        · rw [notRead_none hK hk rfl hn] at hsome; cases hsome
      · simp [fin, atomFin, hk0] at hfin
    · rename_i ptr off len nbits a' b'
      obtain ⟨k, hk', rfl⟩ := hx
      have hfin : Nat.beq cnE.k (min nbits len) = true := hfin
      exact steps_bits (g := gRoot T pows sigOf f H R) h0 hp hG hpo hst hI k (Nat.zero_le _)
        (by rw [beq_t hfin]; exact hk')
    · exact hx.elim
  | call f' args rets =>
    subst hev
    simp only [fin, Bool.and_eq_true] at hfin
    obtain ⟨hd, h1⟩ := hfin
    exact callReq_ok rfl (steps_pre (g := gRoot T pows sigOf f H R) h0 hp hG hpo (gd_zero _)
      (slotOk_garg σ args _) call_pre_view hst hI hd) h1
  | callIf cv f' args =>
    rcases hev with rfl | rfl
    · trivial
    · simp only [fin, Bool.and_eq_true] at hfin
      obtain ⟨hd, h1⟩ := hfin
      split
      · trivial
      · rename_i hcv
        exact callReq_ok rfl (steps_pre (g := gRoot T pows sigOf f H R) h0 hp hG hpo (gd_guardOf hcv)
          (slotOk_garg σ args _) callIf_pre_view hst hI hd) h1
  | ite x z n => subst hev; trivial
  | match_ x arms => exact hev.elim
  | ret vs' => exact hev.elim
  | dispatch x fs' args rets => exact absurd (W.hs q _ c' hat) (by simp [step, stepStmt])

/-- A body with no termination fact is no loop helper. -/
theorem lpOf_none (h : H.sig.term = []) : lpOf f H = none := by
  unfold lpOf; rw [h]

/-- **The guarantees, returned words' monomials and equations at return** of a walked body with no termination fact,
given the rows live at each position it runs, the calls having their callees' returned words: written by the events
or, a frame run cell, at return (`FAW`). -/
theorem ret_of {R : List CCond} (W : Wk (gRoot T pows sigOf f H R) (bodyC H.dups f.body))
    (hfa : faOk (topAtoms f.body) (dstKeys (topAtoms f.body)) H.fas = true) (hterm : H.sig.term = [])
    (he : entryOk T n f.params.length H = true) (hpar : f.params = (List.range f.params.length).map V.n)
    {rd : Reader} {σ : Val} {es : List Ev} {vs : List V} (hw : Memory.walk σ f.body = .ret es vs)
    (hres : ResF H σ) (hroot : ∀ cd ∈ R, cd.Holds σ) (hM : ∀ e ∈ es, EvM sigOf rd σ e)
    (hG : ∀ q, (semOf sigOf H rd σ f).Runs q → (semOf sigOf H rd σ f).HM q → GoodAt T (semOf sigOf H rd σ f) q) :
    (PostOkC sigOf H rd σ (f.params.map σ) es vs ∧ (H.fas = [] → PostOkW sigOf H rd σ (f.params.map σ) es vs)) ∧
      RetMOk H.sig (f.params.map σ) (vs.map σ) ∧ RetVOk rd H.sig (f.params.map σ ++ vs.map σ) ∧
      RetEqOk H.sig (f.params.map σ ++ vs.map σ) := by
  obtain ⟨ht, hp, -, -⟩ := entryOk_parts he
  obtain ⟨h0, -, -⟩ := tabsOk_parts ht
  have hlp : (gRoot T pows sigOf f H R).lp = none := lpOf_none hterm
  have hw' : Memory.walk σ (bodyC H.dups f.body) = .ret es vs := by rw [walk_bodyC]; exact hw
  obtain ⟨q, c', hat, hr⟩ := walk_ret ⟨sizeL (bodyC H.dups f.body), 1048575, 0⟩ 0 _ hw'
  have hm : (semOf sigOf H rd σ f).HM q := fun e he ↦ hM e (by
    have h' : e ∈ (Memory.walk σ (bodyC H.dups f.body)).evs := before_sub he
    rwa [hw'] at h')
  have hG := hG q hr hm
  obtain ⟨pp, fs, L, cnE, cuE, hin, hst, hI, hfin⟩ := pos_steps W hat
  have hpo : PathOk (gRoot T pows sigOf f H R) (semOf sigOf H rd σ f) fs := ⟨pathG_ok hroot hin hr, hres⟩
  simp only [fin, hlp, retFin, Bool.and_eq_true, List.isEmpty_iff] at hfin
  obtain ⟨⟨⟨⟨hd, hmb⟩, hpb⟩, hrb⟩, ⟨hpv, hpq⟩, hk⟩ := hfin
  have hcu : curOf (gRoot T pows sigOf f H R) (.ret vs) = ⟨H.sig.post, H.sig.postR, H.sig.postN, 0, H.sig.postRN, 0,
      H.sig.retM, 0, H.sig.postP, H.sig.postPR, [], 0, [], 0⟩ := by
    simp only [curOf, hlp]; rfl
  rw [hcu] at hst
  replace hpv : H.sig.postV = [] := hpv
  replace hpq : H.sig.postQ = [] := hpq
  have hpre := steps_pre (g := gRoot T pows sigOf f H R) h0 hp hG hpo (gd_zero _) (slotOk_ret σ f.params.length vs)
    (ret_pre_view hlp) hst hI hd
  have hretM := steps_retM (g := gRoot T pows sigOf f H R) h0 hp hG hpo hlp hst hI hmb
  have hpn := steps_postN (g := gRoot T pows sigOf f H R) h0 hp hG hpo hlp (slotOk_nv σ H.sig.nv) hst hI hpb hrb
  have heq := steps_eq (g := gRoot T pows sigOf f H R) h0 hp hG hpo hlp hst hI
  have hws : f.params.map σ = (List.range f.params.length).map (vw σ) := by
    conv_lhs => rw [hpar]
    rw [List.map_map]; rfl
  have hpost : ∀ Wr : K → Prop, (∀ x, (semOf sigOf H rd σ f).W q x → Wr x) →
      SigOk Wr H.sig.post H.sig.postR ((List.range f.params.length).map (vw σ) ++ vs.map σ) ∧
      PtrOk Wr rd H.sig.postP H.sig.postPR ((List.range f.params.length).map (vw σ) ++ vs.map σ) ∧
      (∀ x, QSet rd H.sig.postQ ((List.range f.params.length).map (vw σ) ++ vs.map σ) x → Wr x) ∧
      SigOk Wr H.sig.postN H.sig.postRN (H.sig.nv.map (vw σ)) := fun Wr hWr ↦ by
    refine ⟨⟨fun y hy ↦ hWr _ (hpre.1 y hy), fun r hr' z hz ↦ hWr _ (hpre.2.1 r hr' z hz)⟩, ?_, fun x hx ↦ ?_,
      fun y hy ↦ hWr _ (hpn.1 y hy), fun r hr' z hz ↦ hWr _ (hpn.2 r hr' z hz)⟩
    · rintro x (⟨y, hy, hx⟩ | ⟨y, hy, a, ha, hx⟩)
      exacts [hWr _ (hpre.2.2.1 y hy x hx), hWr _ (hpre.2.2.2 y hy a ha x hx)]
    · rw [hpq] at hx
      obtain ⟨_, h, _⟩ := hx
      cases h
  have wr : ∀ x, (semOf sigOf H rd σ f).W q x → WrittenC sigOf H rd σ (f.params.map σ) es x ∨ FAW σ H.fas es x :=
    fun x hx ↦ hx.imp (wAt_ret hw' q) fun h ↦ fax_faw hfa hw h.2
  have wr0 : H.fas = [] → ∀ x, (semOf sigOf H rd σ f).W q x → WrittenC sigOf H rd σ (f.params.map σ) es x :=
    fun hn x hx ↦ wAt_ret hw' q (hx.resolve_right fun h ↦ noFAX hn h.2)
  rw [hws] at wr wr0 ⊢
  refine ⟨⟨hpost _ wr, fun hn ↦ hpost _ (wr0 hn)⟩, fun k c hkc ↦ hretM (k, c) hkc,
    fun i m him ↦ (by rw [hpv] at him; cases him), fun ab hab ↦ ?_⟩
  obtain ⟨k, hk'⟩ := List.mem_iff_getElem?.mp hab
  exact heq k ab (Nat.zero_le _) (by rw [beq_t hk]; exact (List.getElem?_eq_some_iff.mp hk').1)
    (by rw [nth_eq]; exact hk')

/-- **`HeapCSpec` from `okBody`.** -/
theorem okBody_spec (h : okBody T pows sigOf f H n ends I = true) : HeapCSpec pows sigOf f H := by
  obtain ⟨-, W, -⟩ := okBody_wk h
  obtain ⟨-, -, hfa, -, hterm, he, -⟩ := okBody_parts h
  have hk := entryOk_kind he
  refine ⟨okBody_params h, okBody_loop h, fun hpw _ _ _ _ _ hw hh _ hres _ hgw ↦
    ⟨reads_of (R := []) W he hw hres nofun fun _ hr hm ↦ body_good h hpw (semOf_ok hk hw hh) hres hgw hr hm,
      fun hM ↦ ret_of (R := []) W hfa hterm he (okBody_params h) hw hres nofun hM fun _ hr hm ↦
        body_good h hpw (semOf_ok hk hw hh) hres hgw hr hm⟩⟩

/-- **`HeapCSpec` from `okSplit`**: each arm's function by its certificate (`armsGo_spec`, `okBody_spec`). -/
theorem okSplit_spec {Ts : List (Tabs × ℕ × List ℕ × List ℕ)} (h : okSplit pows sigOf f H Ts = true) :
    HeapCSpec pows sigOf f H := by
  simp only [okSplit, Bool.and_eq_true] at h
  obtain ⟨hl, ha⟩ := armsGo_spec h.2
  refine HeapCSpec.of_arms h.1 fun r a hr ↦ ?_
  obtain ⟨hr', rfl⟩ := List.getElem?_eq_some_iff.mp hr
  have := ha r hr' (hl ▸ hr')
  rw [Nat.zero_add] at this
  exact okBody_spec this

/-! ## Bodies with dispatches walked as matches -/

/-- A block of one call falls through with its event. -/
theorem walk_call1 (σ : Val) (f : FnId) (args rets : List V) :
    Memory.walk σ [.call f args rets] = .fall [.call f args rets] := by
  rw [Memory.walk, Memory.walk1, Memory.walk]; rfl

/-- **A match of one call per callee is the dispatch**: the first arm whose index the selector's word is. -/
theorem walkArms_disp (σ : Val) (x : V) (args rets : List V) : ∀ (j : ℕ) (fs : List FnId),
    Memory.walkArms σ x j (fs.map fun f => [Stmt.call f args rets]) = pick σ x args rets j fs
  | j, [] => by rw [List.map_nil, Memory.walkArms, pick]
  | j, f :: fs => by
    rw [List.map_cons, Memory.walkArms, pick, walk_call1, walkArms_disp σ x args rets (j + 1) fs]

theorem walk1_dispS (σ : Val) (s : Stmt) : Memory.walk1 σ (dispS s) = Memory.walk1 σ s := by
  cases s with
  | dispatch x fs args rets =>
    show Memory.walk1 σ (.match_ x (fs.map fun f => [.call f args rets])) = _
    rw [Memory.walk1, Memory.walk1]
    exact walkArms_disp σ x args rets 0 fs
  | _ => rfl

/-- **A body's dispatches as matches walk as the body.** -/
theorem walk_dispL (σ : Val) : ∀ ss : List Stmt, Memory.walk σ (dispL ss) = Memory.walk σ ss
  | [] => rfl
  | s :: ss => by
    show Memory.walk σ (dispS s :: dispL ss) = _
    rw [Memory.walk, Memory.walk, walk1_dispS, walk_dispL σ ss]

/-- **`HeapCSpec` from `okDisp`**: the function with its dispatches as matches meets it (`okBody_spec`), and walks as
the function (`walk_dispL`), of the same name and parameters. -/
theorem okDisp_spec (h : okDisp T pows sigOf f H n ends I = true) : HeapCSpec pows sigOf f H := by
  have h' := okBody_spec (f := dispF f) h
  exact ⟨h'.params, h'.loop, fun hpw hs σ _ _ _ hw ↦ h'.sound hpw hs ((walk_dispL σ f.body).trans hw)⟩

/-! ## Bodies checked arm by arm at a dispatch's selector -/

/-- **A dispatch a path passes picks a callee**: the selector's word is the `g`-power of an index below their
count. -/
theorem pick_pow {σ : Val} {y : V} {a r : List V} : ∀ (fs : List FnId) (j : ℕ), pick σ y a r j fs ≠ .stuck →
    ∃ i < fs.length, σ y = ofK (addressOfIndex (j + i))
  | [], _, h => absurd rfl h
  | f :: fs, j, h => by
    unfold pick at h
    split_ifs at h with hy
    · exact ⟨0, by simp, by simpa using hy⟩
    · obtain ⟨i, hi, hy'⟩ := pick_pow fs (j + 1) h
      exact ⟨i + 1, by simpa using hi, by rw [hy']; congr 2; omega⟩

/-- The statement a block that `selRuns` starts with: the dispatch on `V.n x`, or one with no `ret` before a block
that `selRuns`. -/
theorem selRuns_cons {x : ℕ} {s : Stmt} {ss : List Stmt} (h : selRuns x (s :: ss) = true) :
    (∃ fs a r, s = .dispatch (V.n x) fs a r) ∨ (Memory.Stmt.noRet s = true ∧ selRuns x ss = true) := by
  cases s with
  | dispatch y fs a r =>
    have h' : (selIs x y || selRuns x ss) = true := h
    by_cases hy : y = V.n x
    · exact .inl ⟨fs, a, r, by rw [hy]⟩
    · rw [show selIs x y = false from decide_eq_false hy, Bool.false_or] at h'
      exact .inr ⟨rfl, h'⟩
  | _ => simp only [selRuns, Bool.and_eq_true] at h; exact .inr h

/-- **The dispatch on `V.n x` runs on a returning walk** (`selRuns`): the selector's word is the `g`-power of an
index below `n`, where every `dispatch` on it has at most `n` callees (`armLeL`). -/
theorem selRuns_sel {σ : Val} {x n : ℕ} : ∀ {ss : List Stmt} {es : List Ev} {vs : List V}, selRuns x ss = true →
    armLeL x n ss = true → Memory.walk σ ss = .ret es vs → ∃ i < n, σ (V.n x) = ofK (addressOfIndex i)
  | [], _, _, h, _, _ => absurd h Bool.false_ne_true
  | s :: ss, _, _, h, hle, hw => by
    have hle' : (armLeS x n s && armLeL x n ss) = true := hle
    simp only [Bool.and_eq_true] at hle'
    rcases selRuns_cons h with ⟨fs, a, r, rfl⟩ | ⟨hn, h'⟩
    · have hne : pick σ (V.n x) a r 0 fs ≠ .stuck := fun h1 ↦ by
        rw [Memory.walk, show walk1 σ (.dispatch (V.n x) fs a r) = pick σ (V.n x) a r 0 fs by rw [walk1], h1] at hw
        cases hw
      have hl : (!selIs x (V.n x) || Nat.ble fs.length n) = true := hle'.1
      rw [show selIs x (V.n x) = true from decide_eq_true rfl] at hl
      obtain ⟨i, hi, hx⟩ := pick_pow fs 0 hne
      exact ⟨i, by simp at hl; omega, by simpa using hx⟩
    · rw [Memory.walk] at hw
      rcases Bridge.seq_eq_ret hw with ⟨_, _, -, hw', -⟩ | h1
      · exact selRuns_sel h' hle'.2 hw'
      · rcases Memory.walk1_noRet (σ := σ) s hn with ⟨_, h2⟩ | h2 <;> rw [h2] at h1 <;> cases h1

/-- **A dispatch arm `okArm` accepts is sound** where the selector's word is `g^r`: on a returning path of the function
at the arm, its events holding, every event's needs are written before it and, the calls having their callees'
returned words, the guarantees, returned words' monomials and equations hold at return. -/
theorem okArm_spec {x r : ℕ} (h : okArm T pows sigOf f H x r n ends I = true) (hpw : pows.Ok) {σ : Val}
    {rd : Reader} {es : List Ev} {vs : List V} (hx : σ (V.n x) = ofK (addressOfIndex r))
    (hw : Memory.walk σ (selL x r f.body) = .ret es vs) (hh : ∀ e ∈ es, e.Holds rd σ) (hres : ResF H σ)
    (hgw : GwOk H.sig rd σ) :
    ReadsOkP sigOf H rd σ (f.params.map σ) es ∧ ((∀ e ∈ es, EvM sigOf rd σ e) →
      (PostOkC sigOf H rd σ (f.params.map σ) es vs ∧ (H.fas = [] → PostOkW sigOf H rd σ (f.params.map σ) es vs)) ∧
      RetMOk H.sig (f.params.map σ) (vs.map σ) ∧ RetVOk rd H.sig (f.params.map σ ++ vs.map σ) ∧
      RetEqOk H.sig (f.params.map σ ++ vs.map σ)) := by
  obtain ⟨-, W, -⟩ := okArm_wk h
  obtain ⟨hpar, hfa, -, hterm, he⟩ := preBody_parts (okArm_parts h).2.1
  have hroot : ∀ cd ∈ [CCond.arm x r], cd.Holds σ := fun cd hcd ↦ by rw [List.mem_singleton.mp hcd]; exact hx
  have hG := fun q hr hm ↦
    arm_good h hpw hx (semOf_ok (f := selF x r f) (entryOk_kind he) hw hh) hres hgw (q := q) hr hm
  exact ⟨reads_of W he hw hres hroot hG, fun hM ↦ ret_of W hfa hterm he hpar hw hres hroot hM hG⟩

/-- **`HeapCSpec` from `okSel`**: on a returning path the dispatch runs, so the selector's word is `g^r` for the
only `r` below the arm count it can be (`selRuns_sel`, `exists_sel`), and the function at arm `r` walks as the body
(`walk_sel`), checked by its certificate (`okArm_spec`). -/
theorem okSel_spec {x : ℕ} {Ts : List (Tabs × ℕ × List ℕ × List ℕ)} (h : okSel pows sigOf f H x Ts = true) :
    HeapCSpec pows sigOf f H := by
  obtain ⟨h0, hn, hle, hsr, ha⟩ := okSel_parts h
  obtain ⟨hpar, -, -, hterm, -⟩ := preBody_parts (okArm_parts (ha 0 h0)).2.1
  refine ⟨hpar, fun ei ht ↦ (by rw [hterm] at ht; cases ht), fun hpw _ σ _ es vs hw hh _ hres _ hgw ↦ ?_⟩
  obtain ⟨i, hi, hxi⟩ := selRuns_sel (σ := σ) hsr hle hw
  obtain ⟨r, hr, hu⟩ := exists_sel (σ := σ) x h0 (by omega)
  obtain rfl := hu i hi hxi
  have hw' : Memory.walk σ (selL x i f.body) = .ret es vs := by
    rcases walk_sel hu f.body hle with h' | h'
    · rw [h', hw]
    · rw [hw] at h'; cases h'
  exact okArm_spec (ha i hr) hpw hxi hw' hh hres hgw

end

end LeanVM.Guest.CoreMode.HLoc
