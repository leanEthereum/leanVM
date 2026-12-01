module

public import X86.Auto.ProjNewRet
public import X86.Auto.SiteRet
public meta import X86.Auto.ProjNewRet
public meta import X86.Sym

/-!
# `Projection::new`: the two returns
-/

namespace X86.Auto.ProjNew

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot X86.Code.F.New_354f5ef1

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

omit [AllocModel] in
/-- A word the return stores in the result, as the walk's term. -/
theorem leafW {O : List (BitVec 64 × Nat)} {c : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {S : SState} (hA : At2H k m 96 O c P g st)
    (hm : Match (c.envAt k g st.data) S st'.data) (hr1 : c.rs[1]? = some (5, 592)) {o : Nat} (ho : o + 8 ≤ 592)
    {t : Sym} (ht : loadSym S.mem 1 o 8 = t) :
    word st'.data.dmem (outP m + BitVec.ofNat 64 o) = t.eval (c.envAt k g st.data) := by
  have := At2H.leafWord hA hm hr1 ho ht
  rw [Fixed.rdi hA.fixed] at this
  exact this

omit [AllocModel] in
/-- The terms' region 2 is `terms`. -/
theorem evPtr2 {O : List (BitVec 64 × Nat)} {c : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 96 O c P g st) (hr2 : c.rs[2]? = some (4, 72)) :
    (Sym.ptr 2 0).eval (c.envAt k g st.data) = termsP m := by
  have hb : (c.regions g)[2]? = some (g 4, 72) := by rw [Cut.regions_get, hr2]; rfl
  show (c.envAt k g st.data).base 2 + BitVec.ofInt 64 (Int.ofNat 0) = _
  rw [Env.base_eq (env := c.envAt k g st.data) hb, Fixed.rsi hA.fixed]
  show _ + 0#64 = _
  rw [BitVec.add_zero]
  rfl

/-- The return's frame writes and result words, as an `Eff` over the window and the result. -/
theorem leafEff {O : List (BitVec 64 × Nat)} {c : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {S : SState} (hp : PreV m) (hA : At2H k m 96 O c P g st)
    (hr0 : c.rs[0]? = some (17, 96 + 8)) (hr1 : c.rs[1]? = some (5, 592)) (hm : Match (c.envAt k g st.data) S st'.data)
    (hok : wrOkR 96 [(1, 0, 8), (1, 544, 592)] S = true) :
    Eff st.data.dmem st'.data.dmem [(W m, stack + 400), (outP m, 8), (outP m + BitVec.ofNat 64 544, 48)] ∧
      live st'.data.dmem = live st.data.dmem ∧
      SameOutside st.data.dmem st'.data.dmem fun a => In (W m, stack + 400) a ∨ In (outP m, 592) a := by
  have hsp := hp.sp
  have hwn : NoWrap (rspOf m - BitVec.ofNat 64 (stack + 392)) (stack + 400) :=
    (hp.sep.cell (c := (W m, stack + 400)) (by simp [own])).2.1
  have hon : NoWrap (outP m) 592 := (hp.sep.cell (c := (outP m, 592)) (by simp [own])).2.1
  have hc := At2H.leafCells hA hr0 hm hok
  simp only [cellsOf, List.filterMap_cons, List.filterMap_nil, hr1, Option.map_some, Fixed.rdi hA.fixed] at hc
  have h1 : ∀ a, InC [(fb m 96, 96), (outP m + BitVec.ofNat 64 0, 8), (outP m + BitVec.ofNat 64 544, 48)] a →
      InC [(W m, stack + 400), (outP m, 8), (outP m + BitVec.ofNat 64 544, 48)] a := by
    simp only [fb, W]; cells_c [hwn, hon, hsp]
  have h2 : ∀ a, InC [(W m, stack + 400), (outP m, 8), (outP m + BitVec.ofNat 64 544, 48)] a → InC (own m) a := by
    simp only [own, W]; cells_c [hwn, hon, hsp]
  have hO : SameOutside st.data.dmem st'.data.dmem fun a => InC (own m) a := hc.mono fun a h => h2 a (h1 a h)
  obtain ⟨hE, hl⟩ := At2H.leafEffC hA hm (R := [(1, 0, 8), (1, 544, 592)]) (by
    simp only [cellsOf, List.filterMap_cons, List.filterMap_nil, hr1, Option.map_some, Fixed.rdi hA.fixed]
    exact h1) (fun a h => hp.sep.notReg a (h2 a h)) hr0 hok
  refine ⟨hE, funext hl, hO.mono fun a ⟨x, hx, h⟩ => ?_⟩
  simp only [own, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact .inl h
  · exact .inr h

/-- **The `n = 0` return**: `PostV`. -/
theorem ret0 (hp : PreV m) {J : List (BitVec 64 × Nat)} {st' : MachineState} (h : RetLeaf0 k m J st') : Ret m st' := by
  obtain ⟨g, st, hA, hm, h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, ?_⟩
  obtain ⟨d1, hI1, hn0, h30, hEff0, hlive0⟩ := hA.p
  obtain ⟨hEffL, hliveL, -⟩ := leafEff hp hA (by decide +kernel) (by decide +kernel) hm (by decide +kernel)
  have hr1 : c3.rs[1]? = some (5, 592) := by decide +kernel
  have hr2 : c3.rs[2]? = some (4, 72) := by decide +kernel
  have hI1' := hI1
  obtain ⟨qp, qc, -, -, -, -, -, -, -, -, -, -, h20, h21⟩ := hI1'
  have hw : ∀ (o : Nat) (t : Sym), o + 8 ≤ 592 → loadSym w3.S0.mem 1 o 8 = t →
      word st'.data.dmem (outP m + BitVec.ofNat 64 o) = t.eval (c3.envAt k g st.data) :=
    fun o t ho ht => leafW hA hm hr1 ho ht
  have w0 := hw 0 (.lit 0) (by omega) (by decide +kernel)
  have w1 := hw 544 (.lit 0) (by omega) (by decide +kernel)
  have w2 := hw 552 (.lit 32) (by omega) (by decide +kernel)
  have w3 := hw 560 (.lit 0) (by omega) (by decide +kernel)
  have w4 := hw 568 (.ptr 2 0) (by omega) (by decide +kernel)
  have w5 := hw 576 (.var 20) (by omega) (by decide +kernel)
  have w6 := hw 584 (.var 21) (by omega) (by decide +kernel)
  rw [evPtr2 hA hr2] at w4
  refine postOf hp hI1 32 ?_ h3 (fun h => absurd hn0 h) (fun _ => rfl) (fun q _ => by rw [hliveL, hlive0]) ?_ ?_ ?_ ?_
    w4 ?_ ?_
  · have hwn : NoWrap (rspOf m - BitVec.ofNat 64 (stack + 392)) (stack + 400) :=
      (hp.sep.cell (c := (W m, stack + 400)) (by simp [own])).2.1
    have hon : NoWrap (outP m) 592 := (hp.sep.cell (c := (outP m, 592)) (by simp [own])).2.1
    refine (Eff.trans hEff0 hEffL).mono ?_
    simp only [Wc, List.cons_append, List.nil_append, W]; cells_c [hwn, hon, hp.sp]
  · rw [BitVec.add_zero] at w0; rw [w0, ev_lit]; rfl
  · rw [w1, ev_lit, hn0]; rfl
  · rw [w2, ev_lit]; rfl
  · rw [w3, ev_lit, hn0]; rfl
  · rw [w5, ev_var]; exact h20
  · rw [w6, ev_var]; exact h21

/-- **The loop's return**: `PostV`. -/
theorem retL (hp : PreV m) {J : List (BitVec 64 × Nat)} {st' : MachineState} (h : RetLeaf k m J st') : Ret m st' := by
  obtain ⟨g, st, hA, hn1, hm, h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, ?_⟩
  obtain ⟨⟨d1, hI1, hnz, h30, h23, hF, hFd, hL, hAl, hEff0, hLq⟩, hpos, hle, hDone⟩ := hA.p
  obtain ⟨hEffL, hliveL, hSame⟩ := leafEff hp hA (by decide +kernel) (by decide +kernel) hm (by decide +kernel)
  have hr1 : c7.rs[1]? = some (5, 592) := by decide +kernel
  have hr2 : c7.rs[2]? = some (4, 72) := by decide +kernel
  have hI1' := hI1
  obtain ⟨qp, qc, -, -, -, -, -, -, -, -, -, -, h20, h21⟩ := hI1'
  have hw : ∀ (o : Nat) (t : Sym), o + 8 ≤ 592 → loadSym w7.S1.mem 1 o 8 = t →
      word st'.data.dmem (outP m + BitVec.ofNat 64 o) = t.eval (c7.envAt k g st.data) :=
    fun o t ho ht => leafW hA hm hr1 ho ht
  have w0 := hw 0 (.lit 0) (by omega) (by decide +kernel)
  have w1 := hw 544 (.var 30) (by omega) (by decide +kernel)
  have w2 := hw 552 (.var 23) (by omega) (by decide +kernel)
  have w3 := hw 560 (.var 30) (by omega) (by decide +kernel)
  have w4 := hw 568 (.ptr 2 0) (by omega) (by decide +kernel)
  have w5 := hw 576 (.var 20) (by omega) (by decide +kernel)
  have w6 := hw 584 (.var 21) (by omega) (by decide +kernel)
  rw [evPtr2 hA hr2] at w4
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept hA.wf
  have hwc := hp.sep.cell (c := (W m, stack + 400)) (by simp [own])
  have hoc := hp.sep.cell (c := (outP m, 592)) (by simp [own])
  have hDone' : Done st.data (g 23) (rn m) := by
    have : rn m - (g 24).toNat + 1 = rn m := by omega_only [hn1, hle]
    rw [this] at hDone
    exact hDone
  have hDoneL : Done st'.data (g 23) (rn m) := by
    refine done_keep (by have := hF.1; unfold NoWrap at this; exact this) (fun a h1' h2' => ?_) hDone'
    refine hSame a ?_
    have hfm : m.dmem.get? a = none := fresh_none hF.1 hF.2.1 (show In (g 23, 3136 * rn m) a by
      refine (inRange_iff hF.1).mpr ?_
      exact ⟨h1', h2'⟩)
    rintro (h | h)
    · have := mapped_at hwc.1 hwc.2.1 h
      rw [hfm] at this
      cases this
    · have := mapped_at hoc.1 hoc.2.1 h
      rw [hfm] at this
      cases this
  refine postOf hp hI1 (g 23) ?_ h3 (fun _ => ⟨h23, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk, hF.2.2.2⟩,
    ⟨hFd.1, hFd.2.1, hFd.2.2.1.of_kept hk, hFd.2.2.2⟩, by rw [hliveL]; exact hL, hAl, hDoneL⟩)
    (fun h => absurd h hnz) (fun q hq => by rw [hliveL]; exact hLq q (hq hnz)) ?_ ?_ ?_ ?_ w4 ?_ ?_
  · have hwn : NoWrap (rspOf m - BitVec.ofNat 64 (stack + 392)) (stack + 400) := hwc.2.1
    refine (Eff.trans hEff0 hEffL).mono ?_
    simp only [Wc, List.cons_append, List.nil_append, W]; cells_c [hwn, hoc.2.1, hp.sp, hF.1]
  · rw [BitVec.add_zero] at w0; rw [w0, ev_lit]; rfl
  · rw [w1, ev_var]; exact h30
  · rw [w2, ev_var]; rfl
  · rw [w3, ev_var]; exact h30
  · rw [w5, ev_var]; exact h20
  · rw [w6, ev_var]; exact h21

end

end

end X86.Auto.ProjNew
