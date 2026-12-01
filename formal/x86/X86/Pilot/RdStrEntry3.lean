module

public import X86.Pilot.RdStrEntry2

/-!
# `bytes::Reader::string`: the entry's returns and the head

`retEmpty` (`n = 0`), `retNone` (the slice shorter than `n`), `toHead` (the loop's head, `H 0`), `entry`.
-/

namespace X86.Pilot.RdStr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.RdStrWalks X86.Code.F.String_078c388f

@[expose] public section

variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem b88 (m : MachineData) : B m + BitVec.ofNat 64 88 = rspOf m + 8#64 := by
  unfold B
  rw [show BitVec.ofNat 64 88 = BitVec.ofNat 64 80 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc, r_add]

omit [XHostV] in
theorem fr_post {m : MachineData} {d : DataMem} {X : BitVec 64 → Prop}
    (h : SameOutside m.dmem d fun q => InRange (outOf m) 24 q ∨ InRange (selfOf m) 16 q ∨ X q)
    (hX : ∀ q, X q → InRange base size q ∨ InRange (W m) (stack + 280) q ∨ m.dmem.get? q = none) :
    SameOutside m.dmem d (fun q => InRange (outOf m) 24 q ∨ InRange (selfOf m) 16 q ∨ InRange base size q ∨
      InRange (W m) (stack + 280) q ∨ m.dmem.get? q = none) :=
  h.mono fun q hq => by
    rcases hq with hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (hX q hq))

/-- **The empty string's return**. -/
theorem retEmpty {m : MachineData} (hpre : Pre m) (hn : nOf m = 0) {st' : MachineState}
    (hm' : Match (E0 m) wE.S0 st'.data) (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 80 8).eval (E0 m))) :
    Ret m st' := by
  obtain ⟨hwf, -⟩ := E0_ok hpre
  obtain ⟨hBm, -⟩ := B_ok hpre (Kept.refl _)
  ok_split wE_ok with e0cs e0sp e0o0 e0o8 e0o16 e0self e0ww e0rg e1ax e1bx e1r12 e1r13 e1r14 e1r15 e1sp e1f8 e1f16
    e1f24 e1pu e1self e1ww e1rg e2cs e2sp e2o0 e2ww e2rg e2s0 e2s8
  have hk := hm'.kept hwf
  have hfr := e0_fr hpre hm' hwf e0ww (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> simp)
  have hlv := live_osw hpre hfr
  have hw : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym wE.S0.mem 2 o 8).eval (E0 m) := fun o ho => hm'.word hwf (r := 2) (sz := 24) (by rw [e0rg]; rfl) rfl ho
  have hc0 : capAt st'.data.dmem (outOf m) = 0 := by
    unfold capAt; rw [← add_ofNat_zero (outOf m), hw 0 (by decide), e0o0]; rfl
  have hl0 : lenAt st'.data.dmem (outOf m) = 0 := by unfold lenAt; rw [hw 16 (by decide), e0o16]; rfl
  have hb0 : bs m = [] := by simp [bs, hn, bytesOf]
  have hok : okM m := ⟨by omega, by rw [hb0]; simp⟩
  refine ⟨exit_ret (r := 0) rfl hBm (o := 80) (by decide) (by unfold B; rw [r_add]) hpc',
    exit_rsp hm' rfl e0sp (k := 88) (b88 m),
    fun h => e0_self hpre hm' hwf (by rw [e0rg]; rfl) e0self h, fun h => absurd h (by omega),
    fun _ => ⟨⟨⟨by rw [hl0, hc0]; exact Nat.le_refl _, by rw [hc0]; decide, fun h => absurd hc0 h⟩, Nat.zero_le _,
      fun i hi => by rw [hc0] at hi; omega, fun h => absurd rfl h, fun q _ _ => .inl (hlv q), fun q _ h => hk q h⟩,
      by rw [hl0, hb0]; rfl⟩, fun h => absurd hok h,
    fr_post hfr fun q hq => .inr (.inl hq), fun r hr => hm'.calleeSaved e0cs r hr, hk, hm'.df⟩

/-- **`None`'s return**: the slice shorter than `n`. -/
theorem retNone {m : MachineData} (hpre : Pre m) (hlt : lnOf m < nOf m) {st' : MachineState}
    (hm' : Match (E0 m) wE.S2 st'.data) (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 80 8).eval (E0 m))) :
    Ret m st' := by
  obtain ⟨hwf, -⟩ := E0_ok hpre
  obtain ⟨hBm, -⟩ := B_ok hpre (Kept.refl _)
  obtain ⟨l0, l8, -⟩ := e0_vals hpre
  ok_split wE_ok with e0cs e0sp e0o0 e0o8 e0o16 e0self e0ww e0rg e1ax e1bx e1r12 e1r13 e1r14 e1r15 e1sp e1f8 e1f16
    e1f24 e1pu e1self e1ww e1rg e2cs e2sp e2o0 e2ww e2rg e2s0 e2s8
  have hk := hm'.kept hwf
  have hfr := e0_fr hpre hm' hwf e2ww (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> simp)
  have hlv := live_osw hpre hfr
  have hs : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (selfOf m + BitVec.ofNat 64 o) =
      (loadSym wE.S2.mem 1 o 8).eval (E0 m) := fun o ho => hm'.word hwf (r := 1) (sz := 16) (by rw [e2rg]; rfl) rfl ho
  have hok : ¬okM m := fun h => by have := h.1; omega
  refine ⟨exit_ret (r := 0) rfl hBm (o := 80) (by decide) (by unfold B; rw [r_add]) hpc',
    exit_rsp hm' rfl e2sp (k := 88) (b88 m), fun h => absurd h (by omega),
    fun _ => ⟨by rw [← add_ofNat_zero (selfOf m), hs 0 (by decide), e2s0]; exact l0,
      by rw [hs 8 (by decide), e2s8]; exact l8⟩, fun h => absurd h hok,
    fun _ => ⟨by rw [← add_ofNat_zero (outOf m), hm'.word hwf (r := 2) (sz := 24) (by rw [e2rg]; rfl) rfl
      (by decide), e2o0]; rfl, fun q => .inl (hlv q)⟩,
    fr_post hfr fun q hq => .inr (.inl hq), fun r hr => hm'.calleeSaved e2cs r hr, hk, hm'.df⟩

/-- The frame of a walk from the entry writing within the frame and `self`. -/
theorem e0_frS {m : MachineData} (hpre : Pre m) {S : SState} {d : MachineData} (hm : Match (E0 m) S d)
    (hwf : (E0 m).WF) (hww : writesWithin S [(0, 8, 80), (1, 0, 16)] = true) :
    SameOutside m.dmem d.dmem fun q => InRange (selfOf m) 16 q ∨ InRange (W m) (stack + 280) q := by
  obtain ⟨hBm, hBn⟩ := B_ok hpre (Kept.refl _)
  have hBn' := hBn
  have sN := hpre.sN
  unfold NoWrap at hBn' sN
  refine (hm.sameOutside_within hwf hww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine .inr (B_in hpre (lo := 8) (n := 72) (by decide) ?_)
    simp only at h1 h2
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    omega
  · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    refine .inl ?_
    rw [inRange_iff sN]
    omega

/-- **The loop's head** from the entry. -/
theorem toHead {k : Nat} {m : MachineData} (hpre : Pre m) (hn : nOf m ≠ 0) (hle : nOf m ≤ lnOf m)
    {st' : MachineState} (hm' : Match (E0 m) wE.S1 st'.data) (hpc' : st'.pc = Host.addrOf (k + 29)) :
    H k m 0 st' := by
  obtain ⟨hwf, -⟩ := E0_ok hpre
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  obtain ⟨hBm, hBn⟩ := B_ok hpre (Kept.refl _)
  obtain ⟨l0, l8, hnv⟩ := e0_vals hpre
  ok_split wE_ok with e0cs e0sp e0o0 e0o8 e0o16 e0self e0ww e0rg e1ax e1bx e1r12 e1r13 e1r14 e1r15 e1sp e1f8 e1f16
    e1f24 e1pu e1self e1ww e1rg e2cs e2sp e2o0 e2ww e2rg e2s0 e2s8
  have hk := hm'.kept hwf
  have hfr := e0_frS hpre hm' hwf e1ww
  have hlv : ∀ q, live st'.data.dmem q = live m.dmem q := MallocKit.live_eq hfr fun i hi hq => by
    have b0 := base_nw (self := ‹AllocModel›)
    rcases hq with hq | hq
    · exact not_inRange_of_apart hpre.sG.symm b0 hpre.sN hi hq
    · exact not_inRange_of_apart ((wG hpre).symm.mono (Nat.le_refl _) (by omega_only [])) b0
        ((wNw hpre).mono (by omega_only [])) hi hq
  have hw0 : ∀ o, o + 8 ≤ 88 → word st'.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym wE.S1.mem 0 o 8).eval (E0 m) := fun o ho => hm'.word hwf (r := 0) (sz := 88) (by rw [e1rg]; rfl) rfl ho
  have hhv : ∀ o, hv m + BitVec.ofNat 64 o = B m + BitVec.ofNat 64 (8 + o) := fun o => by
    unfold hv; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hc0 : capAt st'.data.dmem (hv m) = 0 := by
    unfold capAt; rw [show hv m = B m + BitVec.ofNat 64 8 from rfl, hw0 8 (by decide), e1f8]; rfl
  have hp1 : ptrAt st'.data.dmem (hv m) = BitVec.ofNat 64 1 := by
    unfold ptrAt; rw [hhv, hw0 16 (by decide), e1f16]; rfl
  have hl0 : lenAt st'.data.dmem (hv m) = 0 := by unfold lenAt; rw [hhv, hw0 24 (by decide), e1f24]; rfl
  obtain ⟨s0, s8⟩ := e0_self hpre hm' hwf (by rw [e1rg]; rfl) e1self hle
  have hws : WordsAt st'.data.dmem (B m) (ws m) := fun p hp => by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    have hpw : ∀ q ∈ pushes, word st'.data.dmem (B m + BitVec.ofNat 64 q.2) = reg m q.1 := fun q hq => by
      have h := List.all_eq_true.mp e1pu q hq
      simp only [beq_iff_eq] at h
      have hle' : q.2 + 8 ≤ 88 := by
        simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hw0 _ hle', h]
      rfl
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpw (.rbx, 32) (by simp [pushes])
    · exact hpw (.r12, 40) (by simp [pushes])
    · exact hpw (.r13, 48) (by simp [pushes])
    · exact hpw (.r14, 56) (by simp [pushes])
    · exact hpw (.r15, 64) (by simp [pushes])
    · exact hpw (.rbp, 72) (by simp [pushes])
    · show word st'.data.dmem (B m + BitVec.ofNat 64 80) = word m.dmem (rspOf m)
      unfold B
      rw [r_add]
      refine hfr.word fun i hi hq => ?_
      have sW := hpre.sW
      have sN := hpre.sN
      unfold Apart at sW
      unfold NoWrap at sN
      rcases hq with hq | hq
      · rw [inRange_iff sN, toNat_add_ofNat _ _ (by omega_only [w0, hW, h0, hi])] at hq
        omega_only [hq, sW, hW, h0, w0, hi]
      · rw [inRange_iff (by omega_only [w0]), toNat_add_ofNat _ _ (by omega_only [w0, hW, h0, hi])] at hq
        omega_only [hq, hW, h0, w0, hi]
  refine ⟨hpc', ⟨Nat.pos_of_ne_zero hn, hle, (reg_of hm' e1sp).trans (eval_ptr rfl 8),
    (reg_of hm' e1r15).trans (eval_ptr rfl 8), (reg_of hm' e1bx).trans rfl, (reg_of hm' e1r12).trans hnv,
    (reg_of hm' e1r13).trans l0, (reg_of hm' e1r14).trans rfl, hws, hm'.df, ?_⟩,
    (reg_of hm' e1ax).trans hp1.symm⟩
  refine ⟨⟨⟨by rw [hl0, hc0]; exact Nat.le_refl _, by rw [hc0]; decide, fun h => absurd hc0 h⟩, Nat.zero_le _,
    fun i hi => by rw [hc0] at hi; omega, fun h => absurd rfl h, fun q _ _ => .inl (hlv q), fun q _ h => hk q h⟩,
    hl0, by simp [bytesOf], by simp [bytesOf], s0, s8, hfr.mono fun q hq => ?_⟩
  rcases hq with hq | hq
  · exact .inl hq
  · exact .inr (.inr (.inl hq))

/-- **The entry**: a return or the loop's head. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually stepX (fun st => Ret m st ∨ H k m 0 st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hwf, hm⟩ := E0_ok hpre
  have ez := zero_n (m := m)
  have eu := ult_n hpre
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · have c1 : (SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rdx) (.reg .rdx)) (.lit 0)).eval (E0 m) = true := hc.1
    rw [ez] at c1
    simp only [decide_eq_true_eq] at c1
    exact .done _ (.inl (retEmpty hpre c1 hm' hpc'))
  · have c1 : (SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rdx) (.reg .rdx)) (.lit 0)).eval (E0 m) = false := hc.1
    have c2 : (!(SBool.cmp .ult .W64 (.load 1 8 8) nS).eval (E0 m)) = true := hc.2.1
    rw [ez] at c1
    rw [eu] at c2
    simp only [decide_eq_false_iff_not] at c1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c2
    exact .done _ (.inr (toHead hpre c1 (by omega) hm' hpc'))
  · have c2 : (!(SBool.cmp .ult .W64 (.load 1 8 8) nS).eval (E0 m)) = false := hc.1
    rw [eu] at c2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at c2
    exact .done _ (.inl (retNone hpre c2 hm' hpc'))

end

end X86.Pilot.RdStr
