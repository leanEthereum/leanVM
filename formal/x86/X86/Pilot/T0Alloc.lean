module

public import X86.Pilot.T0AllocViews

/-!
# Thread 0's allocator call, lifted (gap G4)

`alloc_dexec`: at an allocator label of the view host (`Alloc.Libc`'s contracts), thread 0's step from a state related
by `Rel0` is a disciplined step of the oracle `O` (whose allocator calls are `endOracle`'s: `AllocInA`) reaching a
related state (`RelV`: the bytes `vAfter`, grown by the new blocks) of the call's outcome, or Abort. The call is local
(`localCall3_errnoW`), writes thread 0's bytes or bytes that were not data memory, and the owners between dispatches of
the outcome are its ghost update (`ownFrame_entry`). Its outcome is `Alloc.Libc`'s on the views (`views_of`,
`allocOracle_libc`).

Named hypotheses: `RegEnc` (the registry encodes any registry), the registry above user space, thread 0's `errno` off
the registry and apart from its `IN_TASK` byte, `WDepthFun` (a program fact, `wDepthFun_bin`).
-/

namespace X86.Pilot.T0Alloc

open Std X86 X86.End X86.Conc X86.Conc.Rel X86.Conc.Pool X86.Conc.SitesW X86.Pilot.DispatchKit X86.Pilot.PoolEnd
  X86.Pilot.T0Lift X86.Pilot.T0Rel X86.Pilot.T0LiftMain X86.Pilot.T0AllocKit X86.Pilot.T0AllocViews

@[expose] public section

theorem inWin {r p : BitVec 64} {S : Nat} (h1 : S ≤ r.toNat) (h2 : (r - BitVec.ofNat 64 S).toNat + (S + 8) ≤ 2 ^ 64)
    (h : InRange r 8 p) : InRange (r - BitVec.ofNat 64 S) (S + 8) p := by
  have := h1
  have := h2
  unfold InRange at *
  bv_omega

section
variable [Host] [AllocModel]

omit [Host] in
/-- **The call's footprint is in thread 0's bytes**: its stack window, its freed or moved block, its footprint. -/
theorem view_fp {V : BitVec 64 → Prop} {σ : CState} {t : Thread}
    {d : DataMem} {f : AllocFn} (hvw : ViewOf σ V d) (hB : Alloc.Base (t.view d).data)
    (hPM : f = .posixMemalign → Mapped d (reg t.cpu .rdi) 8 ∧ NoWrap (reg t.cpu .rdi) 8 ∧
      Apart (reg t.cpu .rdi) 8 AllocModel.base AllocModel.size)
    (hFR : (f = .free ∨ f = .realloc) → reg t.cpu .rdi = 0 ∨ ∃ n, Alloc.Owned (t.view d).data (reg t.cpu .rdi) n) :
    (∀ p, InRange (rspOf t.cpu - BitVec.ofNat 64 AllocModel.stack) (AllocModel.stack + 8) p → V p) ∧
      (∀ p, freedFp σ.live f (tdata t σ.mem) p → V p) ∧
      ∀ p, allocFp AllocModel.stack σ.live f (tdata t σ.mem) p → V p := by
  have hdV : ∀ p, (d.get? p).isSome → ¬ Alloc.Reg p → V p := fun p hs hr ↦ by
    rw [hvw.mem p hr] at hs
    exact Classical.byContradiction fun hv ↦ by rw [rget_not hv] at hs; cases hs
  have hwin : ∀ p, InRange (rspOf t.cpu - BitVec.ofNat 64 AllocModel.stack) (AllocModel.stack + 8) p → V p :=
    fun p hp ↦ hdV p (mapped_inR hB.wMap hp) (notReg hB.wG hB.wNw hp)
  have hblk : (f = .free ∨ f = .realloc) → ∀ n p, σ.live (reg t.cpu .rdi) = some n →
      InRange (reg t.cpu .rdi) n p → V p := fun hf n p hl hin ↦ by
    rcases hFR hf with h | ⟨k, hk, hmap, hnw, hap, -⟩
    · rw [h, ← hvw.live, AllocModel.live_null] at hl
      cases hl
    · change AllocModel.live d (reg t.cpu .rdi) = some k at hk
      rw [hvw.live, hl] at hk
      cases hk
      exact hdV p (mapped_inR hmap hin) (notReg hap hnw hin)
  have hfr : ∀ p, freedFp σ.live f (tdata t σ.mem) p → V p := fun p hp ↦ by
    cases f with
    | free => obtain ⟨n, hl, hin⟩ := hp; exact hblk (.inl rfl) n p hl hin
    | realloc => obtain ⟨n, hl, hin⟩ := hp; exact hblk (.inr rfl) n p hl hin
    | malloc | calloc | posixMemalign => exact hp.elim
  refine ⟨hwin, hfr, fun p hp ↦ ?_⟩
  rcases hp with hp | hp
  · exact hwin p hp
  cases f with
  | free => exact hfr p hp
  | realloc => exact hfr p hp
  | posixMemalign =>
    obtain ⟨hm, hnw, hap⟩ := hPM rfl
    exact hdV p (mapped_inR hm hp) (notReg hap hnw hp)
  | malloc | calloc => exact hp.elim

end

section
variable [XHostV] [AllocModel]

/-- **Thread 0's allocator call, lifted** (`lift_step`'s `hext` at an allocator label, before the other threads'
moves): a disciplined step of thread 0 reaching a related state of the call's outcome, or Abort. -/
theorem alloc_dexec (hlibc : Alloc.Libc) (hRE : RegEnc) (hreg : 2 ^ 47 ≤ AllocModel.base.toNat) {O : Oracle}
    {errno : BitVec 64 → BitVec 64 → Prop} (hAI : AllocInA O AllocModel.stack binAllocExt errno) {e : Env}
    (he : e.errno = errno) (hf : WDepthFun e) {fs : BitVec 64} (herrReg : ∀ p, errno fs p → ¬ Alloc.Reg p)
    (herrIT : ∀ p, errno fs p → p ≠ inTaskOf fs) {V : BitVec 64 → Prop} {s : MachineState} {x : CState × Ghost}
    {mid : MachineState → Prop} {c : Contract} (hR : Rel0 e fs V s x) (ha : (binAllocExt s.pc).isSome)
    (hc : XHost0.ext s.pc = some c) (hcall : extCall c s mid) :
    dexec3 O x.1 x.2 0 fun y ↦ (∃ s', mid s' ∧ RelV e fs s' y) ∨ Aborted y.1 := by
  obtain ⟨σ, g⟩ := x
  obtain ⟨t, d, ht, hrun, rfl, hvw, hI⟩ := hR
  obtain ⟨f, hfa⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨hpre, -, hpost⟩ := hcall
  obtain ⟨hB, hPM, hFR⟩ := libc_pre hlibc hfa hc hpre
  have h0 := hI.i0
  have ht0 : σ.threads e.i0 = some t := by rw [h0]; exact ht
  have hfs0 : t.fs = fs := hI.mt.fsEq t ht0
  obtain ⟨hwinV, hfrV, hfpV⟩ := view_fp hvw hB hPM hFR
  have hown : ∀ p, V p → g.own p = .thread 0 := fun p hv ↦ h0 ▸ own_of_V hI.own hI.v hv
  obtain ⟨ws, wk, pub, qw, hIP, hEO⟩ := hI.own
  obtain ⟨ws2, wk2, pub2, qw2, hIP2⟩ := hI.mt.idle
  have hgs : ∀ (m : DataMem) (p : BitVec 64), m[p]? = m.get? p := fun _ _ ↦ ExtHashMap.get?_eq_getElem?.symm
  -- thread 0's `errno`
  have hE : ∀ p, errno t.fs p → e.errno fs p := fun p hp ↦ by rw [he, ← hfs0]; exact hp
  have hEt : ∀ p, errno t.fs p → e.errno t.fs p := fun p hp ↦ by rw [he]; exact hp
  have herrV : ∀ p, errno t.fs p → ¬ V p := fun p hp hv ↦ (hI.v p hv).2.1 (.inr (.inl ⟨t, ht0, .inr (hEt p hp)⟩))
  have herrM : ∀ p, errno t.fs p → (σ.mem.get? p).isSome := fun p hp ↦ hI.mt.errMapped p (hE p hp)
  have hmain : ∀ {wsx : List WkD} {wkx : List Wk} {pubx : Nat} {qwx : Nat → Nat}, IdleP e σ wsx wkx pubx qwx →
      ∀ d ∈ wsx, ∀ p, errno t.fs p → ¬ wRegion e d p := fun {_ _ _ _} hIx d hd p hp ↦ by
    obtain ⟨u, hu, -, -, hws⟩ := hIx.main
    rw [ht0] at hu
    cases hu
    exact (hws d hd).2 p (hEt p hp)
  have herr : ∀ p, errno t.fs p → g.own p = .thread 0 ∧ (σ.mem[p]?).isSome := fun p hp ↦ by
    have hs := herrM p hp
    have hst := hI.mt.statics p (.inr (hE p hp))
    refine ⟨?_, by rw [hgs]; exact hs⟩
    rw [(hEO.1 p hs).2.2.2 hst.1 hst.2 (hmain hIP · · p hp), h0]
  -- what the call needs, and its locality
  have hfa' : binAllocExt t.pc = some f := hfa
  have hneed : AllocNeeds AllocModel.stack f σ t := ⟨fun i hi ↦ (hI.v _ (hwinV _ (inRange_of_lt hi))).1,
    fun hp i hi ↦ (hI.v _ (hfpV _ (by subst hp; exact .inr (inRange_of_lt hi)))).1⟩
  have hexD : ∃ σ', (allocOracleD AllocModel.stack binAllocExt).call t.pc 0 σ σ' := by
    by_cases hfree : f = .free ∧ reg t.cpu .rdi = 0
    · obtain ⟨rfl, h⟩ := hfree
      exact allocOracleD_fail _ _ hfa' ht 0 (.inl ⟨h, rfl⟩)
    · refine allocOracleD_total _ _ hfa' ht fun hff ↦ ?_
      subst hff
      rcases hFR (.inl rfl) with h | ⟨k, hk, -⟩
      · exact absurd ⟨rfl, h⟩ hfree
      · exact ⟨k, by rw [← hvw.live]; exact hk⟩
  have hown' : ∀ p, allocFp AllocModel.stack σ.live f (tdata t σ.mem) p → g.own p = .thread 0 :=
    fun p hp ↦ hown p (hfpV p hp)
  have hloc := localCall3_allocOracleA hfa' ht hneed (fun hpm p hp ↦ hown' p (by subst hpm; exact .inr hp))
    (fun p hp ↦ hown' p (.inl hp)) (localCall3_allocOracleD _ _ hfa' ht hown' hexD)
  have hlocE := localCall3_errnoW (errno := errno) (localCall3_guard hloc) ht herr
  have hexA := allocOracleA_total _ _ hfa' ht hneed fun _ ↦ hexD
  obtain ⟨hext, hiff⟩ := hAI t.pc (by rw [hfa']; rfl)
  refine ⟨fun t0 ht0' _ ↦ ?_, fun t0 ht0' _ _ ↦ ?_⟩
  rotate_left
  · rw [ht] at ht0'
    cases ht0'
    intro σ2 hu
    obtain ⟨h1, h2⟩ := hlocE σ2 hu
    exact ⟨h1.imp fun _ h ↦ (hiff _ _ _).mpr h,
      fun σ2' hc2 ↦ (h2 σ2' ((hiff _ _ _).mp hc2)).imp fun _ h ↦ ⟨(hiff _ _ _).mpr h.1, h.2⟩⟩
  rw [ht] at ht0'
  cases ht0'
  refine ⟨fun _ ↦ ⟨?_, fun σE hcE ↦ ?_⟩, fun hn ↦ absurd hext hn, fun hn ↦ absurd hext hn⟩
  · obtain ⟨σ1, h1⟩ := allocOracleA_guard_total hexA.choose_spec
    exact ⟨σ1, (hiff _ _ _).mpr (errnoW_of h1 ht fun p hp ↦ (herr p hp).2)⟩
  obtain ⟨t0, σ1, ht0', -, hcG, hthE, hWl, hWo, hWd⟩ := (hiff _ _ _).mp hcE
  rw [ht] at ht0'
  cases ht0'
  have hcG' := hcG
  obtain ⟨⟨-, hc1⟩, hg⟩ := hcG'
  rcases hc1 with ⟨hcD, -⟩ | ⟨f1, t1, -, -, ht1, rfl⟩
  rotate_left
  · rw [ht] at ht1
    cases ht1
    refine ⟨fun p hne ↦ ?_, g, ⟨fun p h ↦ absurd rfl h, hEO.2.2 0, fun _ _ ↦ rfl⟩,
      .inr ⟨0, { t with status := .aborted }, ?_, rfl⟩⟩
    · by_cases hp : errno t.fs p
      · exact .inl (herr p hp).1
      · exact absurd (hWo p hp) hne
    · rw [hthE]
      simp [abortAt, setThread]
  obtain ⟨⟨f', t0', t', hf', ht0', hth, hret, heff, hfr, -⟩, hkd, hfsk⟩ := hcD
  rw [hfa'] at hf'
  cases hf'
  rw [ht] at ht0'
  cases ht0'
  have ht1' : σ1.threads 0 = some t' := by rw [hth]; simp [setThread]
  have htE : σE.threads 0 = some t' := by rw [hthE]; exact ht1'
  have hthE' : ∀ j, j ≠ 0 → σE.threads j = σ.threads j := fun j hj ↦ by rw [hthE, hth, setThread_ne hj]
  have hfs' : t'.fs = t.fs := (hfsk t t' ht ht1').1
  have hst' : t'.status = .run := hret.1
  -- memory
  have hσ1 : ∀ p, ¬ V p → (σ.mem.get? p).isSome → σ1.mem.get? p = σ.mem.get? p := fun p hv hs ↦ by
    rw [← hgs, ← hgs]
    exact hfr p (fun h ↦ hv (hfpV p h)) (by rw [hgs]; exact hs)
  have hE1 : ∀ p, ¬ errno t.fs p → σE.mem.get? p = σ1.mem.get? p := fun p hp ↦ by
    rw [← hgs, ← hgs]; exact hWo p hp
  have hprotM : ∀ p, usesFn e σ p ∨ InRange numThreadsAddr 8 p → (σ.mem.get? p).isSome :=
    fun p hp ↦ prot_mapped hIP hI.mt hf hp
  have hVprot : ∀ p, usesFn e σ p ∨ InRange numThreadsAddr 8 p → ¬ V p :=
    fun p hp hv ↦ hp.elim (hI.v p hv).2.1 (hI.v p hv).2.2.1
  have hprot : ∀ {wsx : List WkD} {wkx : List Wk} {pubx : Nat} {qwx : Nat → Nat}, IdleP e σ wsx wkx pubx qwx →
      ∀ p, poolB p ∨ p = inTaskOf t.fs ∨ (∃ d ∈ wsx, wRegion e d p) ∨ InRange numThreadsAddr 8 p →
        σE.mem.get? p = σ.mem.get? p := fun {_ _ _ _} hIx p hp ↦ by
    have hu : usesFn e σ p ∨ InRange numThreadsAddr 8 p := by
      rcases hp with hb | rfl | ⟨d, hd, hw⟩ | hn
      · exact .inl (.inl hb)
      · exact .inl (.inr (.inl ⟨t, ht0, .inl rfl⟩))
      · exact .inl (usesFn_of_idle hIx hd hw)
      · exact .inr hn
    have hne : ¬ errno t.fs p := fun he' ↦ by
      rcases hp with hb | rfl | ⟨d, hd, hw⟩ | hn
      · exact (hI.mt.statics p (.inr (hE p he'))).1 hb
      · rw [hfs0] at he'
        exact herrIT _ he' rfl
      · exact hmain hIx d hd p he' hw
      · exact (hI.mt.statics p (.inr (hE p he'))).2 hn
    rw [hE1 p hne, hσ1 p (hVprot p hu) (hprotM p hu)]
  have hstat : t'.status = t.status := by rw [hst', hrun]
  have hIPE := idleP_move hIP h0 hthE' ht htE hstat hfs' (hprot hIP)
  have hIP2E := idleP_move hIP2 h0 hthE' ht htE hstat hfs' (hprot hIP2)
  have herrσ1 : ∀ p, errno t.fs p → σ1.mem.get? p = σ.mem.get? p := fun p hp ↦ hσ1 p (herrV p hp) (herrM p hp)
  have hMT : MTInv e fs σE := by
    refine ⟨⟨ws2, wk2, pub2, qw2, hIP2E⟩, fun p hb ↦ ?_, hI.mt.poolNum, fun u hu ↦ ?_, hI.mt.statics,
      fun p hp ↦ ?_⟩
    · rw [hprot hIP p (.inl hb)]; exact hI.mt.poolMapped p hb
    · rw [h0, htE] at hu
      cases hu
      rw [hfs', hfs0]
    · have hp' : errno t.fs p := by rw [hfs0, ← he]; exact hp
      have := (hWd p hp').mpr (by rw [hgs, herrσ1 p hp', ← hgs]; exact (herr p hp').2)
      rwa [hgs] at this
  -- the ghost
  have hfreeOwn : ∀ p, (σ.mem.get? p).isSome → σE.mem.get? p = none → g.own p = .thread 0 := fun p hs hn ↦ by
    by_cases hp : errno t.fs p
    · have h1 : (σ1.mem[p]?).isSome := by rw [hgs, herrσ1 p hp]; exact hs
      have h2 := (hWd p hp).mpr h1
      rw [hgs, hn] at h2
      cases h2
    · rw [hE1 p hp] at hn
      exact hown p (hfrV p (hkd f t hfa' ht p (by rw [hgs]; exact hs) (by rw [hgs]; exact hn)).1)
  have hOF := ownFrame_entry h0 hIP hEO hIPE hI.mt.poolNum hfreeOwn
  have hwr : ∀ p, σE.mem[p]? ≠ σ.mem[p]? → g.own p = .thread 0 ∨ σ.mem[p]? = none := fun p hne ↦ by
    by_cases hp : errno t.fs p
    · exact .inl (herr p hp).1
    rw [hgs, hgs, hE1 p hp] at hne
    cases hs : σ.mem.get? p with
    | none => exact .inr (by rw [hgs]; exact hs)
    | some v =>
      by_cases hv : V p
      · exact .inl (hown p hv)
      · exact absurd (hσ1 p hv (by rw [hs]; rfl)) hne
  -- the views
  have hN : ∀ p, X86.Conc.NewIn σ σE p → ¬ V p → σ.mem.get? p = none := fun p hn hv ↦ by
    obtain ⟨q, n, h1, h2, h3⟩ := hn
    rcases newIn_cases heff ⟨q, n, by rw [← hWl]; exact h1, h2, h3⟩ with h | h
    · rw [← hgs]; exact h
    · exact absurd (hfrV p h) hv
  obtain ⟨dv', hd1, hd2, hd3⟩ := hRE (restrictTo σE.mem (vAfter σ σE V) ∪ restrictTo d Alloc.Reg) σE.live
  have hviews : Views (xOut σ σE V) σ σE d dv' := views_of hvw (fun p hv ↦ (hI.v p hv).1) hN ⟨hd1, hd2, hd3⟩
    fun q n h1 h2 ↦ apart_of_guard hg hreg q n (by rw [← hWl]; exact h1) h2
  have hv1 : Views (xOut σ σE V) σ σ1 d dv' := hviews.congr hWl.symm fun p hx ↦ by
    have hne : ¬ errno t.fs p := fun hp ↦ hx ⟨herrV p hp, herrReg p (by rw [← hfs0]; exact hp), fun hn ↦ by
      have := herrM p hp
      rw [hN p hn (herrV p hp)] at this
      cases this⟩
    exact (hWo p hne).symm
  obtain ⟨c', hc', himp⟩ := allocOracle_libc hlibc hcG ht ht1' hst' hv1
  obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
  have hmid := hpost _ (himp hpre) hret.2.2.1
  have hretE : t'.pc = retOf (t.view d).data := by
    rw [hret.2.1]
    unfold retOf
    refine congrArg (fun o ↦ Int64.ofBitVec (BitVec.ofInt 64 (o.getD 0))) (loadInt_agree (Nat.le_refl 8)
      fun p hp ↦ ?_)
    have hv := hwinV p (inWin hB.sp hB.wNw hp)
    rw [hgs, hgs]
    show ExtHashMap.get? σ.mem p = ExtHashMap.get? d p
    rw [hvw.mem p (hI.v p hv).2.2.2, rget_of hv]
  refine ⟨hwr, entryGhost e σE ws, hOF, .inl ⟨_, hmid, ?_⟩⟩
  refine ⟨vAfter σ σE V, t', dv', htE, hst', ?_, ⟨fun p hr ↦ ?_, hd3⟩,
    ⟨h0, hMT, idleOwn_ghost hIPE hI.mt.poolNum, fun p hp ↦ ?_⟩⟩
  · show _ = (⟨_, t'.pc⟩ : MachineState)
    rw [hretE]
  · rw [hd1 p hr, get_union, rget_not hr, Option.none_or]
  · obtain ⟨hr, hs, hvn⟩ := hp
    have hσn : ¬ V p → (σ.mem.get? p) = none := fun hv ↦ hN p (hvn.resolve_left hv) hv
    refine ⟨hs, fun hu ↦ ?_, fun hn ↦ ?_, hr⟩
    · rw [usesFn_after h0 hthE' ht htE hfs' p] at hu
      by_cases hv : V p
      · exact (hI.v p hv).2.1 hu
      · have := hprotM p (.inl hu)
        rw [hσn hv] at this
        cases this
    · by_cases hv : V p
      · exact (hI.v p hv).2.2.1 hn
      · have := hprotM p (.inr hn)
        rw [hσn hv] at this
        cases this


/-- **An allocator call of the view host, lifted** (`t0_lift`'s `halloc`): the other threads around thread 0's call
(`around`, from `hw`), the call by `alloc_dexec`. -/
theorem alloc_hext (hlibc : Alloc.Libc) (hRE : RegEnc) (hreg : 2 ^ 47 ≤ AllocModel.base.toNat) {O : Oracle}
    {errno : BitVec 64 → BitVec 64 → Prop} (hAI : AllocInA O AllocModel.stack binAllocExt errno) {e : Env}
    (he : e.errno = errno) (hf : WDepthFun e) {fs : BitVec 64} (herrReg : ∀ p, errno fs p → ¬ Alloc.Reg p)
    (herrIT : ∀ p, errno fs p → p ≠ inTaskOf fs) {μ : CState × Ghost → Nat}
    (hw : ∀ s x, RelV e fs s x → ∀ i, i ≠ 0 → Enabled x.1 i →
      dexec3 O x.1 x.2 i fun y ↦ RelV e fs s y ∧ μ y < μ x)
    (s : MachineState) (x : CState × Ghost) (mid : MachineState → Prop) (c : Contract) (hR : RelV e fs s x)
    (ha : (binAllocExt s.pc).isSome) (hc : XHost0.ext s.pc = some c) (hcall : extCall c s mid) :
    DEventually3 O (fun y ↦ (∃ s', mid s' ∧ RelV e fs s' y) ∨ Aborted y.1) x :=
  around (S := RelV e fs s) (fun _ ⟨_, h⟩ ↦ rel0_enabled h) (hw s)
    (fun _ ⟨_, hy⟩ ↦ alloc_dexec hlibc hRE hreg hAI he hf herrReg herrIT hy ha hc hcall) x hR

/-- **Thread 0's lift with its allocator calls**: `t0_lift` with `halloc` discharged by `alloc_hext`; the idle
workers' `hw` (gap G3) and the named hypotheses `RegFree` (in the run's guard), `RegEnc` and the registry above user
space remain. -/
theorem t0_lift_alloc (hok : ProgStoresOk) (hlibc : Alloc.Libc) (hRE : RegEnc)
    (hreg : 2 ^ 47 ≤ AllocModel.base.toNat) {O : Oracle} (hX : ExtTraps O) {errno : BitVec 64 → BitVec 64 → Prop}
    (hAI : AllocInA O AllocModel.stack binAllocExt errno) {e : Env} (he : e.errno = errno) (hf : WDepthFun e)
    {fs : BitVec 64} (herrReg : ∀ p, errno fs p → ¬ Alloc.Reg p) (herrIT : ∀ p, errno fs p → p ≠ inTaskOf fs)
    {D : Nat} {X : Family → MachineData → Prop} (hS : DispatchSpecMTU O e D)
    (hXc : ∀ F m, X F m → T0DispRel.CallOkR e D F m)
    (hc : XHost0.ext (Labels.label dispatchLabel) = some (T0Disp.dispC D X))
    (hdom : ∀ a c, XHost0.ext a = some c → a = Labels.label dispatchLabel ∨ (binAllocExt a).isSome)
    {μ : CState × Ghost → Nat}
    (hw : ∀ s x, RelV e fs s x → ∀ i, i ≠ 0 → Enabled x.1 i →
      dexec3 O x.1 x.2 i fun y ↦ RelV e fs s y ∧ μ y < μ x)
    {G : MachineState → Prop} {s : MachineState} (h : Eventually (stepG RegFree) G s) (x : CState × Ghost)
    (hR : RelV e fs s x) : DEventually3 O (fun y ↦ (∃ s', G s' ∧ RelV e fs s' y) ∨ Aborted y.1) x :=
  t0_lift hok hX hS hXc hc hdom hw (alloc_hext hlibc hRE hreg hAI he hf herrReg herrIT hw) h x hR

end

end

end X86.Pilot.T0Alloc
