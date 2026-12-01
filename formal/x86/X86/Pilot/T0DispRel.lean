module

public import X86.Pilot.T0Disp

/-!
# `dispatch`'s call from thread 0's view, every family

`ext_dispRel0`: `lift_step`'s `hext` at `dispatch` for `Rel0`, the view host's contract there `dispC D X`, each family
whose `X` holds at the call carrying its call site's facts (`CallOkR`: `CallOk` for some closure the family reads). It
is `T0Disp.ext_dispC` with the view `d` of `Rel0`, the registry's bytes (`W := Alloc.Reg`) kept by the dispatch. The
per-family transport is `callIn`. `DispatchSpecMTU.mtl`: the Until form gives
`DispatchSpecMTL`.
-/

namespace X86.Pilot.T0DispRel

open Std X86 X86.End X86.Conc X86.Conc.Rel X86.Pilot.DispatchKit X86.Pilot.PoolEnd X86.Pilot.T0Lift
  X86.Pilot.T0Rel X86.Pilot.T0Bridge X86.Pilot.T0Disp

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [AllocModel] in
/-- **`DispatchSpecMTL` from the Until form.** -/
theorem _root_.X86.Pilot.PoolEnd.DispatchSpecMTU.mtl {O : Oracle} {e : Env} {D : Nat} (h : DispatchSpecMTU O e D) :
    DispatchSpecMTL O e D :=
  fun F σ t fs g ht hr hpc hP hE hI hG ↦ (h F σ t fs g ht hr hpc hP hE hI hG).toEventually

/-- **A call site's facts for a family**: `CallOk` for some closure the family reads. -/
def CallOkR (e : Env) (D : Nat) (F : Family) (m : MachineData) : Prop :=
  ∃ K, Reads F K ∧ CallOk e D F K m

/-- **The call's entry at the machine** from thread 0's view `d`: the precondition, `MTEntry`, the footprint in `V`,
the family reading the same on the machine, on `V` and on the view, the return address the same. -/
theorem callIn {e : Env} {D : Nat} {F : Family} {fs : BitVec 64} {N : DataMem} {V : BitVec 64 → Prop} {σ : CState}
    {g : Ghost}
    {t : Thread} {d : DataMem} (hvw : ViewOf σ V d) (hI : Inv0 e fs N V σ g) (hP : Pre D F (t.view d).data)
    (hC : CallOkR e D F (t.view d).data) :
    Pre D F (dstate σ t) ∧ MTEntry e D F σ t ∧
      (∀ p, F.ro (dstate σ t) p ∨ F.out (dstate σ t) 0 (nOf (dstate σ t)) p → V p) ∧
      SameFam F (dstate σ t) (tdata t (restrictTo σ.mem V)) ∧
      SameFam F (tdata t (restrictTo σ.mem V)) (tdata t d) ∧ retOf (tdata t d) = retOf (dstate σ t) := by
  obtain ⟨K, hK, hC⟩ := hC
  have hin : ∀ p, (d.get? p).isSome → ¬ Alloc.Reg p → V p ∧ σ.mem.get? p = d.get? p := fun p hs hr ↦ by
    rw [hvw.mem p hr] at hs ⊢
    have hv : V p := Classical.byContradiction fun hv ↦ by rw [rget_not hv] at hs; cases hs
    exact ⟨hv, (rget_of hv).symm⟩
  have hinV : ∀ p, (d.get? p).isSome → ¬ Alloc.Reg p → (restrictTo σ.mem V).get? p = d.get? p :=
    fun p _ hr ↦ (hvw.mem p hr).symm
  have hwin : ∀ p, InRange (stackWin (D + F.S) (t.view d).data) (D + F.S + 8) p → (d.get? p).isSome :=
    fun p hp ↦ mapped_inR hP.stack.2.2 hp
  have hFσ : SameFam F (t.view d).data (dstate σ t) :=
    hK t.cpu d σ.mem fun p hp ↦ (hin p (hC.clo p hp).1 (hC.clo p hp).2).2
  have hFV : SameFam F (t.view d).data { t.cpu with dmem := restrictTo σ.mem V } :=
    hK t.cpu d _ fun p hp ↦ hinV p (hC.clo p hp).1 (hC.clo p hp).2
  have hfpσ := fun p hp ↦ (hin p (hC.fp p hp).1 (hC.fp p hp).2).2
  have hwσ := fun p hp ↦ (hin p (hwin p hp) (hC.win p hp)).2
  have hfpV : ∀ p, F.ro (dstate σ t) p ∨ F.out (dstate σ t) 0 (nOf (dstate σ t)) p → V p := fun p hp ↦ by
    rw [hFσ.ro, hFσ.out] at hp
    exact (hin p (hC.fp p hp).1 (hC.fp p hp).2).1
  have hwV : ∀ p, InRange (stackWin (D + F.S) (dstate σ t)) (D + F.S + 8) p → V p := fun p hp ↦
    (hin p (hwin p hp) (hC.win p hp)).1
  refine ⟨pre_move hP hFσ hfpσ hwσ,
    { tasks := tasksWS_move hP hC.tasks hFσ hfpσ
      fn := hC.fn
      n := hC.n
      S := hC.S
      mapped := fun p hp ↦ (hI.v p (hfpV p hp)).1
      ro0 := fun hn p ho ↦ by
        rw [hFσ.out] at ho
        rw [hFσ.ro]
        exact hC.ro0 hn p ho
      numWin := fun p hn hw ↦ (hI.v p (hwV p hw)).2.2.1 hn
      numOut := fun p hn ho ↦ (hI.v p (hfpV p (.inr ho))).2.2.1 hn
      apart := fun p hp ↦ by
        rcases hp with hp | hp | hp
        · exact (hI.v p (hfpV p (.inl hp))).2.1
        · exact (hI.v p (hfpV p (.inr hp))).2.1
        · exact (hI.v p (hwV p hp)).2.1 },
    hfpV, sameFam_trans (sameFam_symm hFσ) hFV, sameFam_symm hFV, (retOf_agree hP.stack hwσ).symm⟩

/-- `NUM_THREADS` is none of the pool's bytes between dispatches. -/
theorem num_not_uses {e : Env} (hf : WDepthFun e) {fs : BitVec 64} {N : DataMem} {V : BitVec 64 → Prop}
    {σ : CState} {g : Ghost} (hI : Inv0 e fs N V σ g) {p : BitVec 64} (hp : InRange numThreadsAddr 8 p) :
    ¬ usesFn e σ p := by
  obtain ⟨ws, wk, pub, qw, hIP⟩ := hI.mt.idle
  rintro (hb | ⟨u, hu, hq⟩ | ⟨j, u, o, hj, hu, hdo, hw⟩)
  · exact hI.mt.poolNum p hb hp
  · rw [hI.mt.fsEq u hu] at hq
    exact (hI.mt.statics p hq).2 hp
  · obtain ⟨d, hd, hwd⟩ := hIP.wk_of_uses hf hj hu hdo hw
    exact (hIP.wapart d hd p hwd).2.1 hp

/-- **`dispatch`'s call from thread 0's view, lifted** (`lift_step`'s `hext` at `dispatch` for `Rel0`): from
`DispatchSpecMTU` and each family's call site facts, the run reaches a state related (same `V`) to an outcome of the
call, or Abort. -/
theorem ext_dispRel0 {O : Oracle} {e : Env} (hf : WDepthFun e) {D : Nat} (hS : DispatchSpecMTU O e D)
    {X : Family → MachineData → Prop} (hX : ∀ F m, X F m → CallOkR e D F m) {fs : BitVec 64} {N : DataMem}
    {V : BitVec 64 → Prop} (s : MachineState) (x : CState × Ghost) (mid : MachineState → Prop)
    (hR : Rel0 e fs N V s x) (hpc : s.pc = Labels.label dispatchLabel) (hc : extCall (dispC D X) s mid) :
    DEventually3 O (fun y ↦ (∃ s', mid s' ∧ Rel0 e fs N V s' y) ∨ Aborted y.1) x := by
  refine ext_dispC hS (R := Rel0 e fs N V) (fun s x hR hpc ⟨F0, hP0, hX0⟩ ↦ ?_) s x mid hR hpc hc
  obtain ⟨σ, g⟩ := x
  obtain ⟨t, d, ht, hrun, rfl, hvw, hI⟩ := hR
  have hVr : ∀ p, V p → ¬ Alloc.Reg p := fun p hv ↦ (hI.v p hv).2.2.2
  obtain ⟨-, -, -, -, -, hret0⟩ := callIn hvw hI hP0 (hX F0 _ hX0)
  obtain ⟨K0, -, hC0⟩ := hX F0 _ hX0
  refine ⟨t, V, Alloc.Reg, d, fs, by rw [hI.i0]; exact ht, hrun, hpc, rfl, hvw.mem, hVr, hI.mt, hI.own,
    by rw [← hret0]; exact hC0.ret, fun p hv ↦ ⟨(hI.v p hv).1, (hI.v p hv).2.1⟩, hret0,
    fun p hp ↦ ⟨by rw [(hI.fix.1 p hp).1]; exact (hI.fix.1 p hp).2, num_not_uses hf hI hp⟩,
    fun F hP hXF ↦ ?_, fun y t' ht' hst _ _ hI' hG' hl hVy hNy hmk hUy _ ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, -⟩ := callIn hvw hI hP (hX F _ hXF)
    exact ⟨h1, h2, h3, h4, h5⟩
  have hdQ : ∀ p, Alloc.Reg p → (restrictTo y.1.mem V ∪ restrictTo d Alloc.Reg).get? p = d.get? p := fun p hr ↦ by
    rw [get_union, rget_of hr, rget_not fun hv ↦ hVr p hv hr]
    cases d.get? p <;> rfl
  refine ⟨t', _, by rw [← hI.i0]; exact ht', hst, rfl, ⟨fun p hr ↦ ?_, fun q ↦ ?_⟩,
    ⟨hI.i0, hI', hG', fun p hv ↦ ⟨(hVy p hv).1, (hVy p hv).2, (hI.v p hv).2.2⟩,
      ⟨fun p hp ↦ by rw [hNy p hp]; exact hI.fix.1 p hp, fun p hr hN ↦ hmk p (hI.fix.2 p hr hN)⟩,
      fun p hr hN ↦ hUy p (hI.fix.2 p hr hN) (hI.reg p hr hN)⟩⟩
  · rw [get_union, rget_not hr, Option.none_or]
  · show AllocModel.live _ q = y.1.live q
    rw [AllocModel.live_congr fun i _ ↦ hdQ _ (DispatchKit.inRange_self AllocModel.base_nw ‹_›), hvw.live, hl]

end

end

end X86.Pilot.T0DispRel
