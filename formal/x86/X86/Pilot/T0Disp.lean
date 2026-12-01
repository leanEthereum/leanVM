module

public import X86.Pilot.T0Lift
public import X86.Pilot.PoolEndU
public import X86.Cfg.UntilExit
public import X86.Pilot.T0Bridge

/-!
# `dispatch` in the view host for every family

The view host's contract at `dispatch` (`dispC D X`): its precondition some family's `Pre D F ∧ X F`, its
postcondition `Post D F` for every family whose precondition holds and the `%fs` base kept (as `Alloc.Libc.fsKept`
asks of every contract), no return asked (`aborts`). It gives `DispSpecX D X` (`dispC_spec`, which is its statement
unfolded).

Its call lifts (`ext_dispC`, `lift_step`'s `hext`) by the first return of thread 0, ghost-free: the plain moves from
the call through states where thread 0 has not returned and no thread aborted (`InD`) to the first that leaves them
(`Exit`). For one family whose precondition holds the machine inevitably ends such an exit with the owners between
dispatches, or aborts (`liveRet`, from `DispatchSpecMTU` and `live_exit`); for every family whose precondition holds,
the end of every such exit is `dispatch`'s return (`MTPost`) or Abort (`safeRet`, from `until_exit`): the run never
steps from a returned state, as thread 0 is inside `dispatch` there (`InR`), the return address not the pool's code.
-/

namespace X86.Pilot.T0Disp

open Std X86 X86.Conc X86.Conc.Rel X86.Pilot.DispatchKit X86.Pilot.PoolEnd X86.Pilot.T0Rel X86.Pilot.T0Bridge

@[expose] public section

section
variable [Host]

/-- **Thread 0 not returned from `dispatch`** entered at `σ`, `t`, and no thread aborted. -/
def InD (e : Env) (σ : CState) (t : Thread) (y : CState) : Prop := ¬ Ret0 e σ t y ∧ ¬ Aborted y

end

section
variable [XHostV]

theorem goal_out {e : Env} {D : Nat} {F : Family} {σ : CState} {t : Thread} {fs : BitVec 64} (y : CState × Ghost)
    (h : (MTPost e D F σ t fs y.1 ∧ IdleOwn e y.1 y.2 ∧ y.1.live = σ.live) ∨ Aborted y.1) : ¬ InD e σ t y.1 :=
  fun hj ↦ h.elim (fun h ↦ hj.1 h.1.ret0) hj.2

/-- At the end of an exit, inside `dispatch` means Abort. -/
theorem end_inR {e : Env} {σ : CState} {t : Thread} {y : CState} (hret : ¬ poolPc e (retOf (dstate σ t)))
    (hn : ¬ InD e σ t y) (hi : InR e (dstate σ t) y) : Aborted y :=
  Classical.byContradiction fun ha ↦ hn ⟨InR.not_ret0 hi hret, ha⟩

/-- **Safety**: the end of every exit from `InD` is `dispatch`'s return for each family whose precondition holds,
with the registry, or Abort. -/
theorem safeRet {O : Oracle} {e : Env} {D : Nat} (hS : DispatchSpecMTU O e D) {F : Family} {σ : CState}
    {t : Thread} {fs : BitVec 64} {g : Ghost} (ht : σ.threads e.i0 = some t) (hrun : t.status = .run)
    (hpc : t.pc = Labels.label X86.End.dispatchLabel) (hP : Pre D F (dstate σ t)) (hE : MTEntry e D F σ t)
    (hI : MTInv e fs σ) (hG : IdleOwn e σ g) (hret : ¬ poolPc e (retOf (dstate σ t))) {σ' : CState}
    (hx : Exit O (InD e σ t) σ σ') : (MTPost e D F σ t fs σ' ∧ σ'.live = σ.live) ∨ Aborted σ' := by
  obtain ⟨g', h⟩ := until_exit goal_out (hS F σ t fs g ht hrun hpc hP hE hI hG) σ' hx
  rcases h with (⟨hp, -, hl⟩ | ha) | hi
  · exact .inl ⟨hp, hl⟩
  · exact .inr ha
  · exact .inr (end_inR hret hx.last hi)

/-- **Liveness**: from one family whose precondition holds, the machine inevitably ends an exit from `InD` with the
owners between dispatches, or aborts. -/
theorem liveRet {O : Oracle} {e : Env} {D : Nat} (hS : DispatchSpecMTU O e D) {F : Family} {σ : CState}
    {t : Thread} {fs : BitVec 64} {g : Ghost} (ht : σ.threads e.i0 = some t) (hrun : t.status = .run)
    (hpc : t.pc = Labels.label X86.End.dispatchLabel) (hP : Pre D F (dstate σ t)) (hE : MTEntry e D F σ t)
    (hI : MTInv e fs σ) (hG : IdleOwn e σ g) (hret : ¬ poolPc e (retOf (dstate σ t))) :
    DEventually3 O (fun y ↦ (Exit O (InD e σ t) σ y.1 ∧ IdleOwn e y.1 y.2) ∨ Aborted y.1) (σ, g) := by
  refine eventually_weaken _ _ _ _ (fun y ⟨hx, h⟩ ↦ ?_)
    (live_exit goal_out (hS F σ t fs g ht hrun hpc hP hE hI hG) _ fun _ h ↦ h)
  rcases h with (⟨-, hG', -⟩ | ha) | hi
  · exact .inl ⟨hx, hG'⟩
  · exact .inr ha
  · exact .inr (end_inR hret hx.last hi)

/-- **`dispatch`'s contract in the view host** with entry condition `X`: some family's precondition, `Post` for every
family whose precondition holds, the `%fs` base kept. -/
def dispC (D : Nat) (X : Family → MachineData → Prop) : Contract :=
  ⟨fun m ↦ ∃ F, Pre D F m ∧ X F m,
    fun m m' ↦ (∀ F, Pre D F m → X F m → Post D F m m') ∧ m'.regs.fsBase = m.regs.fsBase, true⟩

/-- **`DispSpecX D X` from `dispC`** (its statement unfolded). -/
theorem dispC_spec {D : Nat} {X : Family → MachineData → Prop}
    (hc : XHost0.ext (Labels.label X86.End.dispatchLabel) = some (dispC D X)) (F : Family) :
    Spec (Labels.label X86.End.dispatchLabel) (fun m ↦ Pre D F m ∧ X F m) (Post D F) := by
  intro m hm
  refine .step _ (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post D F m st.data) ?_
    fun st h ↦ .done st h
  unfold stepX
  dsimp only
  rw [hc]
  exact ⟨⟨F, hm⟩, fun hb ↦ Bool.noConfusion hb, fun d hd hsp ↦ ⟨rfl, hsp, hd.1 F hm.1 hm.2⟩⟩

/-- **A call of `dispC`, lifted** (`lift_step`'s `hext` at `dispatch`), the relation `R` bridged to the machine at the
call (`hin`: thread 0 at `dispatch`, its view `d` the machine's memory on the bytes `V` and anything on the bytes `W`
apart from `V` (the registry), `MTInv`, the owners, the return address not the pool's code and read the same, and for
each family whose precondition holds on the view: its precondition, `MTEntry`, the footprint in `V`, the family reading
the same) and back at the return (thread 0 returned with `MTInv`, the owners, the registry, `V` still data memory apart
from the pool's bytes, and `Post` for each such family from the view to the view on `V` and `d` on `W`). -/
theorem ext_dispC {O : Oracle} {e : Env} {D : Nat} (hS : DispatchSpecMTU O e D) {X : Family → MachineData → Prop}
    {R : MachineState → CState × Ghost → Prop}
    (hin : ∀ s x, R s x → s.pc = Labels.label X86.End.dispatchLabel → (∃ F, Pre D F s.data ∧ X F s.data) →
      ∃ t V W d fs, x.1.threads e.i0 = some t ∧
      t.status = .run ∧ t.pc = Labels.label X86.End.dispatchLabel ∧ s.data = tdata t d ∧
      (∀ p, ¬ W p → d.get? p = (restrictTo x.1.mem V).get? p) ∧ (∀ p, V p → ¬ W p) ∧
      MTInv e fs x.1 ∧ IdleOwn e x.1 x.2 ∧ ¬ poolPc e (retOf (dstate x.1 t)) ∧
      (∀ p, V p → (x.1.mem.get? p).isSome ∧ ¬ usesFn e x.1 p) ∧ retOf (tdata t d) = retOf (dstate x.1 t) ∧
      (∀ p, InRange X86.End.numThreadsAddr 8 p → (x.1.mem.get? p).isSome ∧ ¬ usesFn e x.1 p) ∧
      (∀ F, Pre D F s.data → X F s.data → Pre D F (dstate x.1 t) ∧ MTEntry e D F x.1 t ∧
        (∀ p, F.ro (dstate x.1 t) p ∨ F.out (dstate x.1 t) 0 (nOf (dstate x.1 t)) p → V p) ∧
        SameFam F (dstate x.1 t) (tdata t (restrictTo x.1.mem V)) ∧
        SameFam F (tdata t (restrictTo x.1.mem V)) (tdata t d)) ∧
      ∀ y t', y.1.threads e.i0 = some t' → t'.status = .run → t'.pc = retOf (dstate x.1 t) →
        rspOf t'.cpu = rspOf t.cpu + 8#64 → MTInv e fs y.1 → IdleOwn e y.1 y.2 → y.1.live = x.1.live →
        (∀ p, V p → (y.1.mem.get? p).isSome ∧ ¬ usesFn e y.1 p) →
        (∀ p, InRange X86.End.numThreadsAddr 8 p → y.1.mem.get? p = x.1.mem.get? p) →
        (∀ p, (x.1.mem.get? p).isSome → (y.1.mem.get? p).isSome) →
        (∀ p, (x.1.mem.get? p).isSome → ¬ usesFn e x.1 p → ¬ usesFn e y.1 p) →
        (∀ F, Pre D F s.data → X F s.data →
          Post D F (tdata t d) (tdata t' (restrictTo y.1.mem V ∪ restrictTo d W))) →
        R ⟨tdata t' (restrictTo y.1.mem V ∪ restrictTo d W), t'.pc⟩ y)
    (s : MachineState) (x : CState × Ghost) (mid : MachineState → Prop) (hR : R s x)
    (hpcs : s.pc = Labels.label X86.End.dispatchLabel) (hc : extCall (dispC D X) s mid) :
    DEventually3 O (fun y ↦ (∃ s', mid s' ∧ R s' y) ∨ Aborted y.1) x := by
  obtain ⟨σ, g⟩ := x
  obtain ⟨⟨F0, hP0, hX0⟩, -, hpost⟩ := hc
  obtain ⟨t, V, W, d, fs, ht, hrun, hpc, hsd, hdW, hVW, hI, hG, hret, hV, hretE, hNum, hF, hout⟩ :=
    hin s (σ, g) hR hpcs ⟨F0, hP0, hX0⟩
  obtain ⟨hPm0, hE0, -, -⟩ := hF F0 hP0 hX0
  refine eventually_weaken _ _ _ _ (fun y h ↦ ?_) (liveRet hS ht hrun hpc hPm0 hE0 hI hG hret)
  rcases h with ⟨hx, hG'⟩ | ha
  rotate_left
  · exact .inr ha
  have hsafe : ∀ F, Pre D F s.data → X F s.data → (MTPost e D F σ t fs y.1 ∧ y.1.live = σ.live) ∨ Aborted y.1 :=
    fun F hP hX ↦ safeRet hS ht hrun hpc (hF F hP hX).1 (hF F hP hX).2.1 hI hG hret hx
  by_cases ha : Aborted y.1
  · exact .inr ha
  refine .inl ?_
  obtain ⟨hp0, hl⟩ := (hsafe F0 hP0 hX0).resolve_right ha
  have hI' := hI.post hp0
  obtain ⟨t', ht', hst, hpc', hrsp, -, -, hInv, -, -, hfr⟩ := hp0
  let d' := restrictTo y.1.mem V ∪ restrictTo d W
  have hd' : ∀ p, d'.get? p = ((restrictTo d W).get? p).or ((restrictTo y.1.mem V).get? p) := fun _ ↦ get_union
  have hVy : ∀ p, V p → (y.1.mem.get? p).isSome ∧ ¬ usesFn e y.1 p := fun p hv ↦
    ⟨hInv.2.1 p (hV p hv).1, fun hu ↦ (hInv.2.2.2 p hu).elim (hV p hv).2 fun h ↦ h (hV p hv).1⟩
  have hpo : ∀ F, Pre D F s.data → X F s.data → Post D F (tdata t d) (tdata t' d') := fun F hP hX ↦ by
    obtain ⟨hPm, -, hfp, hSF, hSV⟩ := hF F hP hX
    obtain ⟨t'', ht'', hq⟩ := ((hsafe F hP hX).resolve_right ha).1.view hPm hV hfp hSF
    rw [ht'] at ht''
    obtain rfl := Option.some.inj ht''
    refine post_frame (Q := fun p ↦ ¬ W p) hq hSV (fun s e p hs he ho ↦ ?_) (fun p hp ↦ ?_)
      (fun p hw ↦ ⟨hdW p hw, by rw [hd', rget_not hw, Option.none_or]⟩) fun p hw ↦ ?_
    · exact (congrFun (congrFun (congrFun hSF.out 0) _) p).mpr
        (hPm.sub s e p hs he ((congrFun (congrFun (congrFun hSF.out s) e) p).mp ho)).1
    · exact hVW p (hfp p (hp.imp (congrFun hSF.ro p).mp (congrFun (congrFun (congrFun hSF.out 0) _) p).mp))
    · have hw' : W p := Classical.not_not.mp hw
      rw [hd', rget_of hw', rget_not fun hv ↦ hVW p hv hw']
      cases d.get? p <;> rfl
  have hNy : ∀ p, InRange X86.End.numThreadsAddr 8 p → y.1.mem.get? p = σ.mem.get? p := fun p hp ↦ by
    obtain ⟨hm, hu⟩ := hNum p hp
    refine hfr p hm fun h ↦ ?_
    rcases h with h | h | h | h
    · exact hE0.numOut p hp h
    · exact hE0.numWin p hp (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
    · exact hu h
    · exact (hInv.2.2.2 p h).elim hu fun h' ↦ h' hm
  refine ⟨_, ?_, hout y t' ht' hst hpc' hrsp hI' hG' hl hVy hNy (fun p hp ↦ hInv.2.1 p hp)
    (fun p hm hn hu ↦ (hInv.2.2.2 p hu).elim hn fun h ↦ h hm) fun F hP hX ↦ hpo F hP hX⟩
  have hr : t'.pc = retOf s.data := by rw [hpc', hsd, hretE]
  rw [hr]
  have hfs : t'.fs = t.fs := by rw [hI'.fsEq t' ht', hI.fsEq t ht]
  refine hpost _ ⟨fun F hP hX ↦ by rw [hsd]; exact hpo F hP hX, by rw [hsd]; exact UInt64.toBitVec_inj.mp hfs⟩ ?_
  show rspOf t'.cpu = rspOf s.data + 8#64
  rw [hsd, hrsp]
  rfl

end

end

end X86.Pilot.T0Disp
