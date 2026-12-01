module

public import X86.Pilot.T0Full
public import X86.Pilot.T0Goal
public import X86.Pilot.PoolEndStores
public import X86.Pilot.PoolEndU
public import X86.Cfg.TsoRed3Final
public import X86.Cfg.TsoKrakenRed2
public import X86.Cfg.EndOracleFacts
public import X86.Cfg.PoolSegImage
public import X86.Cfg.PoolEndDepth

/-!
# The multithreaded end statement, assembled (S6)

`endMT_of`: `X86.EndMT.EndStatementMT T entry` in a view host of the program (`XHostV`: the allocator's labels with
`Alloc.Libc`'s contracts, `dispatch` with `dispC D X`, nothing else), from:

* `hx`, the program side: from thread 0's view at the entry (`T0Entry.d0`: memory off the pool's bytes,
  `NUM_THREADS`, its `errno`) the view host's run, every Kraken step not reading the registry (`RegFree`), reaches the
  return with `End.Post` (`T0Goal.GoalV`);
* `hXc`, each dispatch call site's facts (`CallOkR`), and `Fits T`;
* the registry's named facts (`RegEnc`, the registry above user space);
* `htr`, the goal's transfer from the reduction's (`TsoGoal3` of the SC goal `QSC`: thread 0 returned with `PostMT`
  on SC memory, still related to its view) to `GoalMT` on the TSO state (thread 0's TSO view, `Quiet`).

The rest is proved: `rel0_entry` (the entry), `t0_full` (the lift, the pool's facts discharged for the binary at
`endOracle`), `goal_sc` (S5 on SC), `tsoReduction3`.
-/

namespace X86.Pilot.T0End

open Std X86 X86.End X86.EndMT X86.Conc X86.Conc.Rel X86.Pilot.PoolEnd X86.Pilot.T0Rel X86.Pilot.T0Entry
  X86.Pilot.T0Goal X86.Pilot.T0Full X86.Pilot.T0LiftMain X86.Pilot.T0Disp X86.Pilot.T0DispRel X86.Pilot.T0AllocViews
  X86.Pilot.DispatchKit

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The SC goal** handed to the reduction: Abort, or thread 0 returned with `PostMT` on SC memory and related to
its view with the entry's memory kept. -/
def QSC (T : Target) (errno : BitVec 64 → BitVec 64 → Prop) (e : Env) (σ0 : CState) (t0 : Thread)
    (σ : CState) : Prop :=
  Aborted σ ∨ GoalSC T errno σ0 t0 σ ∧ ∃ g s' V, Rel0 e t0.fs σ0.mem V s' (σ, g)

/-- **The multithreaded end statement** from the program side's run in the view host, the call sites' facts, the
registry's named facts and the goal's transfer from x86-TSO's reduction. -/
theorem endMT_of {T : Target} {entry : Int64} (h : Host.prog = X86.Code.prog)
    (hstT : T.statics = X86.Code.statics) (hlibc : Alloc.Libc) (hRE : RegEnc)
    (hreg : 2 ^ 47 ≤ AllocModel.base.toNat) (hfit : Fits T) {D : Nat} (hD : AllocModel.stack + 152 ≤ D)
    {X : Family → MachineData → Prop}
    (hXc : ∀ stk img errno F m, X F m → CallOkR (endEnv stk img errno AllocModel.stack) D F m)
    (hc : XHost0.ext (Labels.label dispatchLabel) = some (dispC D X))
    (hdom : ∀ a c, XHost0.ext a = some c → a = Labels.label dispatchLabel ∨ (binAllocExt a).isSome)
    (hx : ∀ (stk : Nat) (img : List UInt8) (errno : BitVec 64 → BitVec 64 → Prop), ConcEnv stk img errno →
      ∀ σ t, Single σ t → t.pc = entry → PreMT T errno σ t →
        Eventually (stepG RegFree) (GoalV T (tdata t (d0 (endEnv stk img errno AllocModel.stack) σ)))
          (t.view (d0 (endEnv stk img errno AllocModel.stack) σ)))
    (htr : ∀ (stk : Nat) (img : List UInt8) (errno : BitVec 64 → BitVec 64 → Prop), ConcEnv stk img errno →
      ∀ σ t, Single σ t → t.pc = entry → PreMT T errno σ t → ∀ τ,
        TsoGoal3 (endOracle stk img errno AllocModel.stack)
          (QSC T errno (endEnv stk img errno AllocModel.stack) σ t) τ →
        GoalMT T (endOracle stk img errno AllocModel.stack) errno σ t τ) :
    EndStatementMT T entry := by
  intro hA stk img errno hce σ t hs hpc hpre
  let e := endEnv stk img errno AllocModel.stack
  have ha := hpre.pre.1
  have hst : X86.Code.statics.AtBinary := hstT ▸ ha.staticsAtBinary
  have hlow := ha.labelsLow
  have hS := dispatchSpecMTU_end h hst hlow hA hce hD
  have hok := progStoresOk_bin h
  obtain ⟨g, hR0⟩ := rel0_entry (stk := stk) (img := img) (stack := AllocModel.stack) hpre hs
  have hstk : poolStackBytes ≤ stk := hce.stk
  have hal := hA.allocStack
  have hrun := t0_full hok hlibc hRE hreg (O2 := allocO errno AllocModel.stack) (e := e) (envOk_end h hst hce _)
    (extTraps_end h stk img errno _) (keepsRunning_endOracle stk img errno _) (wDepthFun_bin h rfl rfl)
    (by show 80 ≤ stk; unfold poolStackBytes at hstk; omega)
    (by show AllocModel.stack + 88 ≤ stk; unfold poolStackBytes allocStackBytes at *; omega)
    (segImg_bin h hst hlow) (allocInA_endOracle (allocPoolApart_bin h) stk img errno _) rfl
    (fun p hp ↦ (hpre.errno p hp).2.2.1) (fun p hp ↦ hce.errnoInTask _ p hp) hS (hXc stk img errno) hc hdom
    (hx stk img errno hce σ t hs hpc hpre) (σ, g) ⟨_, hR0⟩
  have hQ : DEventually3 (endOracle stk img errno AllocModel.stack) (fun y ↦ QSC T errno e σ t y.1) (σ, g) :=
    eventually_weaken _ _ _ _ (fun y hy ↦ by
      rcases hy with ⟨s', hG, V, hR⟩ | hab
      · exact .inr ⟨goal_sc hpre hs rfl rfl hfit hG hR, y.2, s', V, hR⟩
      · exact .inl hab) hrun
  exact eventually_weaken _ _ _ _ (fun τ hτ ↦ htr stk img errno hce σ t hs hpc hpre τ hτ)
    (tsoReduction3 (keepsRunning_endOracle stk img errno _) krakenFrame krakenFrameConv krakenKeeps
      (krakenStores hok) _ σ g hQ)

end

end

end X86.Pilot.T0End
