module

public import X86.Pilot.T0Full
public import X86.Pilot.T0Post
public import X86.Pilot.T0QuietInv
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

* `hx`, the program side, open: from thread 0's view at the entry (`T0Entry.d0`: memory off the pool's bytes,
  `NUM_THREADS`, its `errno`) the view host's run, every Kraken step not reading the registry (`RegFree`), reaches the
  return with `End.Post` (`T0Goal.GoalV`). It is a second whole-program obligation, not the single-thread one
  (`X86Open` over trap hosts, from `Pre`): `d0` lacks the statics `Pre`'s `Args.statics` asks mapped, and its steps
  are guarded;
* `hXc`, each dispatch call site's facts (`CallOkR`), open with `hx`;
* `Fits T`, `T.statics` the program's (the target's);
* the host's shape: the program, `Alloc.Libc`, `dispC D X` at `dispatch` (`hc`), nothing but libc's contracts
  elsewhere (`hdom`), `dispatch`'s own stack `hD`;
* the allocator model's registry facts: `RegEnc` (it holds every registry an allocator call makes) and the registry
  above user space.

Every hypothesis but `hx` and `hXc` holds at once in one host and model (`EndMTGate.endMT_gate`).

The rest is proved: `rel0_entry` (the entry), `t0_full` (the lift, the pool's facts discharged for the binary at
`endOracle`), the tracked reduction (`tsoReductionT`, the parked states stepping on: `T0Tso.closedOut_park`) and its
goal parked (`T0Tso.parkedT_of`), thread 0's return with `PostMT` on its TSO view (`T0Post.parkedT_post`), the other
threads done there (`T0QuietInv.quiet_of`).
-/

namespace X86.Pilot.T0End

open Std X86 X86.End X86.EndMT X86.Conc X86.Conc.Rel X86.Pilot.PoolEnd X86.Pilot.T0Rel X86.Pilot.T0Entry
  X86.Pilot.T0Goal X86.Pilot.T0Full X86.Pilot.T0LiftMain X86.Pilot.T0Disp X86.Pilot.T0DispRel X86.Pilot.T0AllocViews
  X86.Pilot.DispatchKit X86.Pilot.T0Tso

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The multithreaded end statement** from the program side's run in the view host, the call sites' facts and the
registry's named facts. -/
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
          (t.view (d0 (endEnv stk img errno AllocModel.stack) σ))) :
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
  have h80 : 80 ≤ e.stk := by show 80 ≤ stk; unfold poolStackBytes at hstk; omega
  have h88 : e.ostack + 88 ≤ e.stk := by
    show AllocModel.stack + 88 ≤ stk; unfold poolStackBytes allocStackBytes at *; omega
  have hE := envOk_end h hst hce AllocModel.stack
  have hX := extTraps_end h stk img errno AllocModel.stack
  have hKR := keepsRunning_endOracle stk img errno AllocModel.stack
  have hseg := segImg_bin h hst hlow
  have hrun := t0_full hok hlibc hRE hreg (O2 := allocO errno AllocModel.stack) (e := e) hE hX hKR
    (wDepthFun_bin h rfl rfl) h80 h88 hseg (allocInA_endOracle (allocPoolApart_bin h) stk img errno _) rfl
    (fun p hp ↦ (hpre.errno p hp).2.2.1) (fun p hp ↦ hce.errnoInTask _ p hp) hS (hXc stk img errno) hc hdom
    (hx stk img errno hce σ t hs hpc hpre) (σ, g) ⟨_, hR0⟩
  have hQ : DEventually3 (endOracle stk img errno AllocModel.stack) (QSCG T e σ t) (σ, g) :=
    eventually_weaken _ _ _ _ (fun y hy ↦ by
      rcases hy with ⟨s', hG, V, hR⟩ | hab
      · exact .inr ⟨s', V, hG, hR⟩
      · exact .inl hab) hrun
  have hG := closedOut_park hE hX hKR hok (wDepthFun_bin h rfl rfl) h80 h88 hseg hpre hs rfl rfl hfit
  exact eventually_weaken _ _ _ _
    (fun τ hτ ↦ (parkedT_of hE hX hKR hok (wDepthFun_bin h rfl rfl) h80 h88 hseg hpre hs rfl rfl hfit hτ).elim
      .inl fun hP ↦ by
        obtain ⟨t', h1, h2, h3, h4⟩ := T0Post.parkedT_post krakenKeeps (krakenStores hok) hpre hs rfl rfl hfit hP
        exact .inr ⟨t', h1, h2, h3, h4, T0QuietInv.quiet_of hE hX hKR hok (wDepthFun_bin h rfl rfl) h80 h88 hseg
          krakenFrame krakenFrameConv krakenKeeps (krakenStores hok)
          (T0QuietOracle.abortEverywhere_endOracle stk img errno AllocModel.stack) hpre hs rfl rfl hfit hP⟩)
    (tsoReductionT hKR krakenFrame krakenFrameConv krakenKeeps (krakenStores hok) (Qd := Aborted)
      (fun _ h ↦ .inl h) hG (fun _ h ↦ .inl h) hQ)

end

/-- The view host's exempt label is `dispatch`'s (`hc` and `XHostV` name the same function). -/
theorem exemptL_eq : exemptL = dispatchLabel := rfl

end

end X86.Pilot.T0End
