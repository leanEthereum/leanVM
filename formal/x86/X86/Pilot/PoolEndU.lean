module

public import X86.Pilot.PoolEndMT
public import X86.Cfg.PoolEndAU

/-!
# `dispatch`'s contract on the multithreaded machine in Until form

`DispatchSpecMTU O e D`: `DispatchSpecMT` with every step of the run from a state where thread 0 is inside `dispatch`
(`InR`: its `IN_TASK` byte set, or at the pool's code, or RSP other than the return's), the goal also keeping the
registry (the families here do not allocate). `dispatchSpecMTU_end`: the binary meets it at `endOracle`, from the
pool's obligation in Until form (`poolCode2R_endU`) and the lift in Until form (`dispatchLiftRU`). `DispatchSpecMTU.mt`:
it gives `DispatchSpecMT`.

`Ret0 e σ t y`: thread 0 of `y` at `dispatch`'s return from `σ`, `t` with its `IN_TASK` byte clear. `MTPost` gives it
(`MTPost.ret0`); `InR` excludes it when the return address is not the pool's code (`InR.not_ret0`).
-/

namespace X86.Pilot.PoolEnd

open Std X86 X86.Conc X86.Conc.Rel X86.End X86.EndMT X86.Pilot.DispatchKit

@[expose] public section

section
variable [Host]

/-- **Thread 0 at `dispatch`'s return** from `σ`, `t`, its `IN_TASK` byte clear. -/
def Ret0 (e : Env) (σ : CState) (t : Thread) (y : CState) : Prop :=
  ∃ tr, y.threads e.i0 = some tr ∧ tr.pc = retOf (dstate σ t) ∧ rspOf tr.cpu = rspOf t.cpu + 8#64 ∧
    y.mem.get? (inTaskOf tr.fs) = some 0

/-- **Inside `dispatch` is not at its return**, the return address not the pool's code. -/
theorem InR.not_ret0 {e : Env} {σ : CState} {t : Thread} {y : CState} (h : InR e (dstate σ t) y)
    (hret : ¬ poolPc e (retOf (dstate σ t))) : ¬ Ret0 e σ t y := by
  rintro ⟨tr, ht, hpc, hrsp, hit⟩
  obtain ⟨tr', ht', hc⟩ := h
  obtain rfl := Option.some.inj (ht.symm.trans ht')
  rcases hc with ⟨hm, hfs⟩ | hp | hr
  · rw [hfs, hm] at hit
    cases hit
  · exact hret (hpc ▸ hp)
  · exact hr hrsp

/-- **`MTPost` is at the return.** -/
theorem MTPost.ret0 {e : Env} {D : Nat} {F : Family} {σ : CState} {t : Thread} {fs : BitVec 64} {y : CState}
    (h : MTPost e D F σ t fs y) : Ret0 e σ t y := by
  obtain ⟨t', ht', -, hpc, hrsp, -, -, hI, -⟩ := h
  obtain ⟨ws, wk, pub, qw, hP⟩ := hI.1
  obtain ⟨u, hu, -, hit, -⟩ := hP.main
  obtain rfl := Option.some.inj (hu.symm.trans ht')
  exact ⟨u, hu, hpc, hrsp, hit⟩

end

section
variable [XHostV]

/-- **`dispatch`'s contract on the multithreaded machine, in Until form**: `DispatchSpecMT`, every step from a state
with thread 0 inside `dispatch`, the registry kept. -/
def DispatchSpecMTU (O : Oracle) (e : Env) (D : Nat) : Prop :=
  ∀ (F : Family) (σ : CState) (t : Thread) (fs : BitVec 64) (g : Ghost), σ.threads e.i0 = some t →
    t.status = .run → t.pc = Labels.label dispatchLabel → Pre D F (dstate σ t) → MTEntry e D F σ t →
    MTInv e fs σ → IdleOwn e σ g →
    EventuallyU (dstep3 O) (fun y ↦ InR e (dstate σ t) y.1)
      (fun y ↦ (MTPost e D F σ t fs y.1 ∧ IdleOwn e y.1 y.2 ∧ y.1.live = σ.live) ∨ Aborted y.1) (σ, g)

/-- **The Until form gives `DispatchSpecMT`.** -/
theorem DispatchSpecMTU.mt {O : Oracle} {e : Env} {D : Nat} (h : DispatchSpecMTU O e D) : DispatchSpecMT O e D :=
  fun F σ t fs g ht hrun hpc hP hE hI hG ↦ eventually_weaken _ _ _ _
    (fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1⟩) (h F σ t fs g ht hrun hpc hP hE hI hG).toEventually

variable [AllocModel]

theorem poolCode2R_endU (h : Host.prog = X86.Code.prog) (hst : X86.Code.statics.AtBinary) (hA : AssumptionsMT)
    {stk : Nat} {img : List UInt8} {errno : BitVec 64 → BitVec 64 → Prop} (hce : ConcEnv stk img errno)
    {D : Nat} {F : Family} {m : MachineData} (hP : Pre D F m) (hD : AllocModel.stack + 152 ≤ D)
    (hS : F.S + 88 ≤ poolStackBytes) (hn : nOf m + 4096 * 2 ^ 32 < 2 ^ 64) (hfn : TaskEntry (callOf m))
    (hmap : ∀ p, F.ro m p ∨ F.out m 0 (nOf m) p → (m.dmem.get? p).isSome)
    (hro0 : nOf m = 0 → ∀ p, F.out m 0 0 p → ¬ F.ro m p) {σ0 : CState} {t0 : Thread} (hm0 : dstate σ0 t0 = m)
    (hstat : StaticsCtx (endEnv stk img errno AllocModel.stack) (toConc F m) (D + F.S) σ0 t0)
    (hseg : ∀ c : Ctx, c.toEnv = endEnv stk img errno AllocModel.stack → CtxOk c → PoolSegs c)
    (A : BitVec 64 → Prop) (fs : BitVec 64) (U0 : BitVec 64 → Prop) (R0 : MachineData → BitVec 64 → Option Nat) :
    PoolCode2RU (poolMA (endEnv stk img errno AllocModel.stack) A fs U0) (endOracle stk img errno AllocModel.stack)
      errno (D + F.S) (toConc F m) (entryGX (endEnv stk img errno AllocModel.stack) (toConc F m) R0)
      (IdleOwn (endEnv stk img errno AllocModel.stack))
      (fun σ t x ↦ DIn (endEnv stk img errno AllocModel.stack) (toConc F m) (dstate σ t) x) := by
  have hal : allocStackBytes + 88 ≤ poolStackBytes := by decide
  have hstk := hce.stk
  have hast := hA.allocStack
  have hf : FamCtx (endEnv stk img errno AllocModel.stack) (toConc F m) (D + F.S) :=
    { fn := taskEntry_pool h hfn stk img errno AllocModel.stack
      extFn := taskEntry_ext h hfn
      nT := hn
      dStk := by show 152 + F.S ≤ D + F.S; omega
      stk := by show 88 + F.S ≤ stk; omega
      ostkW := by show AllocModel.stack + 88 ≤ stk; omega
      ostkD := by show AllocModel.stack + 152 ≤ D + F.S; omega
      fam := PoolFamOk.famOk_toConc F m
      tiles := tileDisjoint_of_pre hP }
  exact poolCode2R_ofAU (O2 := allocO errno AllocModel.stack) A fs U0 (envOk_end h hst hce _) (extTraps_end h _ _ _ _)
    (progStoresOk_bin h) (wDepthFun_bin h rfl rfl) hf
    (fun σ t hpre ↦
      have hd : dstate σ t = m := hpre.dpre
      ⟨by rw [hd]; exact PoolEntryCtx.entryCtx_of_pre hP hmap hro0, hstat.congr (hd.trans hm0.symm)⟩) hseg


/-- **The binary meets `DispatchSpecMTU` at `endOracle`** (as `dispatchSpecMT_end`). -/
theorem dispatchSpecMTU_end (h : Host.prog = X86.Code.prog) (hst : X86.Code.statics.AtBinary)
    (hlow : ∀ (l : Label) (k : Nat), Host.prog[k]? = some (.label l) → (Labels.label l).toBitVec.toNat < 2 ^ 32)
    (hA : AssumptionsMT) {stk : Nat} {img : List UInt8} {errno : BitVec 64 → BitVec 64 → Prop}
    (hce : ConcEnv stk img errno) {D : Nat} (hD : AllocModel.stack + 152 ≤ D) :
    DispatchSpecMTU (endOracle stk img errno AllocModel.stack) (endEnv stk img errno AllocModel.stack) D := by
  intro F σ t fs g ht hrun hpc hP hE hI hG
  have hpre := dispatchPre_mt ht hrun hpc hP hE hI
  have hX := extTraps_endOracle h stk img errno AllocModel.stack
  have hAI : AllocInA (endOracle stk img errno AllocModel.stack) AllocModel.stack (fun _ ↦ none) errno :=
    fun _ h ↦ absurd h Bool.false_ne_true
  have hC := poolCode2R_endU h hst hA hce hP hD hE.S hE.n hE.fn hE.mapped hE.ro0 rfl
    (hI.staticsCtx ht fun p hp ↦ ⟨hE.numWin p hp, hE.numOut p hp⟩) (poolSegs_end h hst hce hlow _) (mappedAt σ) fs
    (usesFn (endEnv stk img errno AllocModel.stack) σ) (fun _ ↦ σ.live)
  have hnA : ¬ HasAlloc (fun _ : Int64 ↦ (none : Option AllocFn)) := fun ⟨_, h⟩ ↦ absurd h Bool.false_ne_true
  exact (dispatchLiftRU (progStoresOk_bin h) hX (keepsRunning_endOracle stk img errno AllocModel.stack)
    (invNorm_poolMA _ _ _ _) hAI ((MTLiftS.taskSpecsS_of_tasksWS hE.tasks).toSR hX hAI) (tileDisjoint_of_pre hP)
    (entryRX_entryGX _ _ _) (qNorm_idleOwn _) hC hpre (entryGX_of hG)
    (Ir := fun y ↦ InR (endEnv stk img errno AllocModel.stack) (dstate σ t) y.1)
    fun _ _ _ _ _ hx hrel ↦ inR_of hrel hx).weaken (fun _ h ↦ h)
    fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1, h.2.2.2 hnA⟩

end

end

end X86.Pilot.PoolEnd
