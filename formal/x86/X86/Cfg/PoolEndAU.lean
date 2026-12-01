module

public import X86.Cfg.PoolEndA
public import X86.Cfg.PoolRunInside
public import X86.Cfg.ConcLiftRMainU

/-!
# The pool's obligation keeping data memory, in Until form

`poolCode2R_AU` / `poolCode2R_ofAU`: `poolCode2R_A` / `poolCode2R_ofA` with every step of the pool's run from a state
where the dispatcher is inside `dispatch` (`DIn`, from `pool_runsU` and `disp_in`). `InR e m0 σ`: thread `e.i0` of
the real machine has its `IN_TASK` byte set with the entry's `%fs` base, or is at the pool's code, or has RSP other
than the return's; `inR_of`: it holds of a real state related to a two-phase state with `DIn`.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool

@[expose] public section

variable [Host]

/-- **`poolCode2R_A` in Until form**: every step of the pool's run with the dispatcher inside `dispatch` (`DIn`). -/
theorem poolCode2R_AU {e : Env} {O2 : Oracle} {F : TaskFamily} {D : Nat} {R0 : MachineData → BitVec 64 → Option Nat}
    (A : BitVec 64 → Prop) (fs : BitVec 64) (U0 : BitVec 64 → Prop) (he : EnvOk e (poolO e O2))
    (hX : ExtTraps (poolO e O2)) (hok : ProgStoresOk) (hfun : WDepthFun e)
    (hctx : ∀ σ t ws wk pub qw (T : Nat), DispatchPre (poolM e) F D σ e.i0 t → IdleP e σ ws wk pub qw →
      Mem.loadInt σ.mem numThreadsAddr 8 = some (T : Int) → T ≤ 2 ^ 32 →
      CtxOk (ctxOf e F D σ t ws T) ∧ PoolSegs (ctxOf e F D σ t ws T)) :
    PoolCode2RU (poolMA e A fs U0) (poolO e O2) e.errno D F (entryGX e F R0) (IdleOwn e)
      (fun σ t x ↦ DIn e F (dstate σ t) x) := by
  intro σ i t g hpreA hG
  have hpre := dispatchPre_ofA hpreA
  obtain ⟨ws, wk, pub, qw, hI, hown, -⟩ := hG
  obtain rfl := dispatchPre_main he hpre
  obtain ⟨T, -, hT32, hTl, -⟩ := hI.num
  obtain ⟨hc, hs⟩ := hctx σ t ws wk pub qw T hpre hI hTl hT32
  let c := ctxOf e F D σ t ws T
  have hUp : ∀ p, (poolB p ∨ c.m0.dmem.get? p = Option.none) →
      poolU (poolMA e A fs U0) F D σ t p ∧ ¬ c.F.out 0 c.F.n c.m0 p := by
    rintro p (hb | hn)
    · exact ⟨⟨.inl (.inl hb), (hc.poolApart p hb).1 ∘ .inl⟩, (hc.poolApart p hb).1 ∘ .inr⟩
    · refine ⟨⟨.inr (.inr hn), fun hr ↦ ?_⟩, fun ho ↦ ?_⟩
      · have := hc.roMapped p hr
        rw [show c.m0.dmem.get? p = Option.none from hn] at this
        cases this
      · have := hc.outMapped p ho
        rw [show c.m0.dmem.get? p = Option.none from hn] at this
        cases this
  obtain ⟨m, f, hIA⟩ := entry_IA (c := c) he hc hs rfl rfl hpre hI hown
  have hdone : ∀ x ps a f r, Inv c.F.n c.T ps → RelP c x ps a f → ps.d = .done → f c.i0 = some r → r.at →
      (DispatchPostA (poolMA e A fs U0) F D σ e.i0 t x.1.1 ∧ IdleOwn e x.1.1 x.1.2 ∧ ∀ j, x.2 j = false) ∨
        Aborted x.1.1 := by
    intro x ps a f r hinv h hd hr hat
    obtain ⟨⟨⟨t', h1, h2, h3, h4, h5, h6, hInv, h7, h8, h9⟩, hIdle⟩, hidle⟩ :=
      done_post hc rfl rfl hpre hI hinv h hd hr hat (h.wOwn_done hinv hd)
    have hfsK : ∀ u, x.1.1.threads e.i0 = some u → u.fs = fs := fun u hu ↦ by
      obtain ⟨t'', ht'', -, hrun⟩ := h.disp
      obtain ⟨r', hr', hs', hg', -⟩ := hrun.1 (hidle c.i0)
      rw [hr] at hr'
      cases hr'
      have hgo : dGoal c .done a.qd (locOf x.1.1 x.1.2 c.i0 t'') := by rw [← hd, ← hg', ← hs']; exact hat
      obtain ⟨-, -, -, hfs, -⟩ := hgo
      obtain rfl : t'' = u := Option.some.inj (ht''.symm.trans hu)
      rw [← hpreA.inv.2.2.1 t hpreA.thread]
      unfold Thread.fs
      exact congrArg _ hfs
    have hU : ∀ p, usesFn e x.1.1 p → U0 p ∨ ¬ A p := fun p hp ↦ by
      rcases usesFn_done hfun hI hIdle h.newW (fun u hu ↦ ⟨t, hpreA.thread, by
          rw [hpreA.inv.2.2.1 t hpreA.thread, hfsK u hu]⟩) hp with h0 | hn
      · exact hpreA.inv.2.2.2 p h0
      · exact .inr fun hA ↦ by
          have := hpreA.inv.2.1 p hA
          rw [hn] at this
          cases this
    exact .inl ⟨⟨t', h1, h2, h3, h4, h5, h6, ⟨hInv, fun p hp ↦ h.mapped p (hpreA.inv.2.1 p hp), hfsK, hU⟩, h7, h8,
      h9⟩, ⟨_, _, _, _, hIdle, h.entryOwn_done hd⟩, hidle⟩
  exact (pool_runsU (c := c) hs he hc hX hok hUp (fun x ps a f h ↦ local_writes hc rfl hpre hI h)
    (fun x hab ↦ .inr hab) hdone _ m f hIA).weaken (fun x hx ↦ disp_in he hc (fun x hab ↦ .inr hab) hdone hx)
    fun _ h ↦ h

/-- **`poolCode2R_AU` from the context's sources** (as `poolCode2R_ofA`). -/
theorem poolCode2R_ofAU {e : Env} {O2 : Oracle} {F : TaskFamily} {D : Nat}
    {R0 : MachineData → BitVec 64 → Option Nat} (A : BitVec 64 → Prop) (fs : BitVec 64) (U0 : BitVec 64 → Prop)
    (he : EnvOk e (poolO e O2)) (hX : ExtTraps (poolO e O2)) (hok : ProgStoresOk) (hfun : WDepthFun e)
    (hf : FamCtx e F D)
    (hent : ∀ σ t, DispatchPre (poolM e) F D σ e.i0 t → EntryCtx F D (dstate σ t) ∧ StaticsCtx e F D σ t)
    (hseg : ∀ c : Ctx, c.toEnv = e → CtxOk c → PoolSegs c) :
    PoolCode2RU (poolMA e A fs U0) (poolO e O2) e.errno D F (entryGX e F R0) (IdleOwn e)
      (fun σ t x ↦ DIn e F (dstate σ t) x) :=
  poolCode2R_AU A fs U0 he hX hok hfun (fun σ t ws _ _ _ _ hpre _ hTl hT32 ↦
    have hc := ctxOk_of hf hpre (hent σ t hpre).1 (hent σ t hpre).2 ws hTl hT32
    ⟨hc, hseg _ rfl hc⟩)

/-- **Thread `e.i0` of the real machine inside the dispatch entered at `m0`.** -/
def InR (e : Env) (m0 : MachineData) (σ : CState) : Prop :=
  ∃ tr, σ.threads e.i0 = some tr ∧
    ((σ.mem.get? (inTaskOf m0.regs.fsBase.toBitVec) = some 1 ∧ tr.fs = m0.regs.fsBase.toBitVec) ∨
      poolPc e tr.pc ∨ rspOf tr.cpu ≠ rspOf m0 + 8#64)

/-- **Inside `dispatch` on the real machine**, from the two-phase machine: a busy dispatcher's task neither holds its
`IN_TASK` byte nor writes it as `errno`; an idle one is the two-phase thread. -/
theorem inR_of {e : Env} {stack : Nat} {ext : Int64 → Option AllocFn} {F : TaskFamily} {m0 : MachineData}
    {R0 : MachineData → Reg} {x : DState} {σr : CState} {gr : Ghost} {pf : Nat → Option PendRun} {N : Nat}
    (hrel : RelR stack ext e.errno F m0 R0 x σr gr pf N) (h : DIn e F m0 x) : InR e m0 σr := by
  obtain ⟨u, hu, hb⟩ := h
  rcases hb with ⟨hbusy, hm, ho, hfs, hout, hwin, herr⟩ | ⟨hb, hpc⟩
  · cases hq : pf e.i0 with
    | none =>
      have := hrel.busy e.i0
      rw [hbusy, hq] at this
      cases this
    | some q =>
    obtain ⟨ta, tr, hp⟩ := hrel.pend e.i0 q hq
    obtain rfl : ta = u := Option.some.inj (hp.hta.symm.trans hu)
    have hr : q.1.regs = ta.cpu.regs := (congrArg MachineData.regs hp.cpu).symm
    have hj : ∀ j, gr.own (inTaskOf m0.regs.fsBase.toBitVec) = .thread j → j = e.i0 := fun j hj ↦ by
      rcases hrel.own (inTaskOf m0.regs.fsBase.toBitVec) with h1 | ⟨hx, -⟩
      · rw [h1, ho] at hj; exact (Owner.thread.inj hj).symm
      · rw [hm] at hx; cases hx
    refine ⟨tr, hp.htr, .inl ⟨?_, ?_⟩⟩
    · rw [hrel.out _ (fun j q' hq' hh ↦ ?_) (fun j q' hq' hE ↦ ?_), hm]
      · obtain rfl := hj j (hrel.held_own hq' hh)
        rw [hq] at hq'
        cases hq'
        rcases hh with ⟨hpr, -⟩ | hfr
        · rcases hpr with hO | hW
          · exact hout _ _ hp.lt hp.le hO
          · refine hwin ?_
            unfold stackWin rspOf at hW ⊢
            rw [hr] at hW
            exact hW
        · have := (hp.fresh _ hfr).2.1
          rw [hm] at this
          cases this
      · obtain rfl := hj j (hrel.errB j q' hq' _ hE).1
        rw [hq] at hq'
        cases hq'
        refine herr _ ?_ rfl
        have hf : runFs q = m0.regs.fsBase.toBitVec := by
          unfold runFs; rw [hr, hfs]
        rw [hf] at hE
        exact hE
    · have h1 : tr.cpu.regs = q.2.1.data.regs := by have e := congrArg MachineData.regs hp.rcpu; exact e
      show tr.cpu.regs.fsBase.toBitVec = _
      rw [h1, hrel.vfs e.i0 q hq, hr, hfs]
  · have hpf : pf e.i0 = none := by
      have := hrel.busy e.i0
      rw [hb] at this
      cases h0 : pf e.i0 with
      | none => rfl
      | some _ => rw [h0] at this; cases this
    have hn := hrel.thr e.i0 hpf
    rw [hu] at hn
    obtain ⟨d, hd⟩ := normT_some hn
    exact ⟨_, hd, .inr hpc⟩

end

end X86.Conc.Rel
