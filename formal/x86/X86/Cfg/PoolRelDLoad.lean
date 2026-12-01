module

public import X86.Cfg.PoolRelDKit
public import X86.Cfg.PoolSitesD

/-!
# The dispatcher's loads of pool words

`dsite_load`: the dispatcher's load of a pool word at directive `q` (clean, outside `publish`) as a step of the
two-phase machine, given the relation after it. Sites: `wakeCheck` (98, `sleeping`), `spinR` (162, `running`),
`checkR` (178, `running`), each with its next segment's run a hypothesis (`hseg`).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW X86.Conc.SitesD X86.Code.F.Stable_parallel_dispatch_b14088d6
open X86.Sym (get64_set64_ne get64_set64_self)

@[expose] public section

theorem dcode98 : code.drop 98 =
    .instr (.regular .W64 .W32 (.mov (.reg (.low .rax .W32)) (.regOrMem (.mem (ripAdd poolL 56))))) ::
      code.drop 99 := by rfl

theorem dcode162 : code.drop 162 =
    .instr (.regular .W64 .W32 (.mov (.reg (.low .rcx .W32)) (.regOrMem (.mem (ripAdd poolL 60))))) ::
      code.drop 163 := by rfl

theorem dcode178 : code.drop 178 =
    .instr (.regular .W64 .W32 (.mov (.reg (.low .rcx .W32)) (.regOrMem (.mem (ripAdd poolL 60))))) ::
      code.drop 179 := by rfl

variable [Host]

/-- **The dispatcher's load of a pool word** at directive `q`. -/
theorem dsite_load {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f)
    {t : Thread} (ht : x.1.1.threads c.i0 = some t) (hbj : x.2 c.i0 = false) {q : Nat} (hq : q < 211)
    (hpc : t.pc = Host.addrOf (c.kd + q)) (hnp : ps.d ≠ .publish) {w : Width} {r : _root_.Reg w} {off : Int64}
    (hcode : code.drop q = .instr (.regular .W64 w (.mov (.reg r) (.regOrMem (.mem (ripAdd poolL off))))) ::
      code.drop (q + 1)) (hoff : off.toBitVec.toNat + w.bytes ≤ 65) {v : Nat}
    (hv : wordIs x.1.1.mem off w.bytes v) {Q : DState → Prop}
    (hQ : Q ((x.1.1.after c.i0 t ⟨({ t.cpu with dmem := x.1.1.mem } : MachineData).setReg r (BitVec.ofInt _ (v : Int)),
      Host.addrOf (c.kd + q + 1)⟩, x.1.2), x.2)) :
    athreadStepR O c.errno c.F c.m0 U x c.i0 Q := by
  have hpool : poolPc c.toEnv (Host.addrOf (c.kd + q)) := .inl ⟨q, hq, rfl⟩
  refine athread_site fun t1 ht1 _ ↦ ?_
  rw [ht] at ht1
  cases ht1
  refine ⟨hbj, hpc ▸ hc.fn _ hpool, hpc ▸ he.noExt _ hpool, ?_⟩
  have hdirty : x.1.2.dirty c.i0 = false := by
    cases hdt : x.1.2.dirty c.i0
    · rfl
    · exact absurd (h.ghost.dirty _ hdt).2.1 hnp
  exact d_load he.pd hcode (he.noExt _ hpool) ht hpc hdirty
    (fun q hq ↦ h.ghost.pool q (poolB_of hq hoff)) hv ⟨poolStepA_quiet rfl rfl (h.roB hinv h.ghost id) h.ghost.free, hQ⟩

theorem dStatus_run {d : DPh} (h : d ≠ .blockedR) : dStatus d = .run := by
  unfold dStatus
  simp [h]

/-- **`wakeCheck`** (directive 98, `movl sleeping, %eax`): to `observe` (108) when no worker sleeps, else to the
wake (`wakeP`, the futex call at 106). -/
theorem site_dWakeCheck {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f)
    (hph : ps.d = .wakeCheck) {r : Run} (hr : f c.i0 = some r) (hat : r.at)
    (hseg : ∀ s, dMap c s → s.pc = dA c.toEnv 99 → DBase c 0 1 s → dJob c false s →
      rq s .rax = BitVec.ofNat 64 ps.sleeping →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c (if ps.sleeping = 0 then .observe else .wakeP)
        (if ps.sleeping = 0 then 108 else 106), dW c, fun _ ↦ True⟩) {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x c.i0 fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨t, ht, hst, hbj, hg⟩ := h.dSite hr hat
  rw [hph] at hg hst
  obtain ⟨hpc, hB, hJ⟩ := hg
  have hsl : ps.sleeping < 2 ^ 32 := by
    have := List.countP_le_length (p := fun w : Wk ↦ w.ph.sleep) (l := ps.ws)
    have h1 := hinv.started (hinv.stPost (.inr (by rw [hph]; rfl)))
    have := hc.T32
    unfold PS.sleeping
    omega
  refine dsite_load he hc hinv h ht hbj (q := 98) (by decide) hpc (by rw [hph]; decide) dcode98 (by decide)
    h.words.sleeping ?_
  refine I_act hinv (i := .disp) (ps' := { ps with d := if ps.sleeping = 0 then .observe else .wakeP })
    (by show dNext _ _ _ _; unfold dNext; rw [hph])
    (h.dquiet hc hinv ht hbj (q' := if ps.sleeping = 0 then 108 else 106) ?_ (by rw [hph]; split <;> rfl)
      (by rw [hph]; decide)
      (by split <;> decide) (by rw [hph]; rfl) (by split <;> rfl) (fun b hb ↦ by split at hb <;> cases hb) ?_
      (by rw [hst, dStatus_run (by decide), dStatus_run (by split <;> decide)]) rfl ?_)
  · rw [hph]; split <;> rfl
  · intro _
    have := h.ctr (by rw [hph]; rfl)
    have hcl : claimers { ps with d := if ps.sleeping = 0 then .observe else .wakeP } = claimers ps := by
      unfold claimers
      rw [hph]
      split <;> rfl
    rw [hcl]
    exact this
  · refine hseg _ (h.dMapE hc rfl _) rfl
      ⟨(get64_set64_ne _ _ (by decide)).trans hB.rsp, hB.saved, hB.ret, hB.fs, hB.df, hB.inTask⟩
      ⟨(get64_set64_ne _ _ (by decide)).trans hJ.1, (get64_set64_ne _ _ (by decide)).trans hJ.2.1,
        (get64_set64_ne _ _ (by decide)).trans hJ.2.2.1, (get64_set64_ne _ _ (by decide)).trans hJ.2.2.2⟩ ?_
    exact (get64_set64_self _ .rax _).trans (zext_ofInt hsl)

end

end X86.Conc.Rel
