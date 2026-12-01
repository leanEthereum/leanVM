module

public import X86.Cfg.PoolRunMain

/-!
# The dispatcher has not returned at a step of the pool's run

`DIn e F m0 x`: thread `e.i0` of the two-phase state `x` is inside the dispatch entered at `m0`: busy in a task with
its `IN_TASK` byte set and its own, outside the task's private bytes and the threads' `errno`; or not busy, at the
pool's code or with RSP other than the return's. `disp_in`: it holds at every state `pool_runsU` steps from, the goal
holding at the dispatcher's return (`hdone`) and at Abort.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool

@[expose] public section

variable [Host]

/-- **The dispatcher inside `dispatch`** on the two-phase machine. -/
def DIn (e : Env) (F : TaskFamily) (m0 : MachineData) (x : DState) : Prop :=
  ∃ u, x.1.1.threads e.i0 = some u ∧
    ((x.2 e.i0 = true ∧ x.1.1.mem.get? (inTaskOf m0.regs.fsBase.toBitVec) = some 1 ∧
      x.1.2.own (inTaskOf m0.regs.fsBase.toBitVec) = .thread e.i0 ∧ u.cpu.regs.fsBase = m0.regs.fsBase ∧
      (∀ s e', s < e' → e' ≤ F.n → ¬ F.out s e' m0 (inTaskOf m0.regs.fsBase.toBitVec)) ∧
      ¬ InRange (stackWin F.stack u.cpu) (F.stack + 8) (inTaskOf m0.regs.fsBase.toBitVec) ∧
      ∀ p, e.errno m0.regs.fsBase.toBitVec p → p ≠ inTaskOf m0.regs.fsBase.toBitVec) ∨
    (x.2 e.i0 = false ∧ (poolPc e u.pc ∨ rspOf u.cpu ≠ rspOf m0 + 8#64)))

/-- Every site but the return keeps the dispatcher's frame. -/
theorem dGoal_base {c : Ctx} {d : DPh} {q : Nat} {s : MachineState} (hd : d ≠ .done) (h : dGoal c d q s) :
    ∃ o v, (o = 0 ∨ o = 8) ∧ DBase c o v s := by
  cases d with
  | entry => exact ⟨0, 1, .inl rfl, h.2.1⟩
  | inlineTask => exact ⟨_, 1, by split <;> simp, h.1⟩
  | lockAcq => exact ⟨0, 1, .inl rfl, h.2.1⟩
  | spawn k =>
    rcases h with h | h | h | h | h | h
    · exact ⟨0, 1, .inl rfl, h.2.2.2.1⟩
    · exact ⟨8, 1, .inr rfl, h.2.2.1⟩
    · exact ⟨0, 1, .inl rfl, h.2.2.2.1⟩
    · exact ⟨8, 1, .inr rfl, h.2.2.2.1⟩
    · exact ⟨8, 1, .inr rfl, h.2.2.2.1⟩
    · exact ⟨8, 1, .inr rfl, h.2.2.2.1⟩
  | setStarted => exact ⟨0, 1, .inl rfl, h.2.1⟩
  | publish => exact ⟨0, 1, .inl rfl, h.1⟩
  | wakeCheck => exact ⟨0, 1, .inl rfl, h.2.1⟩
  | wakeP => exact ⟨8, 1, .inr rfl, h.2.1⟩
  | observe => exact ⟨0, 1, .inl rfl, h.1⟩
  | claim b => exact ⟨0, 1, .inl rfl, h.2.1⟩
  | task a e => exact ⟨8, 1, .inr rfl, h.2.2.1⟩
  | spinR b => exact ⟨0, 1, .inl rfl, h.2.1⟩
  | checkR => exact ⟨0, 1, .inl rfl, h.2⟩
  | waitR r => exact ⟨8, 1, .inr rfl, h.2.1⟩
  | blockedR => exact ⟨0, 1, .inl rfl, h.2⟩
  | release => exact ⟨0, 1, .inl rfl, h.1⟩
  | done => exact absurd rfl hd

omit [Host] in
theorem frame_ne {r : BitVec 64} {o : Nat} (ho : o = 0 ∨ o = 8) :
    r - 136#64 - BitVec.ofNat 64 o ≠ r + 8#64 := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at this
  have := r.isLt
  rcases ho with rfl | rfl <;> omega

omit [Host] in
theorem restrict_some {m : DataMem} {A : BitVec 64 → Prop} {p : BitVec 64} {v : UInt8}
    (h : (restrictTo m A).get? p = some v) : A p ∧ m.get? p = some v := by
  by_cases hA : A p
  · exact ⟨hA, by rw [← rget_of hA]; exact h⟩
  · rw [rget_not hA] at h; cases h

/-- **The dispatcher is inside `dispatch` at every step of the pool's run.** -/
theorem disp_in {O2 : Oracle} {c : Ctx}
    (he : EnvOk c.toEnv ((poolOracleR c.stk c.img c.errno c.ostack binPoolExt).join O2)) (hc : CtxOk c)
    {Q : DState → Prop} (hQa : ∀ x, Aborted x.1.1 → Q x)
    (hdone : ∀ x ps a f r, Inv c.F.n c.T ps → RelP c x ps a f → ps.d = .done → f c.i0 = some r → r.at → Q x)
    {x : DState} (hx : (∃ m f, IA c x m f) ∧ ¬ Q x) : DIn c.toEnv c.F c.m0 x := by
  obtain ⟨⟨m, f, hI⟩, hnQ⟩ := hx
  obtain ⟨ps, a, hinv, h, -⟩ : I c x m f := hI.resolve_right fun ⟨hab, _⟩ ↦ hnQ (hQa x hab)
  obtain ⟨u, hu, -, hr1, hr2⟩ := h.disp
  refine ⟨u, hu, ?_⟩
  cases hb : x.2 c.i0
  · refine .inr ⟨rfl, ?_⟩
    obtain ⟨r, hr, hs, hg, -, -, -, hev⟩ := hr1 hb
    by_cases hat : r.at
    · have hgo : dGoal c ps.d a.qd (locOf x.1.1 x.1.2 c.i0 u) := by
        unfold Run.at at hat; rw [← hs, ← hg]; exact hat
      by_cases hdn : ps.d = .done
      · exact absurd (hdone x ps a f r hinv h hdn hr hat) hnQ
      obtain ⟨o, v, ho, hB⟩ := dGoal_base hdn hgo
      refine .inr fun he' ↦ frame_ne (r := rspOf c.m0) ho ?_
      have := hB.rsp
      exact this.symm.trans he'
    · cases hev with
      | done _ h' => exact absurd h' hat
      | step _ mid hs' _ =>
        have := hs'.1
        rw [hs] at this
        exact .inl this
  · obtain ⟨-, hgo⟩ := hr2 hb
    have hB : DBase c 8 1 (locOf x.1.1 x.1.2 c.i0 u) := by
      rcases h.busyD hb with ⟨s, e, hd⟩ | ⟨hd, hn⟩
      · rw [hd] at hgo; exact hgo.2.2.1
      · rw [hd] at hgo
        have := hgo.1
        rwa [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega))] at this
    have hfs : u.cpu.regs.fsBase = c.m0.regs.fsBase := hB.fs
    have hit := hB.inTask
    unfold inTaskIs at hit
    change (restrictTo x.1.1.mem (ownOf x.1.2 c.i0)).get? (inTaskOf u.cpu.regs.fsBase.toBitVec) = some 1 at hit
    rw [hfs] at hit
    obtain ⟨hown, hmem⟩ := restrict_some hit
    have hIT : dW c (inTaskOf c.m0.regs.fsBase.toBitVec) := .inr (.inl rfl)
    obtain ⟨hD0, -, -⟩ := hc.dstk
    have hrsp : rspOf u.cpu = rspOf c.m0 - 136#64 - BitVec.ofNat 64 8 := hB.rsp
    refine .inl ⟨rfl, hmem, hown, hfs, fun s e hs he' ho ↦ (h.wOut _ (.inl hIT)).2 (hc.sub _ _ _ hs he' ho),
      fun hw ↦ hc.winIT ?_, he.errIT _⟩
    have hD := hc.D
    exact (dwin_in (S := c.F.stack) (by omega) hD0 (by unfold stackWin at hw; rw [← hrsp]; exact hw)).mono
      (Nat.le_add_right _ _)

end

end X86.Conc.Rel
