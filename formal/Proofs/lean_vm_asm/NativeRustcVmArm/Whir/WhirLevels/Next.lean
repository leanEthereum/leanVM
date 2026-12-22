module

public import Bridge.NativeRustcVmArm.Code.Vm.NextLevel.Names
public import NativeRustcVmArm.Whir.WhirLevels.Calls

/-!
# `whir_levels`: `next_level`'s call

`next_call`: from `Mid k`, pass the current rate/query count, next fold/rate, fold start and
residual log-size as registers, with the work area on the stack. On success reach `Head (k + 1)`.
-/

namespace NativeRustcVmArm.Whir.WhirLevels

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Layout.Ladder

public section

section
variable [Kraken.Labels] {a : NativeRustcVm.Region} {s0 : TState} {levels : List Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {claim : EW} {m0 : MachineData} {rate : Nat}

/-- Level `k` in a state of the frame. -/
theorem Ctx.levelAt (c : Ctx a s0 levels ba b claim m0 rate) {st : MachineData} (hf : WFr m0 st)
    {k : Nat} (hk : k < levels.length) :
    LevelAt st.dmem (lvA m0 + BitVec.ofNat 64 (levelBytes * k)) (lvl (logN m0) rate k) := by
  have := c.levels_at hf k hk
  rwa [c.getElem hk] at this

theorem Ctx.alpha_add_mu (c : Ctx a s0 levels ba b claim m0 rate) {st : MachineData} {k : Nat}
    {s : TState} {w : WhirStateW} (hm : Mid a s0 levels b claim m0 rate k s w st) :
    w.alphas.size + (logN m0 - w.alphas.size) = logN m0 := by
  have h := c.consumed_le hm.lt
  rw [← hm.alphas] at h
  omega

end

section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {levels : List Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {claim : EW} {m0 : MachineData} {rate : Nat}

/-- The proof state after the next-level call, or rejection by its transcript checks. -/
@[expose] def NextResult (a : NativeRustcVm.Region) (s0 : TState) (levels : List Whir.Level)
    (b : BasisW) (claim : EW) (m0 : MachineData) (k : Nat) (m : MachineData) : Prop :=
  (m.regs.X0 = 0 ∧ runAll s0 levels b claim m0 = none) ∨
    (m.regs.X0 = 1 ∧ ∃ s' w', Head a s0 levels b claim m0 (k + 1) s' w' m)

/-- **`next_level`** at a non-final rung. -/
theorem next_call
    (hnl : ∀ a s level w, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.NextLevel.entryLabel)
      (NextLevelPre a s level w) (NextLevelPost a s level w))
    (c : Ctx a s0 levels ba b claim m0 rate) {k : Nat} {s : TState} {w : WhirStateW}
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    (hm : Mid a s0 levels b claim m0 rate k s w st.data) (hk1 : k + 1 < levels.length)
    (hpc : st.pc = Kraken.Labels.label! NativeRustcVmArm.Vm.NextLevel.entryLabel ∧ retOf st.data = next)
    (hx0 : st.data.regs.X0 = m0.regs.X0) (hx1 : st.data.regs.X1.toNat = k)
    (hx2 : st.data.regs.X2.toNat = rate + 3 * k)
    (hx3 : st.data.regs.X3.toNat = qAt (logN m0) rate k)
    (hx4 : st.data.regs.X4.toNat = foldAt (k + 1))
    (hx5 : st.data.regs.X5.toNat = rate + 3 * (k + 1))
    (hx6 : st.data.regs.X6.toNat = alphasAt k)
    (hx7 : st.data.regs.X7.toNat = logN m0 - w.alphas.size)
    (hp : (whirStackArg st.data 0).toBitVec = pA m0)
    (cont : ∀ m2, WFr m0 m2 → (m2.regs.getXReg .X27).toNat = levels.length →
      NextResult a s0 levels b claim m0 k m2 → Eventually (step1 Host.exe) R ⟨m2, next⟩) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hv, -, hv2, -⟩ := stack_val
  have hle : 112 + nextLevelStack ≤ whirLevelsStack := by omega
  have hn := c.len_le.2
  have hf := hm.fr
  have hlog := c.logN_le.2
  have ht : st.data.regs.X0.toBitVec = tA m0 := by rw [hx0]
  obtain ⟨hread, hap⟩ := c.stackArg_ok hf
  have hstart : alphasAt k ≤ w.alphas.size := by
    rw [hm.alphas, ← alphasAt_succ]
    omega
  have hpre : NextLevelPre a s (lvl (logN m0) rate k) w st.data := by
    refine ⟨?_, ?_, by have := hm.roots; omega, hm.openOk, ?_, hx2.symm, hx3.symm,
      c.rate_lt hm.lt, qAt_le_cap _ _ _, ?_, ?_, hx6 ▸ hstart, ?_, ?_, hread, ?_, ?_⟩
    · rw [ht]; exact c.whirT hf (by omega) rfl hle
    · rw [ht]; exact hm.ts
    · rw [hp]; exact hm.wa
    · rw [hx4]; exact foldAt_succ_narrow k
    · rw [hx5]; exact c.rate_lt hk1
    · rw [hx7]; unfold stackCap; omega
    · rw [hm.glued]; unfold gluedCap; omega
    · rw [ht]; exact hap
    · rw [ht, hp]; exact c.whirOut hf (by omega) rfl hle c.pout
  have hcount : (st.data.regs.getXReg .X27).toNat = levels.length := by
    have h := hm.x27
    unfold X27Ok at h
    simpa only [show k < 5 by omega, ↓reduceIte] using h
  refine Fr.leafAt hf c.hN hle keep_saved slots_le (fun q hq ↦ c.outs_not_frame (by omega) hq)
    (hnl a s _ w) hpc hpre (fun m' hq ↦
      ⟨changesFor ht hp le_rfl c.pout.1.2.1 hq.2.2.2.1, hq.2.2.2.2⟩)
    fun m2 hf2 hq hcs ↦ cont m2 hf2 (by rw [hcs .X27 rfl]; exact hcount) ?_
  obtain ⟨h0, hnext, hwa, -, -⟩ := hq
  rw [hx1, hx4, hx5, hx6, hx7] at h0 hnext hwa
  rw [ht] at hnext
  rw [hp] at hwa
  have hrun := hm.nxt hk1
  have e := nextLevelM_next k (lvl (logN m0) rate k) (lvl (logN m0) rate (k + 1))
    (logN m0 - w.alphas.size) w (w.alphas.extract (alphasAt k) w.alphas.size)
  rw [e] at h0 hnext hwa
  rcases hres : (nextLevelM k (lvl (logN m0) rate k) (lvl (logN m0) rate (k + 1))
      (logN m0 - w.alphas.size) w (w.alphas.extract (alphasAt k) w.alphas.size)).run s with
    _ | ⟨w', s'⟩
  · rw [hres] at h0 hrun
    exact .inl ⟨h0, hrun⟩
  · rw [hres] at h0 hrun
    obtain ⟨ha', hg', hr', hs'⟩ := nextLevelM_facts hres
    refine .inr ⟨h0, s', w', hf2, hm.regs.saved hcs, hnext w' s' hres, hwa w' s' hres,
      hk1, ?_, ?_, hs' hm.starts, ?_, ?_, hrun⟩
    · rw [ha', hm.alphas]
    · rw [hg', hm.glued]
    · have := hm.roots; omega
    · exact ⟨(nextLevelM_narrow _ _ _ _ _ _ (foldAt_succ_narrow k)).narrow s _ s' hres
        hm.openOk.1, hm.openOk.2⟩

end

end

end NativeRustcVmArm.Whir.WhirLevels
