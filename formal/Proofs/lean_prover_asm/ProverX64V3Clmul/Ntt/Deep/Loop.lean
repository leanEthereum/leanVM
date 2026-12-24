module

public import ProverX64V3Clmul.Ntt.Deep.SinkCall
public meta import ProverX64V3Clmul.Ntt.Deep.Walks

/-!
# `DeepPass::in_place`'s closure: the task loop

- `c25_next`: the loop's step (`c25`): the next task's head (`c29`), or after the claim's last task the closure's
  return (`Done`), its return address untouched.
- `task_nd`: a non-deferred task (`defer = false`), from its head to the loop's step or a stop.
- `loop`: by the tasks left, from the head of task `t` to the return or a stop, given each task's run (`TaskRun`).
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.DeepDeepPassClosure0
open ProverX64V3Clmul.Ntt.HandOver (ofNat_toNat' some_none)

set_option Elab.async false

@[expose] public section

namespace DCtx

variable (x : DCtx)

/-- **The closure's return** after the claim's last task: to the caller, RSP `8` above the entry's, the
callee-saved registers kept, the return address's bytes the entry's, the claim after all its tasks. -/
def Done [Host] (st : MachineState) : Prop :=
  st.pc = retOf x.m0 ∧ rspOf st.data = rspOf x.m0 + 8#64 ∧ Saved x.m0 st.data ∧
    (∀ i < 8, st.data.dmem.get? (rspOf x.m0 + BitVec.ofNat 64 i) =
      x.m0.dmem.get? (rspOf x.m0 + BitVec.ofNat 64 i)) ∧ x.Run x.c.stop st.data

/-- **Each task runs**: from the loop's head at task `t` to the loop's step or a stop. -/
def TaskRun [Host] (k : Nat) : Prop :=
  ∀ t g st, At2 k x.m0 208 x.Out NoH c29 (x.PH t) g st →
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', At2 k x.m0 208 x.Out NoH c25 (x.P25 t) g' st') ∨ AtStop st') st

end DCtx

end

public section

namespace DCtx

variable {x : DCtx} [Host] {k : Nat}

/-- **The return address is no dirty byte** of a cut from the head on: the frame's dirty bytes stop below it,
and the cell is apart from the stack. -/
theorem Ok.ret_not_dirty (hx : x.Ok) {c : Cut2} (hc : c.rs.take 17 = rsH) (hd : c.dirty = [(0, 0, 208), (7, 0, 40)])
    {g : Nat → BitVec 64} (h : x.Gh g) {d : MachineData} {i : Nat} (hi : i < 8) :
    ¬ InLim (c.envAt k g d) c.dirty (rspOf x.m0 + BitVec.ofNat 64 i) := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  have hfb := hx.fb_toNat; have hrl := hx.rsp_lt; have hS := hx.S_le; have hss := hx.ss; have hsr := hx.sr
  have hp : (rspOf x.m0 + BitVec.ofNat 64 i).toNat = (rspOf x.m0).toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hs : scratchRet x.m0 x.S (rspOf x.m0 + BitVec.ofNat 64 i) := by rw [hx.scratchRet_iff]; omega
  rw [hd] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [regions_rsH hc h (by decide)] at hb'
    simp only [rsJ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, -⟩ := hb'
    simp only at h2
    omega
  · rw [regions_rsH hc h (by decide)] at hb'
    simp only [rsJ, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, -⟩ := hb'
    have hcell : InRange x.cell0 scratchCellBytes (rspOf x.m0 + BitVec.ofNat 64 i) := by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by show x.cell0.toNat + 40 ≤ _; exact hx.cell_nw)]
      exact ⟨h1, h2⟩
    exact (hx.offRt _ (.inr hs)).2.2 0 hx.T_pos (.inl hcell)

/-- **The loop's step** (`c25`): the next task's head, or after the claim's last task the closure's return. -/
theorem c25_next (hp : Placed code k) (hx : x.Ok) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 208 x.Out NoH c25 (x.P25 t) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', At2 k x.m0 208 x.Out NoH c29 (x.PH (t + 1)) g' st') ∨ x.Done st') st := by
  obtain ⟨hgh, g35, hlo, hhi, G, σ, l, hrun⟩ := hA.p
  let env := c25.envAt k g st.data
  have h3 : g 3 = BitVec.ofNat 64 x.c.stop := by
    rw [show g 3 = reg x.m0 .rdx from hA.fixed.regs .rdx, ← hx.pre.1.2.2.1, ofNat_toNat']
  have hst : x.c.stop < 2 ^ 64 := by rw [← hx.pre.1.2.2.1]; exact BitVec.isLt _
  -- the loop's test: `t + 1` against `stop` (ghost `3`, RDX at the entry)
  have htest : SBool.eval env (.cmp .eq .W64 (.var 3) (.bin .add .W64 (.var 35) (.lit 1))) =
      decide (x.c.stop = t + 1) := by
    show CmpOp.apply .eq .W64 (g 3) (BinOp.apply .add .W64 (g 35) (BitVec.ofNat 64 1)) = _
    rw [h3, g35, ProverAsm.Commit.X64.RunLayers.add64, BitVec.ofNat_add_ofNat, ProverAsm.Commit.X64.Absorb.eq_apply,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hst, Nat.mod_eq_of_lt (by omega)]
  refine At2.walk hp hA w25 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the claim's last task: the return
    have hc1 : SBool.eval env (.cmp .eq .W64 (.var 3) (.bin .add .W64 (.var 35) (.lit 1))) = true := hc.1
    obtain ⟨e1, e2, e3, hso⟩ := hA.exit hm hpc w25_0
    have hw : writesWithin w25.S0 [] = true := by
      have := w25_0
      simp only [exitOk, Bool.and_eq_true] at this
      exact this.2
    have hk := hm.kept_ro hA.wf
    have hrun' := hx.run_stack hrun (fun a h ↦ by obtain ⟨q, hq, -⟩ := h; cases hq)
      (hm.sameOutside_within hA.wf hw) hk (hm.df.trans hrun.df)
    have hts : t + 1 = x.c.stop := (of_decide_eq_true (htest ▸ hc1)).symm
    refine .done _ (.inr ⟨e1, e2, e3, fun i hi ↦ hso _ fun hq ↦ ?_, _, _, _, by rw [← hts]; exact hrun'⟩)
    have hs : scratchRet x.m0 x.S (rspOf x.m0 + BitVec.ofNat 64 i) := by
      have hrl := hx.rsp_lt; have hS := hx.S_le
      rw [hx.scratchRet_iff, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hfr : InRange x.fb 216 (rspOf x.m0 + BitVec.ofNat 64 i) := by
      have hrl := hx.rsp_lt; have hfb := hx.fb_toNat; have hS := hx.S_le; have hss := hx.ss
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega
    rcases hq with hq | hq | hq | hq
    · rw [List.append_nil] at hq
      exact hx.ret_not_dirty (c := c25) (by decide) rfl hgh hi hq
    · exact hq
    · exact hq (.inl hfr)
    · exact some_none (hx.stack_safe hs).2.2.1 hq
  · -- the next task's head
    have hc1 : SBool.eval env (.cmp .eq .W64 (.var 3) (.bin .add .W64 (.var 35) (.lit 1))) = false := hc.1
    have hk := hm.kept_ro hA.wf
    have hrun' := hx.run_stack hrun (fun a h ↦ by obtain ⟨q, hq, -⟩ := h; cases hq)
      (hm.sameOutside_within hA.wf (wi_edge w25_1)) hk (hm.df.trans hrun.df)
    have hgh' : x.Gh (gOf σ29 env) := hgh.gOf (by decide) rfl
    have e35 : gOf σ29 env 35 = BitVec.ofNat 64 (t + 1) := by
      show BinOp.apply .add .W64 (g 35) (BitVec.ofNat 64 1) = _
      rw [g35, ProverAsm.Commit.X64.RunLayers.add64, BitVec.ofNat_add_ofNat]
    have hts : t + 1 < x.c.stop := by have := of_decide_eq_false (htest ▸ hc1); omega
    exact .done _ (.inl ⟨gOf σ29 env, hA.next (S := w25.S1) (B := c29) (σ := σ29) (p := 17) (lim := []) hm hpc w25_1
      (fresh2_none (by decide)) (fun q hq ↦ aliasesH_ok (by decide) hgh' (hx.run_E hrun') q hq)
      (fun q hq ↦ by simp [c29, base] at hq) (covered_cov (ex := []) (fun _ _ ↦ rfl) w25_1_cov (fun _ h ↦ h))
      ⟨hgh', e35, by omega, hts, _, _, _, hrun'⟩⟩)

/-- **A non-deferred task** (`defer = false`): its view, its `run_layers`, its sink's call (if any), to the
loop's step or a stop. -/
theorem task_nd (hp : Placed code k) (hx : x.Ok) (hrl : RunLayersSpecD x.Sr)
    (htal : ∀ t ∈ runLayersTables, (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0)
    (hlogD : 1 ≤ x.p.logD) (hdata : ∀ s ∈ x.sink, s.1.data ≠ 0) (hdef : x.defer = false) : x.TaskRun k := by
  intro t g st hA
  refine (head_c69 hp hx hA).bind fun st1 ⟨_, h1⟩ ↦ (c69_c194 hp hx hdef h1).bind fun st2 ⟨_, h2⟩ ↦
    (c194_c210 hp hx hrl htal hlogD hdef h2).bind fun st3 h3 ↦ ?_
  rcases h3 with ⟨_, h3⟩ | hs
  · refine (c210_next hp hx hdata h3).bind fun st4 h4 ↦ ?_
    rcases h4 with h4 | ⟨_, h4⟩
    · exact .done _ (.inl h4)
    · refine (c215_c216 hp hx h4).bind fun st5 ⟨_, h5⟩ ↦ (c216_c222 hp hx hdef h5).bind fun st6 h6 ↦ ?_
      rcases h6 with ⟨_, h6⟩ | hs
      · exact (c222_c25 hp hx h6).mono fun _ h ↦ .inl h
      · exact .done _ (.inr hs)
  · exact .done _ (.inr hs)

/-- **The task loop**, by the tasks left: from the head of task `t` to the closure's return or a stop. -/
theorem loop (hp : Placed code k) (hx : x.Ok) (hrun : x.TaskRun k) :
    ∀ n t g st, x.c.stop - t ≤ n → At2 k x.m0 208 x.Out NoH c29 (x.PH t) g st →
      Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ x.Done st') st
  | 0, _, _, _, hn, hA => absurd hA.p.2.2.2.1 (by omega)
  | n + 1, t, g, st, hn, hA =>
    (hrun t g st hA).bind fun st1 h1 ↦ by
      rcases h1 with ⟨g1, h1⟩ | hs
      · refine (c25_next hp hx h1).bind fun st2 h2 ↦ ?_
        rcases h2 with ⟨g2, h2⟩ | hd
        · exact loop hp hx hrun n (t + 1) g2 st2 (by have := hA.p.2.2.2.1; omega) h2
        · exact .done _ (.inr hd)
      · exact .done _ (.inl hs)

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
