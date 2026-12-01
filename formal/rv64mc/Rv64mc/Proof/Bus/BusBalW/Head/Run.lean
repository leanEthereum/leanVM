/-
  Rv64mc.Proof.Bus.BusBalW.Head.Run

  The head of `Model.verifyBusBalanceRust` (`BusBalW.headRust`, then `fromShare`) as the code steps it, one
  continuation per call: `r1` after the depth's check (the grind and the weights), `r2` (`beta`), `r3` (the GKR), `r4`
  (the count root's checked test), `r5` (`memory`), `r6` (`memory_final`), `r7` (`bytecode_final`, then `fromShare`).
  Each part of the head's functional proof carries the whole run as one of them from the current transcript state.

  `holdsT_sel` instantiates a contract quantified over a value at a value chosen from the call's registers and memory,
  so that one contract serves calls of the same callee at different values (chosen by the return address, `x1`).

  ## Main definitions

  * `pl`, `r1`, `r2`, `r3`, `r4`, `r5`, `r6`, `r7`

  ## Main results

  * `g_eq`, `r1_run`, `r2_run`, `r3_run`, `r4_run`, `r5_run`, `r6_run`, `r7_run`, `holdsT_sel`
-/

import Rv64mc.Proof.Bus.BusBalW.FDefs

namespace Rv64mc.Proof.Bus.BusBalW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Model

/-- `push`'s bus layout. -/
abbrev pl (l : LayoutRust) : BusLayoutRust := busLayoutRust (fwLog l) l.push

/-- After `bytecode_final`'s call: the rest from the share. -/
def r7 (l : LayoutRust) (bc : BytecodeRust) (w : List E) (beta : E) (pt tv mem : List E) (mf : E) :
    TM BusResultRust := do
  let bf ← TM.nextScalar
  fromShare l bc ⟨w, beta, pt, tv, mem, mf, bf⟩

/-- From `memory_final`'s call. -/
def r6 (l : LayoutRust) (bc : BytecodeRust) (w : List E) (beta : E) (pt tv mem : List E) : TM BusResultRust := do
  let mf ← TM.nextScalar
  r7 l bc w beta pt tv mem mf

/-- From `memory`'s call. -/
def r5 (l : LayoutRust) (bc : BytecodeRust) (w : List E) (beta : E) (pt tv : List E) : TM BusResultRust := do
  let mem ← TM.nextScalars 2
  r6 l bc w beta pt tv mem

/-- From the count root's checked test. -/
def r4 (l : LayoutRust) (bc : BytecodeRust) (w : List E) (beta cr : E) (pt tv : List E) : TM BusResultRust := do
  TM.whenChecked (TM.require (cr ≠ 0))
  r5 l bc w beta pt tv

/-- From the GKR's call. -/
def r3 (l : LayoutRust) (bc : BytecodeRust) (w : List E) (beta : E) : TM BusResultRust := do
  let (cr, pt, tv) ← verifyGkrRust (pl l).depth
  r4 l bc w beta cr pt tv

/-- From `beta`'s sample. -/
def r2 (l : LayoutRust) (bc : BytecodeRust) (w : List E) : TM BusResultRust := do
  let beta ← TM.sample
  r3 l bc w beta

/-- After the depth's check: the grind, the weights, then `r2`. -/
def r1 (l : LayoutRust) (bc : BytecodeRust) : TM BusResultRust := do
  TM.grindCheck (busGrindingBitsRust (pl l).depth)
  let w ← TM.samples (1 <<< 4)
  r2 l bc w

theorem prog_eq (l : LayoutRust) (bc : BytecodeRust) :
    headRust l >>= fromShare l bc = TM.require ((pl l).depth < 64) >>= fun _ => r1 l bc := by
  simp only [headRust, r1, r2, r3, r4, r5, r6, r7, bind_assoc, pure_bind]

/-- **The whole run** from the entry's state: the depth's check, then `r1`. -/
theorem g_eq (a : Arg) : a.G = if (pl a.l).depth < 64 then (r1 a.l a.bc).run a.t else none := by
  have e : a.G = (headRust a.l >>= fromShare a.l a.bc).run a.t := by
    rw [Arg.G, vbb_run, StateT.run_bind]; rfl
  rw [e, prog_eq, StateT.run_bind]
  by_cases h : (pl a.l).depth < 64
  · rw [ite_eq_left_iff.2 (fun h' => absurd h h')]; simp only [StateT.run, TM.require, h]; rfl
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' h)]; simp only [StateT.run, TM.require, h]; rfl

theorem r1_run (l : LayoutRust) (bc : BytecodeRust) (t : TState) :
    (r1 l bc).run t = ((TM.grindCheck (busGrindingBitsRust (pl l).depth)).run t).bind
      fun p => ((TM.samples 16).run p.2).bind fun q => (r2 l bc q.1).run q.2 := by
  simp only [r1, StateT.run_bind]; rfl

theorem r2_run (l : LayoutRust) (bc : BytecodeRust) (w : List E) (t : TState) :
    (r2 l bc w).run t = (r3 l bc w t.sponge.sample.1).run { t with sponge := t.sponge.sample.2 } := by
  simp only [r2, StateT.run_bind]; rfl

theorem r3_run (l : LayoutRust) (bc : BytecodeRust) (w : List E) (beta : E) (t : TState) :
    (r3 l bc w beta).run t = ((verifyGkrRust (pl l).depth).run t).bind
      fun p => (r4 l bc w beta p.1.1 p.1.2.1 p.1.2.2).run p.2 := by
  simp only [r3, StateT.run_bind]
  rcases (verifyGkrRust (pl l).depth).run t with _ | ⟨⟨cr, pt, tv⟩, t'⟩ <;> rfl

theorem r4_run (l : LayoutRust) (bc : BytecodeRust) (w : List E) (beta cr : E) (pt tv : List E) (t : TState) :
    (r4 l bc w beta cr pt tv).run t = if t.checked ∧ cr = 0 then none else (r5 l bc w beta pt tv).run t := by
  simp only [r4, StateT.run_bind, TM.whenChecked]
  cases hc : t.checked <;> by_cases h0 : cr = 0 <;>
    simp [TM.checked, TM.require, StateT.run, bind, hc, h0, Pure.pure, StateT.pure]

theorem r5_run (l : LayoutRust) (bc : BytecodeRust) (w : List E) (beta : E) (pt tv : List E) (t : TState) :
    (r5 l bc w beta pt tv).run t = ((TM.nextScalars 2).run t).bind fun p => (r6 l bc w beta pt tv p.1).run p.2 := by
  simp only [r5, StateT.run_bind]; rfl

theorem r6_run (l : LayoutRust) (bc : BytecodeRust) (w : List E) (beta : E) (pt tv mem : List E) (t : TState) :
    (r6 l bc w beta pt tv mem).run t = (TM.nextScalar.run t).bind fun p => (r7 l bc w beta pt tv mem p.1).run p.2 := by
  simp only [r6, StateT.run_bind]; rfl

theorem r7_run (l : LayoutRust) (bc : BytecodeRust) (w : List E) (beta : E) (pt tv mem : List E) (mf : E)
    (t : TState) :
    (r7 l bc w beta pt tv mem mf).run t =
      (TM.nextScalar.run t).bind fun p => (fromShare l bc ⟨w, beta, pt, tv, mem, mf, p.1⟩).run p.2 := by
  simp only [r7, StateT.run_bind]; rfl

section Sel

variable {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} {α : Type}

/-- **A contract at a value chosen from the call's registers and memory.** -/
theorem holdsT_sel {Pre : α → (Reg → Word) → MachineState → Prop}
    {Post : α → (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Out : (Reg → Word) → MachineState → Word → Prop}
    {Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    (h : ∀ x, HoldsT env p i need (Pre x) (Post x) Out Stop) (sel : (Reg → Word) → MachineState → α) :
    HoldsT env p i need (fun r M => Pre (sel r M) r M) (fun r M r' m' => Post (sel r M) r M r' m') Out Stop :=
  fun Q ret top rest regs m hpre hstop hk => h (sel regs m) Q ret top rest regs m hpre hstop hk

end Sel

end Rv64mc.Proof.Bus.BusBalW.Head

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Head.g_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Head.g_eq
