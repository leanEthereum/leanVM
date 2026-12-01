/-
  Rv64mc.Core.HoldsOfHoldsTStop

  The bridges of the hybrid route (`campaign/scope-mainspec.md` 2.4): partial contracts whose precondition adds
  `Windows` at the stack pointer, proved from or beside total ones.

  * `HoldsT.holds_stop_code`: a total contract whose stopping states all have `a0 ≠ 0` (`AbortStop` above all) gives
    the partial one, with `Windows` added to the precondition and the code map kept added to the postcondition. What
    the partial contract then says of a run that ends inside the call: nothing. A stopping state is the halting
    `ECALL` (`t0 = 0`, `stmtCtx`'s acceptance); under SP1's context it does not accept, since `sp1Ctx` accepts only
    with `a0 = 0`, and its step traps (`sp1Ecall_halt`), so the partial judgement finds it safe for every `Q`. This is
    how `Holds` and `rv64_sound` treat every halt: only a halt with `a0 = 0` must satisfy the caller's `Q` (at the end,
    `Verdict`), and a total contract never stops there.
  * `HoldsT.holds_abort_code`, `HoldsT.holds_abort`: the same at `AbortStop`, with and without the code map.
  * `HoldsT.holds_and`, `HoldsT.holds_and_out`: a total contract and a partial functional one of the same function
    give one `Holds` with both postconditions and the code map kept, under both preconditions and `Windows`, with the
    total or the partial contract's memory frame (`HoldsT.of_holds_out`: `HoldsT.of_holds` with the partial one's).
  * `HoldsW`: the windowed partial contract (`Holds` with `Windows` in the precondition and the code map kept in the
    postcondition), the form a function proved on the hybrid route states; `Windows.after_frame` re-establishes a
    caller's `Windows` after a call from the callee's memory frame and its code map kept.
  * `Holds.mono`, `Env.Frame.mono_out`: a stronger precondition, a weaker postcondition, a larger `Out`; so a
    windows-free contract implies its windowed precondition form (`Holds.windowed`).

  ## Main definitions

  * `HoldsW`

  ## Main results

  * `sp1_halt_safe`, `HoldsT.holds_stop_code`, `HoldsT.holds_abort_code`, `HoldsT.holds_abort`, `HoldsT.holds_and`,
    `HoldsT.of_holds_out`, `HoldsT.holds_and_out`
  * `Holds.mono`, `Holds.windowed`, `Env.Frame.mono_out`, `Windows.after_frame`
-/

import Rv64mc.Core.HoldsTOfHolds
import Rv64mc.Core.AbortStop
import Rv64mc.Core.Sp1
import Rv64mc.Total.ToContractStop

namespace Rv64mc

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Lprog.RiscV.Machine

/-- **A halt with `a0 ≠ 0` is safe under SP1's context**, under any stack and for any `Q`: it does not accept, and
    its `ECALL` traps. -/
theorem sp1_halt_safe {p : Lprog (Op Reg) Reg} {fr : Frame} {st : List Frame} {r' : Reg → Word}
    {m' : MachineState} (ha : rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩) (h10 : r' .x10 ≠ 0) (st' : List Frame)
    {G : State rvIsa → Prop} {k : Nat} {Q : State rvIsa → Prop} :
    rvIsa.SafeN p sp1Ctx G k Q ⟨fr :: st', r', m'⟩ := by
  rcases ha with ha | ⟨n, hf, h5⟩
  · cases ha
  obtain ⟨fn, pc, rv, top⟩ := fr
  simp only [Isa.fetch] at hf
  cases hfd : p[fn]? with
  | none => simp [hfd] at hf
  | some fd =>
    rw [hfd, Option.bind_some] at hf
    refine Ascent.SafeN.mono (Nat.le_succ k) (SafeN.ext hfd hf (fun hacc => ?_) sp1Ctx_ext_ne_wrong
      fun r'' m'' es he => ?_)
    · simp only [sp1Ctx, getReg_ofParts] at hacc
      exact absurd (by simpa using hacc.2) h10
    · obtain ⟨u, hag, hc, hu⟩ := he
      have hu5 : u.getReg .x5 = 0 := by
        rw [← hag.regs .x5]; simpa [getReg_ofParts, stmtCtx] using h5
      rw [sp1Ecall_halt hc hu5] at hu
      cases hu

namespace Env

variable {env : Env}

/-- A frame with a smaller `out` is one with a larger. -/
theorem Frame.mono_out {top : Word} {out out' : Word → Prop} {m m' : MachineState} (h : env.Frame top out m m')
    (hout : ∀ a, out a → out' a) : env.Frame top out' m m' :=
  ⟨h.1, h.2.1, fun a ha => h.2.2 a fun hw => ha (hw.imp_right fun hw => hw.imp_right fun hw =>
    hw.imp_right (hout a))⟩

end Env

/-- **A caller's `Windows` after a call**: the callee keeps the code map, and its memory frame grows `NEXT`. -/
theorem Windows.after_frame {env : Env} {top top' : Word} {out : Word → Prop} {m m' : MachineState}
    (h : Windows env top m) (hc : m'.code = m.code) (hf : env.Frame top' out m m') : Windows env top m' :=
  h.after hc hf.1

namespace Holds

variable {env : Env} {p : Lprog (Op Reg) Reg} {f : Nat} {need : Nat}
  {Pre Pre' : (Reg → Word) → MachineState → Prop}
  {Post Post' : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
  {Out Out' : (Reg → Word) → MachineState → Word → Prop}

/-- **A stronger precondition, a weaker postcondition and a larger `Out`.** -/
theorem mono (h : Holds env p f need Pre Post Out) (hpre : ∀ regs m, Pre' regs m → Pre regs m)
    (hpost : ∀ regs m r' m', Pre' regs m → Post regs m r' m' → Post' regs m r' m')
    (hout : ∀ regs m a, Pre' regs m → Out regs m a → Out' regs m a) : Holds env p f need Pre' Post' Out' :=
  fun G n Q ret top rest regs m ⟨he, hs, hst, hn, hP, hal⟩ hk =>
    h G n Q ret top rest regs m ⟨he, hs, hst, hn, hpre _ _ hP, hal⟩ fun r' m' ⟨ha, hf, hs', hq⟩ =>
      hk r' m' ⟨ha, hf.mono_out (hout _ _ · hP), hs', hpost _ _ _ _ hP hq⟩

/-- A windows-free contract gives its windowed precondition form. -/
theorem windowed (h : Holds env p f need Pre Post Out) :
    Holds env p f need (fun regs m => Pre regs m ∧ Windows env (regs .x2) m) Post Out :=
  h.mono (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) fun _ _ _ _ h => h

end Holds

/-- **The windowed partial contract** of function `i` of `p`: `Holds` with `Windows` at the stack pointer added to
    the precondition and the code map kept added to the postcondition, so that a caller has `Windows` again after the
    call (`Windows.after_frame`). -/
abbrev HoldsW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (need : Nat)
    (Pre : (Reg → Word) → MachineState → Prop)
    (Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop)
    (Out : (Reg → Word) → MachineState → Word → Prop := fun _ _ _ => False) : Prop :=
  Holds env p i need (fun regs m => Pre regs m ∧ Windows env (regs .x2) m)
    (fun regs m r' m' => Post regs m r' m' ∧ m'.code = m.code) Out

namespace HoldsT

variable {env : Env} {p : Lprog (Op Reg) Reg} {f : Nat} {need : Nat}
  {Pre Pre' : (Reg → Word) → MachineState → Prop}
  {Post Post' : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
  {Out Out' : (Reg → Word) → MachineState → Word → Prop}
  {Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}

/-- **A total contract whose stopping states have `a0 ≠ 0` gives the windowed partial one**: `Windows` at the stack
    pointer in the precondition, the code map kept in the postcondition. -/
theorem holds_stop_code (h : HoldsT env p f need Pre Post Out Stop)
    (hs : ∀ regs m r' m', Pre regs m → Stop regs m r' m' → r' .x10 ≠ 0) : HoldsW env p f need Pre Post Out :=
  fun G n Q ret top rest regs m ⟨he, hst, hS, hn, ⟨hP, hw⟩, hal⟩ hk =>
    (h.contract.contract_stop (c' := sp1Ctx) (fun _ _ _ => rfl) (fun _ _ => WinOk.nil)
        fun _ _ _ _ _ _ _ _ rest hpre hstop ha _ _ _ =>
          sp1_halt_safe ha (hs _ _ _ _ hpre.1.2.2.2.2.1 hstop) (_ ++ rest))
      G n Q ret top rest regs m ⟨⟨he, hst, hS, hn, hP, hal⟩, he.2 ▸ hw⟩
      fun r' m' ⟨⟨ha, hf, hs', hq⟩, hc⟩ => hk r' m' ⟨ha, hf, hs', hq, hc⟩

/-- **A total contract that may abort gives the windowed partial one.** -/
theorem holds_abort_code (h : HoldsT env p f need Pre Post Out AbortStop) : HoldsW env p f need Pre Post Out :=
  h.holds_stop_code fun _ _ r' _ _ (h2 : r' .x10 = 2) => by rw [h2]; decide

/-- **A total contract that may abort gives the partial one**, with `Windows` at the stack pointer. -/
theorem holds_abort (h : HoldsT env p f need Pre Post Out AbortStop) :
    Holds env p f need (fun regs m => Pre regs m ∧ Windows env (regs .x2) m) Post Out :=
  h.holds_abort_code.mono (fun _ _ h => h) (fun _ _ _ _ _ h => h.1) fun _ _ _ _ h => h

/-- **A total contract and a partial functional one give one windowed `Holds` with both postconditions**, under both
    preconditions, with the total contract's memory frame. -/
theorem holds_and (ht : HoldsT env p f need Pre Post Out Stop) (hp : Holds env p f need Pre' Post' Out')
    (hs : ∀ regs m r' m', Pre regs m → Stop regs m r' m' → r' .x10 ≠ 0) :
    HoldsW env p f need (fun regs m => Pre regs m ∧ Pre' regs m)
      (fun regs m r' m' => Post regs m r' m' ∧ Post' regs m r' m') Out :=
  (ht.of_holds hp).holds_stop_code fun regs m r' m' h => hs regs m r' m' h.1

/-- **`HoldsT.of_holds` with the partial contract's memory frame**: a total contract and a partial one give a total
    contract with both postconditions and the partial one's `Out`. -/
theorem of_holds_out (ht : HoldsT env p f need Pre Post Out Stop) (hp : Holds env p f need Pre' Post' Out') :
    HoldsT env p f need (fun regs m => Pre regs m ∧ Pre' regs m)
      (fun regs m r' m' => Post regs m r' m' ∧ Post' regs m r' m') Out' Stop :=
  (ht.contract.and_contract hp.contract
      (fun _ _ _ _ h => ⟨[], Isa.step_ok_of_ext_not_ok (fun _ _ _ _ h => by cases h) h⟩)
      (fun _ _ => WinOk.nil) fun _ _ _ _ _ h => h).mono
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, hP'⟩, hal⟩, hw⟩ =>
      ⟨⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩, ⟨he, hs, hst, hn, hP', hal⟩⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨⟨ha, _, hs, hq⟩, hc⟩, ⟨_, hf', _, hq'⟩⟩ =>
      ⟨⟨ha, hf', hs, hq, hq'⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- **`HoldsT.holds_and` with the partial contract's memory frame**: for a total contract of safety alone, whose
    `Out` is coarse. -/
theorem holds_and_out (ht : HoldsT env p f need Pre Post Out Stop) (hp : Holds env p f need Pre' Post' Out')
    (hs : ∀ regs m r' m', Pre regs m → Stop regs m r' m' → r' .x10 ≠ 0) :
    HoldsW env p f need (fun regs m => Pre regs m ∧ Pre' regs m)
      (fun regs m r' m' => Post regs m r' m' ∧ Post' regs m r' m') Out' :=
  (ht.of_holds_out hp).holds_stop_code fun regs m r' m' h => hs regs m r' m' h.1

end HoldsT

end Rv64mc

/-- info: 'Rv64mc.sp1_halt_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.sp1_halt_safe

/-- info: 'Rv64mc.HoldsT.holds_stop_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.HoldsT.holds_stop_code

/-- info: 'Rv64mc.HoldsT.holds_abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.HoldsT.holds_abort

/-- info: 'Rv64mc.HoldsT.holds_and' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.HoldsT.holds_and

/-- info: 'Rv64mc.HoldsT.holds_and_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.HoldsT.holds_and_out

/-- info: 'Rv64mc.Holds.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Holds.mono

/-- info: 'Rv64mc.Windows.after_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Windows.after_frame
