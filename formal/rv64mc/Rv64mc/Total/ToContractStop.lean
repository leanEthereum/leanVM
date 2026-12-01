/-
  Rv64mc.Total.ToContractStop

  `Total/ToContract.lean` with a stopping set: a total contract gives the partial one with the same pre- and
  postcondition when each of its stopping states is safe in the partial contract's context under any caller's stack.
  Written against machine-checked's `lprog` package only, in its namespaces, so that it can move there unchanged.

  A total run ends returned or at an accepting state with a nonempty stack in its stopping set. The first is the
  partial contract's continuation, as in `TContract.contract`; the second is a state the partial judgement must find
  safe, which is the hypothesis. At rv64mc's machines such a state is the halting `ECALL` with `a0 ≠ 0`: SP1's halt
  there traps and does not accept (`Core/HoldsOfHoldsTStop.lean`).

  ## Main results

  * `Total.safeN_append_stop`: a total run is safe under a longer stack, in another context, if its stopping states are
  * `Isa.TContract.contract_stop`: a total contract whose stopping states are safe gives the partial one
-/

import Rv64mc.Total.ToContract

namespace Lprog

namespace Total

open Isa

variable {I : Isa} {p : Lprog I.Op I.Reg} {E E' : Type} {c : Context I E} {c' : Context I E'}

/-- **A total run is safe under a longer stack, in another context, if its stopping states are**: a run from `s`
    total under `c`, whose external calls may all trap, is safe under `c'` within a budget from `s` with `rest`
    appended, if every state it returns to `rest` in is, and every accepting state with a nonempty stack where `Q`
    holds is safe with `rest` appended. -/
theorem safeN_append_stop (hc : ∀ k regs m, c.ext k regs m .trap) {G Q G' Q' : State I → Prop}
    {rest : List Frame} {n : Nat}
    (hQ : ∀ s, I.accept p c s → Q s → s.stack ≠ [] → ∀ k, I.SafeN p c' G' k Q' (s.append rest))
    (hret : ∀ regs m, Q ⟨[], regs, m⟩ → I.SafeN p c' G' n Q' ⟨rest, regs, m⟩)
    {s : State I} (h : I.Total p c G Q s) : ∀ k ≤ n, I.SafeN p c' G' k Q' (s.append rest) := by
  induction h with
  | @done s _ ha hq =>
    obtain ⟨_ | ⟨fr, st⟩, regs, m⟩ := s
    · exact fun k hk => Ascent.SafeN.mono hk (hret regs m hq)
    · exact fun k _ => hQ _ ha hq nofun k
  | @next s _ ht hw hex _ ih =>
    obtain ⟨_ | ⟨fr, st⟩, regs, m⟩ := s
    · obtain ⟨_, _, ⟨⟩⟩ := hex
    have hne : ∀ k, I.fetch p ⟨fr :: st, regs, m⟩ ≠ some (.Lext k) := fun k he =>
      ht (step_trap_of_ext hc he)
    intro k hk
    cases k with
    | zero => exact Ascent.SafeN.zero
    | succ k =>
      refine Ascent.SafeN.intro (fun ha => ?_) fun o ho => ?_
      · rcases ha with ha | ⟨k, he, -⟩
        · cases ha
        · exact absurd (by simpa [Isa.fetch, State.append] using he) (hne k)
      · cases o with
        | ok t =>
          obtain ⟨es, h'⟩ := ho
          obtain ⟨t₀, h₀, rfl⟩ := step_append_ok_inv (rest := rest) h'
          exact ih t₀ ⟨[], step_of_not_ext hne h₀⟩ k (by omega)
        | trap => trivial
        | wrong => exact hw (step_of_not_ext (o := .wrong) hne (step_append_of_not_ok nofun ho))

end Total

namespace Isa.TContract

variable {I : Isa} {p : Lprog I.Op I.Reg} {E E' : Type} {c : Context I E} {c' : Context I E'}
  {G : State I → Prop} {f : Nat} {Pre : BitVec 64 → BitVec 64 → (I.Reg → BitVec 64) → I.M → Prop}
  {Post Stop : BitVec 64 → BitVec 64 → (I.Reg → BitVec 64) → I.M → (I.Reg → BitVec 64) → I.M → Prop}

/-- **A total contract whose stopping states are safe gives the partial one**, over any context, if every external
    call may trap under the total one's context, the obligation holds at a returned program, and every accepting
    state with a nonempty stack in the stopping set is safe under `c'` under any caller's stack. -/
theorem contract_stop (ht : I.TContract p c G f Pre Post Stop) (hc : ∀ k regs m, c.ext k regs m .trap)
    (hG0 : ∀ regs m, G ⟨[], regs, m⟩)
    (hstop : ∀ ret top regs m r' m' fr st rest, Pre ret top regs m → Stop ret top regs m r' m' →
      I.accept p c ⟨fr :: st, r', m'⟩ → ∀ G' k Q', I.SafeN p c' G' k Q' ⟨fr :: (st ++ rest), r', m'⟩) :
    I.Contract p c' f Pre Post := by
  intro G' n Q' ret top rest regs m hpre hk
  refine Total.safeN_append_stop (rest := rest) hc (fun s ha hq hne k => ?_)
    (fun r' m' hq => hk r' m' (hq.resolve_right fun h => h.1 rfl).2) (ht.total hpre hG0) n (Nat.le_refl n)
  obtain ⟨_ | ⟨fr, st⟩, r', m'⟩ := s
  · exact absurd rfl hne
  · exact hstop _ _ _ _ _ _ fr st rest hpre (hq.resolve_left fun h => hne h.1).2 ha G' k Q'

end Isa.TContract

end Lprog

/-- info: 'Lprog.Total.safeN_append_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lprog.Total.safeN_append_stop

/-- info: 'Lprog.Isa.TContract.contract_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lprog.Isa.TContract.contract_stop
