/-
  Rv64mc.Proof.Runtime.KeepsNext

  `memcpy` and `memset` keep `NEXT` under their existing partial contracts (`memcpy_keepsNext`,
  `memset_keepsNext`): each keeps every byte outside its destination (`memcpy` those apart from the stack below its
  stack pointer, which `NEXT`'s eight bytes are, below `stackLimit`), and its destination is owned (`CopyApart`,
  `MemsetSpecO`), so below `NEXT` or at or above the stack pointer, apart from `NEXT`'s bytes. `NEXT`'s eight bytes
  kept give `NEXT` kept when its address is a multiple of 8 (`Env.next_eq_of_bytes`), a fact of the image
  (`Final/EndT.next_aligned_check`).

  ## Main results

  * `Holds.mono_pre`, `Env.next_eq_of_bytes`, `Env.next_setMem_ne`, `Env.next_eq_of_keep`
  * `memcpy_keepsNext`, `memset_keepsNext`
-/

import Rv64mc.Spec.Runtime.KeepsNext
import Rv64mc.Spec.Runtime.MemsetOwned
import Rv64mc.Proof.Runtime.MemcpyNextB

namespace Rv64mc

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime

/-- **A weaker postcondition, under the whole precondition at entry.** -/
theorem Holds.mono_pre {env : Env} {p : Lprog (Op Reg) Reg} {f need : Nat}
    {Pre : (Reg → Word) → MachineState → Prop}
    {Post Post' : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Out : (Reg → Word) → MachineState → Word → Prop} (h : Holds env p f need Pre Post Out)
    (hpost : ∀ ret top regs m r' m', Holds.pre env need Pre ret top regs m →
      Holds.post env Post Out ret top regs m r' m' → Post' regs m r' m') :
    Holds env p f need Pre Post' Out :=
  fun G n Q ret top rest regs m hpre hk =>
    h G n Q ret top rest regs m hpre fun r' m' hq =>
      hk r' m' ⟨hq.1, hq.2.1, hq.2.2.1, hpost _ _ _ _ _ _ hpre hq⟩

namespace Env

variable {env : Env}

/-- **`NEXT`'s eight bytes kept keep `NEXT`**, its address a multiple of 8. -/
theorem next_eq_of_bytes {m m' : MachineState} (hal : env.nextAddr.toNat % 8 = 0)
    (h : ∀ b, InRange env.nextAddr 8 b → m'.getByte b = m.getByte b) : env.next m' = env.next m := by
  have := env.layout
  have := env.stackLimit.isLt
  refine getMem_eq_of_bytes hal fun k hk => h _ ?_
  unfold InRange
  rw [toNat_add_lt (by omega)]
  omega

/-- A store elsewhere keeps `NEXT`. -/
theorem next_setMem_ne {m : MachineState} {a v : Word} (h : a ≠ env.nextAddr) :
    env.next (m.setMem a v) = env.next m :=
  MachineState.getMem_setMem_ne (Ne.symm h)

/-- Stores into the stack keep `NEXT`, the innermost first. -/
theorem next_setMem_stack_trans {m : MachineState} {a v X : Word} (h : env.next m = X)
    (hlo : env.stackLimit.toNat ≤ a.toNat) : env.next (m.setMem a v) = X :=
  (next_setMem_stack hlo).trans h

/-- A byte of `NEXT` is in no owned range. -/
theorem not_inRange_of_owned {m : MachineState} {top a b : Word} {n : Nat} (h : env.Owned m top a n)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hb : InRange env.nextAddr 8 b) : ¬ InRange a n b := by
  have := env.layout
  unfold InRange at *
  rcases h.1 with h1 | h1 <;> omega

/-- A byte of `NEXT` is apart from the stack. -/
theorem offStack_of_next {top b : Word} (hb : InRange env.nextAddr 8 b) : OffStack env top b 1 := by
  have := env.layout
  unfold InRange at hb
  exact Or.inl (by omega)

/-- **A byte frame around a range in the stack keeps `NEXT`**, its address a multiple of 8: `memcpy`'s keep
    (`CopyPost`), or `memset`'s `ByteFrame` with any `t`. -/
theorem next_eq_of_keep {m m' : MachineState} {d t : Word} {n : Nat} (hal : env.nextAddr.toNat % 8 = 0)
    (hd : env.stackLimit.toNat ≤ d.toNat)
    (h : ∀ b, ¬ InRange d n b → OffStack env t b 1 → m'.getByte b = m.getByte b) : env.next m' = env.next m :=
  next_eq_of_bytes hal fun b hb => h b (fun hb' => by
    have := env.layout; unfold InRange at hb hb'; omega) (offStack_of_next hb)

end Env

namespace Proof.Runtime.KeepsNext

variable {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}

/-- **`memcpy` keeps `NEXT`**, its address a multiple of 8. -/
theorem memcpy_keepsNext (hal : env.nextAddr.toNat % 8 = 0) (h : MemcpySpec env p i need) :
    Holds env p i need (fun regs m => CopyPre false regs m ∧ CopyApart env regs m) (WithNext env (CopyPost env))
      CopyOut :=
  h.mono_pre fun _ _ regs m _ _ ⟨⟨_, hsp⟩, hstk, _, hnx, ⟨_, hap⟩, _⟩ ⟨_, _, _, hq⟩ =>
    ⟨hq, Env.next_eq_of_bytes hal fun b hb => hq.2.2 b (by
      rcases hap with h0 | ⟨ho, _⟩
      · unfold InRange; omega
      · exact Env.not_inRange_of_owned ho hnx (by rw [hsp]; omega) hb) (Env.offStack_of_next hb)⟩

/-- **`memset` keeps `NEXT`**, its address a multiple of 8. -/
theorem memset_keepsNext (hal : env.nextAddr.toNat % 8 = 0) (h : MemsetSpecO env p i need) :
    Holds env p i need
      (fun regs m => SetPre regs m ∧ ((regs .x12).toNat = 0 ∨ env.Owned m (regs .x2) (regs .x10) (regs .x12).toNat))
      (WithNext env SetPost) CopyOut :=
  h.mono_pre fun _ _ regs m _ _ ⟨⟨_, hsp⟩, hstk, _, hnx, ⟨_, hap⟩, _⟩ ⟨_, _, _, hq⟩ =>
    ⟨hq, Env.next_eq_of_bytes hal fun b hb => hq.2.2 b (by
      rcases hap with h0 | ho
      · unfold InRange; omega
      · exact Env.not_inRange_of_owned ho hnx (by rw [hsp]; omega) hb)⟩

end Proof.Runtime.KeepsNext

end Rv64mc

/-- info: 'Rv64mc.Proof.Runtime.KeepsNext.memcpy_keepsNext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.KeepsNext.memcpy_keepsNext

/-- info: 'Rv64mc.Proof.Runtime.KeepsNext.memset_keepsNext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.KeepsNext.memset_keepsNext
