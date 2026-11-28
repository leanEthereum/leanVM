/-
  Rv64mc.Proof.Runtime.MemcpyNextB

  `memcpy` keeps `NEXT` wherever its total contract applies (`keepsNext`): `CopyPostT` keeps every byte outside the
  destination and apart from the stack below the stack pointer, and `CopyPreT` puts the destination in the heap
  window (below `heapEnd`, so below the static data and `NEXT`'s address) or in the stack window (from `stackLimit`,
  above `NEXT`'s eight bytes), so `NEXT`'s eight bytes, and so its doubleword, are kept. This is the shape
  `NovelBasisB.total` asks of `memcpy` (`hcp`), with no `Placed` for the destination, which `HoldsT.within` would
  need (`Table/BoolB0.memcpyW`).

  ## Main results

  * `HoldsT.with_pre`: a contract's postcondition with its entry's precondition
  * `getMem_eq_of_bytes`, `keepsNext`
-/

import Rv64mc.Core.HoldsB
import Rv64mc.Core.ReprBytes
import Rv64mc.Spec.Runtime.MemT

namespace Rv64mc

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- **A contract's postcondition with its entry's precondition**: the entry's `HoldsT.pre`, at some return address
    and stack top, holds in every return's postcondition. -/
theorem HoldsT.with_pre {env : Env} {p : Lprog (Op Reg) Reg} {f need : Nat}
    {Pre : (Reg → Word) → MachineState → Prop}
    {Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Out : (Reg → Word) → MachineState → Word → Prop}
    {Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    (h : HoldsT env p f need Pre Post Out Stop) :
    HoldsT env p f need Pre
      (fun regs m r' m' => (∃ ret top, HoldsT.pre env need Pre ret top regs m) ∧ Post regs m r' m') Out Stop := by
  intro Q ret top rest regs m hpre hstop hk
  exact h Q ret top rest regs m hpre hstop fun r' m' ⟨⟨ha, hf, hs, hq⟩, hc⟩ =>
    hk r' m' ⟨⟨ha, hf, hs, ⟨ret, top, hpre⟩, hq⟩, hc⟩

/-- **An aligned doubleword whose eight bytes are kept is kept.** -/
theorem getMem_eq_of_bytes {m m' : MachineState} {a : Word} (ha : a.toNat % 8 = 0)
    (h : ∀ k, k < 8 → m'.getByte (a + BitVec.ofNat 64 k) = m.getByte (a + BitVec.ofNat 64 k)) :
    m'.getMem a = m.getMem a := by
  apply eq_of_forall_extractByte
  intro k hk
  rw [← getByte_aligned ha hk, ← getByte_aligned ha hk]
  exact h k hk

namespace Proof.Runtime.MemcpyNextB

open Rv64mc.Spec.Runtime

/-- **`memcpy` keeps `NEXT`**: its total contract with `NEXT` at most `0` bytes higher, the shape of a caller's
    heap accounting. -/
theorem keepsNext {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : HoldsT env p i need (CopyPreT false env) (CopyPostT env) CopyOut) :
    HoldsT env p i need (CopyPreT false env)
      (fun regs m r' m' => CopyPostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) CopyOut := by
  refine Isa.TContract.mono h.with_pre (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, ⟨⟨_, top, ⟨⟨⟨_, ht⟩, hst, _, _, ⟨_, hd⟩, _⟩, hw⟩⟩, hq⟩⟩, hc⟩ =>
      ⟨⟨ha, hf, hs, hq, Nat.le_of_eq ?_⟩, hc⟩) fun _ _ _ _ _ _ _ h => h
  rename_i regs m r' m'
  have hlay := env.layout
  have hge := hw.nextAddr_ge
  have hal := hw.nextAddr_aligned
  have hhe := hw.heapEnd_le
  rw [Nat.add_zero]
  unfold Env.next
  congr 1
  refine getMem_eq_of_bytes hal fun k hk => hq.2.2 _ ?_ ?_
  · have hk' : (env.nextAddr + BitVec.ofNat 64 k).toNat = env.nextAddr.toNat + k := toNat_add_lt (by omega)
    unfold InRange
    rw [hk']
    rcases hd with h0 | ⟨hh | hs', -⟩ <;> omega
  · have hk' : (env.nextAddr + BitVec.ofNat 64 k).toNat = env.nextAddr.toNat + k := toNat_add_lt (by omega)
    unfold OffStack
    rw [hk']
    omega

end Proof.Runtime.MemcpyNextB

end Rv64mc

/-- info: 'Rv64mc.Proof.Runtime.MemcpyNextB.keepsNext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.MemcpyNextB.keepsNext
