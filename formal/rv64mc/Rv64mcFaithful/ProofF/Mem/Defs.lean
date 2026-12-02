/-
  Rv64mcFaithful.ProofF.Mem.Defs

  `memsetH_of_G`: the pilot's `MemsetH` from `MemsetGH`. The T1 contracts themselves are in
  `Shared/Contracts/Mem.lean`, exported here under the names `Rv64mc.ProofF.Mem.*` they were first frozen with.

  ## Main results

  * `memsetH_of_G`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mcFaithful.ProofF.BytecodeNew.Defs

namespace Rv64mc.ProofF.Mem

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.ProofF.BytecodeNew (InHeap blkW MemsetH)

export Rv64mc.ProofF.Shared (MemsetGH MemmoveGH MemcmpH)

/-- **`MemsetH` follows from `MemsetGH`** at the same stack: a destination in the heap, 8-aligned, is in the heap
by `DstOk`'s second case, and its doublewords are the pilot's write set; the bytes set are `MemsetGH`'s first
conjunct. -/
theorem memsetH_of_G {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} (htop : env.alloc.top % 8 = 0)
    (h : MemsetGH env p i need) : MemsetH env p i need := by
  refine Isa.TContract.mono h ?_ ?_ fun _ _ _ _ _ _ _ hs => hs
  · rintro _ top regs m ⟨⟨he, hs, hst, ⟨hd0, hd1, hd8⟩, hal⟩, hw⟩
    refine ⟨⟨he, hs, hst, ?_, hal⟩, hw⟩
    exact .inr (.inr ⟨by omega, by omega⟩)
  · rintro _ _ regs m r' m' ⟨⟨-, -, -, ⟨-, -, hd8⟩, -⟩, -⟩ ⟨⟨ha, hf, hs, hq⟩, hc⟩
    refine ⟨⟨ha, hf.mono fun a hW => ?_, hs, hq.1⟩, hc⟩
    rcases hW with hW | hW
    · exact .inl hW
    · exact .inr ⟨by omega, hW.2⟩

end Rv64mc.ProofF.Mem

/-- info: 'Rv64mc.ProofF.Mem.memsetH_of_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Mem.memsetH_of_G
