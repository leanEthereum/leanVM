/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PEpi

  **The error exits' common end**: from the `Err` paths' state with nothing left to free (`ErrSt V [] spent`), the
  epilogue's cut `C1572`: the frame and the code as every cut keeps them, and `HeapPost` with the entry's live set
  (`PostRel` with nothing new), whose `VlPost` is the Model's `none` branch: `Err`'s niche in the slot, the live set
  as it was, no panic.

  ## Main results

  * `c1572_of_err`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.Cuts

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Rv64mc.Heap Rv64mc.Heap.Llff

/-- **An error exit with nothing left to free is the epilogue's cut.** -/
theorem c1572_of_err {V : Ent} {spent : Nat} {r : Reg → Word} {M : MachineState} (hE : ErrSt V [] spent r M) :
    C1572 V r M := by
  obtain ⟨hrun, hnf, ⟨h2, hsv, hfr, hst, hcode, ⟨h, hat, -⟩, -⟩, hres⟩ := hE
  refine ⟨h2, hsv, hfr, hst, hcode, h, V.live, by simpa using hat,
    ⟨fun b hb _ => hb, fun b hb hbl => absurd hb hbl⟩, ?_⟩
  simp only [VlPost, hrun]
  exact ⟨hres, List.Perm.refl _, hnf⟩

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.c1572_of_err' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.c1572_of_err
