module

public import X86.Pilot.Program
public import X86.Pilot.SweepLMCProgram
public import X86.Pilot.SweepRPProgram
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.PSumSpec
public import X86.Pilot.PSumChunk
public import X86.Pilot.PSumEntry
public import X86.Pilot.PSumHead
public import X86.Pilot.PSumCoef
public import X86.Pilot.PSumSmp
public import X86.Pilot.PSumFree
public import X86.Pilot.PSumTail
public import X86.Pilot.PSumPush
public import X86.Pilot.PSumFoldA
public import X86.Pilot.PSumFoldB
public import X86.Pilot.PSumArp3
public import X86.Pilot.PSumElem4
public import X86.Code.F.Sumcheck_product_sumcheck
public import X86.Code.Placed

/-!
# `sumcheck::product_sumcheck` in the program

`PSumSpec.spec_of` over the fourteen steps; `field::mul`, `ProverState::sample`, `add_round_poly`, `grow_one`
(`Grow_one_12`), `multilinear::fold` discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `stable_pcs::sumcheck::product_sumcheck(ps, a, b, width, scale)`: its contract at its address in the program, its
callees' discharged, libc's allocator succeeding. -/
theorem proverProductSumcheck [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Sumcheck_product_sumcheck.offset) PSumDefs.Pre PSumDefs.Post :=
  have hp := X86.Code.F.Sumcheck_product_sumcheck.placed h
  have hmul := Spec.at_entry (X86.Code.F.Field_mul.placed h) X86.Code.F.Field_mul.entry_at (fieldMul h)
  have hsmp := Spec.at_entry (X86.Code.F.Sample.placed h) X86.Code.F.Sample.entry_at (sample h)
  have harp := Spec.at_entry (X86.Code.F.Add_round_poly.placed h) X86.Code.F.Add_round_poly.entry_at
    (proverAddRoundPoly h hlibc)
  have hg := Spec.at_entry (X86.Code.F.Grow_one_12.placed h) X86.Code.F.Grow_one_12.entry_at (GrowNN.growOne_12 h hlibc)
  have hfo := Spec.at_entry (X86.Code.F.Multilinear_fold.placed h) X86.Code.F.Multilinear_fold.entry_at
    (multilinearFold h hlibc)
  PSumSpec.spec_of ⟨PSumEntry.entryOk hp, PSumHead.headOk hp, PSumChunk.chunkOk hp, PSumElem.elemOk hp,
    PSumCoef.mul1Ok hp hmul, PSumCoef.mul2Ok hp hmul, PSumArp.arpOk hp harp, PSumSmp.smpOk hp hsmp,
    PSumPush.pushOk hp hg, PSumFoldA.foldAOk hp hfo, PSumFree.freeAOk hp hlibc.free, PSumFoldB.foldBOk hp hfo,
    PSumFree.freeBOk hp hlibc.free, PSumTail.tailOk hp⟩

end

end X86.Pilot
