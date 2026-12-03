module

public import Functional.HashSignatures
public import Security.SufCma

/-!
# Hash-based signatures: the random seed

The master seed both schemes' key generation starts from, sampled uniformly (`sampleMasterSeed`),
the seed of the SUF-CMA games of `LeanXmss.lean` and `LeanSphincs.lean`.
-/

@[expose] public section

namespace HashSig

noncomputable def sampleMasterSeed : ProbComp MasterSeed :=
  letI := SampleableType.ofFintype MasterSeed
  $ᵗ MasterSeed

end HashSig

end
