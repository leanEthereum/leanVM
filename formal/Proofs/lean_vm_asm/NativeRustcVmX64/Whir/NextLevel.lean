module

public import NativeRustcVmX64.Whir.NextLevel.Mid
public import NativeRustcVmX64.Whir.NextLevel.Glue
public import Bridge.NativeRustcVmX64.Code.Vm.EachRowOfNextLevel.Names
public import Bridge.NativeRustcVmX64.Code.Vm.GlueLevel.Names
public import Bridge.NativeRustcVmX64.Code.Vm.NextLevel.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SampleQueries.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWSqueeze.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateGrind.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateQueryOpenings.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadCommitment.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalar.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateSampleChallenges.Names

namespace NativeRustcVmX64.Whir.Levels.NL

open NativeRustcX64 NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Vm.NextLevel

public section

variable [Host] {k : Nat}

set_option linter.concreteInstances false in
/-- Read the commitment and out-of-domain sample, grind for the queries, authenticate
and batch the opened rows, then update the claim and install the pending glue record. -/
theorem nextLevel_spec (hp : Placed code k)
    (her : ∀ a q rows, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EachRowOfNextLevel.entryLabel)
      (EachRowNextPre a q rows) (EachRowNextPost rows))
    (hgl : ∀ s p qs, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.GlueLevel.entryLabel)
      (GlueLevelPre s p qs) (GlueLevelPost s p qs))
    (hsqz : ∀ sp, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hgr : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateGrind.entryLabel) (GrindPre a s) (GrindPost a s))
    (hqo : ∀ a s Q, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateQueryOpenings.entryLabel) (QueryOpeningsPre a s Q)
      (QueryOpeningsPost a s Q))
    (hrc : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateReadCommitment.entryLabel) (ReadCommitmentPre a s)
      (ReadCommitmentPost a s))
    (hrs : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateReadScalar.entryLabel) (ReadScalarPre a s) (ReadScalarPost a s))
    (hsc : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel) (SampleChallengesPre a s)
      (SampleChallengesPost a s))
    (hsq : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SampleQueries.entryLabel) (SampleQueriesPre a s)
      (SampleQueriesPost a s)) :
    ∀ a s level w alphas, Spec (Kraken.Labels.label! entryLabel) (NextLevelPre a s level w alphas)
      (NextLevelPost a s level w alphas) := by
  intro a s level w alphas m0 hpre
  refine Eventually.bind (prefixNext hp hrc hsc hrs hgr hsq hsqz hpre) fun st h ↦ ?_
  rcases h with hg | ⟨hpc, ood, v, qs, lam, s', ht⟩
  · exact .done _ hg
  · exact finishNext hp hqo her hgl hpre hpc ht

end
end NativeRustcVmX64.Whir.Levels.NL

/--
info: 'NativeRustcVmX64.Whir.Levels.NL.nextLevel_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NativeRustcVmX64.Whir.Levels.NL.nextLevel_spec
