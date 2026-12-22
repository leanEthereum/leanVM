module

public import NativeRustcVmX64.Sumcheck.QueryOpenings.Check

/-!
# `TState::query_openings` on x86-64

The entry checks the root, then the body sorts the positions, reads the rows from the
back, hashes the leaves, climbs the Merkle levels, and checks the resulting digests.
The row and climb phases can also return early with failure.
-/

namespace NativeRustcVmX64.Sumcheck.QueryOpenings

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeVm.Model NativeRustcVm.Transcript

public section

variable [Host] {k : Nat}

/-- `TState::query_openings` meets its contract given those of its three callees. -/
theorem queryOpenings_spec (hp : Placed code k)
    (hins : ∀ ps, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TranscriptInsD.entryLabel)
      (InsDPre ps) (InsDPost ps))
    (hleaf : ∀ a q rows, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings.entryLabel)
      (Keccak256WordsLeafPre a q rows) (Keccak256WordsLeafPost rows))
    (hcl : ∀ a s ns, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateClimbLevel.entryLabel)
      (ClimbLevelPre a s ns) (ClimbLevelPost a s ns))
    (a : NativeRustcVm.Region) (s : TState) (Q : Array UInt64) :
    Spec (Kraken.Labels.label! entryLabel) (QueryOpeningsPre a s Q) (QueryOpeningsPost a s Q) := by
  intro m0 hpre
  unfold entryLabel
  rw [hp.label entry_at]
  refine entry_spec hp hpre fun root st hok hE hpc ↦ ?_
  refine Eventually.bind (pos_spec hp hpre hins hE hpc) fun st₁ ⟨hpc₁, h₁⟩ ↦ ?_
  refine Eventually.bind (rows_spec hp hpre hok hpc₁ h₁) fun st₂ h₂ ↦ ?_
  rcases h₂ with hdone | ⟨hrows, hpc₂⟩
  · exact .done _ hdone
  refine Eventually.bind (leaves_spec hp hpre hleaf hok hrows hpc₂) fun st₃ ⟨hpc₃, h₃⟩ ↦ ?_
  refine Eventually.bind (climb_spec hp hpre hcl hok hpc₃ h₃) fun st₄ h₄ ↦ ?_
  rcases h₄ with hdone | ⟨hpc₄, h₄⟩
  · exact .done _ hdone
  exact check_spec hp hpre hok hpc₄ h₄

end

end NativeRustcVmX64.Sumcheck.QueryOpenings
