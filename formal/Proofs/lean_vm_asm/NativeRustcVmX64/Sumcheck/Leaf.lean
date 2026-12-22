module

public import NativeRustcVmX64.Sumcheck.Leaf.Whole

/-! The x86-64 hash of a query opening's leaf. -/

namespace NativeRustcVmX64.Sumcheck.Leaf

open NativeRustcX64 NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model LeanVM.Semantics

public section

variable [Host] {c0 : Nat}

/-- `keccak256_words` at the query-opening call site meets its leaf-hash contract. -/
theorem keccak256WordsLeaf_spec (hp : Placed code c0)
    (hms : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hkf : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    (a : NativeRustcVm.Region) (q : BitVec 64) (rows : RowsW) :
    Spec (Kraken.Labels.label! entryLabel) (Keccak256WordsLeafPre a q rows) (Keccak256WordsLeafPost rows) := by
  intro m0 h
  obtain ⟨P, g⟩ := geo h
  refine (dimensions hp g hms).bind fun st ⟨hpc, hd⟩ ↦ ?_
  by_cases hn : nbk rows = 0
  · simp only [hn, ↓reduceIte] at hpc
    exact (shortPath hp g hpc hd hn).bind fun _ ⟨hpc', h'⟩ ↦ tail28 hp g hkf hpc' h'
  · simp only [hn, ↓reduceIte] at hpc
    exact (fullPath hp g hkf hpc hd hn).bind fun _ ⟨hpc', h'⟩ ↦ tail28 hp g hkf hpc' h'

end
end NativeRustcVmX64.Sumcheck.Leaf
