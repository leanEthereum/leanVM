module

public import NativeVm.Entry

/-! # The caller's memory on the successful entry-check path -/

public section

namespace NativeVm.Entry

open NativeRustcVm (Apart)
open NativeVm.Transcript (Fits Disj)

/-- `native_vm::WORK_WORDS`, as the Rust computes it (`size_of::<Work>().div_ceil(8)`). -/
theorem workWords_val : workWords = 100196 := rfl

theorem EntryPre.checked {mem : Mem 64} {ctx : UInt64} {a : Areas} {bytes : List UInt8}
    {words : List UInt64} {pub : Vector UInt64 4} (h : EntryPre mem ctx a bytes words pub)
    (hc : CountsOk a bytes.length words.length) (ha : AreasOk a bytes.length) :
    CheckedEntryPre mem ctx a bytes words pub := by
  obtain ⟨hL, hn, hw⟩ := hc
  have hwpos : 0 < a.workCount.toNat := by
    have : 0 < workWords := by rw [workWords_val]; omega
    omega
  refine ⟨h.toContextAt, ⟨a.workCount, h.workCount, hw⟩, h.proofBytes, h.programWords,
    (fun k hk ↦ h.workSome k (by omega)), hL, hn, ha, h.fitProof, h.fitProgram, ?_,
    h.disjCtxProof, h.disjCtxProgram, ?_, ?_, ?_⟩
  all_goals
    try intro hpos
    have hfw := h.fitWork
    have hcw := h.disjCtxWork hwpos
    have hpw := fun hp ↦ h.disjProofWork hp hwpos
    have hgw := fun hp ↦ h.disjProgramWork hp hwpos
    unfold Fits Disj Apart at *
    omega

end NativeVm.Entry
