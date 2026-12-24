module

public import ProverX64V3Clmul.Ntt.Transform.ValPM
public import ProverX64V3Clmul.Ntt.Transform.Steps1

/-!
# `transform`'s side of `DeepInPlaceSpec`'s premises (b-nttdeep 641fc84f4b)

`DeepInPlaceSpec` takes `0 < num_ntts`, `deep_start ≤ log_d`, `SCRATCH`'s `@DTPOFF` (`ScratchDtpoff`),
`__cxa_thread_atexit_impl` linked (`CxaThreadAtexitLinked`), and in its invariant `SCRATCH`'s `tls_index`
(`TlsIndexAt`). `transform`'s precondition gives each, for its plan and arguments: `Pre.dp_numNtts_pos`,
`Pre.dp_deepStart_le`, `Pre.dp_dtpoff`, `Pre.dp_cxa`, and `Pre.dp_tlsIndexAt` at every memory with the
read-only bytes as at the entry (`Call.RoAt`, which the phase memory carries at every cut).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

section
variable [Kraken.Labels] {c : Call}

/-- The plan's `num_ntts` is nonzero. -/
theorem Pre.dp_numNtts_pos (h : Pre c) : 0 < c.plan.numNtts := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnl0, hnlN, -⟩ :=
    h.pre
  show 0 < c.a.numNtts
  omega

/-- The plan's `deep_start` is at most `log_d`. -/
theorem Pre.dp_deepStart_le (h : Pre c) : c.plan.deepStart ≤ c.plan.logD := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, hsN, -⟩ := h.pre
  exact ProverAsm.Model.Ntt.Plan.deepStart_le _ _ _ _ hsN

/-- `SCRATCH`'s `@DTPOFF` is the scratches' offset. -/
theorem Pre.dp_dtpoff (h : Pre c) : ScratchDtpoff c.sc.off := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, hDt, -⟩ := h.pre
  exact hDt

/-- `__cxa_thread_atexit_impl` is linked. -/
theorem Pre.dp_cxa (h : Pre c) : CxaThreadAtexitLinked := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, hCx, -⟩ := h.pre
  exact hCx

/-- **`SCRATCH`'s `tls_index` in memory** with the read-only bytes as at the entry. -/
theorem Pre.dp_tlsIndexAt (h : Pre c) {d : DataMem} (hro : c.RoAt d) :
    TlsIndexAt d (addrOf scratchTlsIndexLabel) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, hTI, -⟩ := h.pre
  have he : ∀ i < 16, d.get? (addrOf scratchTlsIndexLabel + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (addrOf scratchTlsIndexLabel + BitVec.ofNat 64 i) := fun i hi ↦
    hro _ ⟨(addrOf scratchTlsIndexLabel, 16), by simp [roRs, tlsIndexRegions], ProverAsm.Commit.X64.inRange_add _ hi⟩
  refine ⟨fun i hi ↦ by rw [he i hi]; exact hTI.1 i hi, hTI.2.1, hTI.2.2.of_agree fun i hi ↦ ?_⟩
  have := he (8 + i) (by omega)
  rwa [show addrOf scratchTlsIndexLabel + BitVec.ofNat 64 (8 + i) =
    addrOf scratchTlsIndexLabel + 8#64 + BitVec.ofNat 64 i by
      rw [BitVec.add_assoc, BitVec.ofNat_add]] at this

end

end

end ProverX64V3Clmul.Ntt.Transform
