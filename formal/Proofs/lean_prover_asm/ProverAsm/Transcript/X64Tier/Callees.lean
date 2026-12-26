module

public import ProverAsm.Transcript.X64Tier.Grind.DispatchProof
public import ProverAsm.Transcript.X64Tier.Grind.Spec
public import ProverAsm.Transcript.X64Tier.IntoProof
public import ProverAsm.Transcript.X64Tier.Duplex
public import ProverAsm.Transcript.X64Tier.GrindClaim
public import ProverAsm.Transcript.X64Tier.Observe
public import ProverAsm.Transcript.X64Tier.SampleVec.Run
public import ProverAsm.Keccak.X64.FirstNonce
public import ProverAsm.Runtime.X64.ReserveFs
public import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The transcript entries' callees from the runtime's contracts

The transcript entries' proofs take their callees' contracts as hypotheses: `grind_spec` (`GrindCallees`),
`intoProof_spec` (`ReserveSpec`, `FreeSpec`), `observe_spec` (`DuplexSpec`) and `sampleVec_spec` (`MallocSpec`,
`DuplexSpec`). Here each callee's contract comes from the end statements'
`RuntimeContracts rt S0 Sw tb cell off` and the placed code of the callees that the pinned prover
holds:

- `__tls_get_addr`, its PLT entry, the futex wake and `drain` at the budget `S`, by
  `RuntimeContracts.contracts` (`S0 ≤ S ≤ Sw`);
- `free` at `S` by `FreeSpec.up`;
- `do_reserve_and_handle` (`reserve_fs_spec`) from `malloc` and `realloc` at `S0`, with 80 bytes of
  stack for it and its `finish_grow` (`S0 + 80 ≤ S`);
- `duplex` (`duplex_spec`), `first_nonce` (`firstNonce_correct`) and the grind's closure
  (`grind_claim_spec`) from their placed code.

What stays a hypothesis: for `grind` two facts on the statics' and `IN_TASK`'s addresses (`grind_spec_of_runtime`);
the placement of each function's code on the host, as the `Theorems` records take `placed`, and the
stack bounds: `S0 + 80 ≤ S` where `do_reserve_and_handle` is called,
`S ≤ Sw` and `grindClaimStack ≤ S` for `grind`, and `sample_vec`'s frame above `S0` and above
`duplex`'s stack.
-/

namespace ProverAsm.Transcript.X64Tier.Callees

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

variable [Host] {rt : Runtime} {S0 Sw S : Nat} {tb cell : BitVec 64} {off : Nat}

/-- **`do_reserve_and_handle` of `fiat_shamir_prover` at the budget `S`**, from the allocator's
contracts at `S0` and 80 bytes more of stack. -/
theorem reserve_of_runtime {kr kf : Nat}
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hC : RuntimeContracts rt S0 Sw tb cell off) (hS0 : S0 + 80 ≤ S) : ReserveSpec rt S := by
  obtain ⟨⟨-, -, -, -, -, -, hM, -, hRe, -⟩, -⟩ := hC
  exact ProverAsm.Runtime.X64.ReserveFs.reserve_fs_spec hpr hpf hM hRe hS0

/-- **`grind`'s callees' contracts** from the runtime's and the placed callees. -/
theorem grindCallees_of_runtime {kd kn kc kr kf : Nat}
    (hpd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hpn : Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code kn)
    (hpc : Placed ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0.code kc)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hC : RuntimeContracts rt S0 Sw tb cell off) (hS0 : S0 + 80 ≤ S) (hSw : S ≤ Sw)
    (hcl : grindClaimStack ≤ S) : GrindCallees rt S tb cell off := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hW, hT, hP, -, -, -, -, hD, -⟩ :=
    hC.contracts (by omega : S0 ≤ S) hSw
  have hFN := ProverAsm.Keccak.X64.FirstNonce.firstNonce_correct hpn
  exact ⟨hcl, Duplex.duplex_spec hpd, hFN, GrindClaim.grind_claim_spec hpc hFN, hT, hP, hW, hD,
    reserve_of_runtime hpr hpf hC hS0⟩

/-- **`grind` meets its contract** on the placed code, under the runtime's contracts. Two hypotheses are facts of the placement that
`GrindPre` does not state: the statics that a dispatch uses are off the runtime's GOT slots (`StaticsGot`), and `IN_TASK` is none of the
words that only the threads' code reads. -/
theorem grind_spec_of_runtime {kg kd kn kc kr kf : Nat}
    (hpg : Placed ProverX64V3Clmul.Transcript.ProverStateGrind.code kg)
    (hpd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hpn : Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code kn)
    (hpc : Placed ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0.code kc)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hC : RuntimeContracts rt S0 Sw tb cell off) (hS0 : S0 + 80 ≤ S) (hSw : S ≤ Sw)
    (hcl : grindClaimStack ≤ S) (hA : Grind.StaticsGot) (hB : ¬ ThreadRo (tb + addrOf inTaskDtpoffLabel)) :
    GrindSpec rt S tb cell off := by
  have hc := hC.contracts (by omega : S0 ≤ S) hSw
  have hd : DrainSpecMachine rt S cell off := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hD, -⟩ := hc
    exact hD
  exact Grind.grind_spec hpg rt S tb cell off (grindCallees_of_runtime hpd hpn hpc hpr hpf hC hS0 hSw hcl)
    (Grind.dispatch_spec hpg hpc hpn hd hcl hc.1.1 hA hB)

/-- **`into_proof` meets its contract** on the placed code, under the runtime's contracts. -/
theorem intoProof_spec_of_runtime {ki kr kf : Nat}
    (hpi : Placed ProverX64V3Clmul.Transcript.ProverStateIntoProof.code ki)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hC : RuntimeContracts rt S0 Sw tb cell off) (hS0 : S0 + 80 ≤ S) : IntoProofSpec rt S := by
  have hR := reserve_of_runtime hpr hpf hC hS0
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, hF, -⟩, -⟩ := hC
  exact IntoProof.intoProof_spec hpi rt S hR (FreeSpec.up hF (by omega))

/-- **`observe` meets its contract** on the placed code: its one callee is `duplex`. -/
theorem observe_spec_placed {ko kd : Nat}
    (hpo : Placed ProverX64V3Clmul.Transcript.FiatShamirStateObserve.code ko)
    (hpd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd) : ObserveSpec :=
  Observe.observe_spec hpo (Duplex.duplex_spec hpd)

/-- **`sample_vec` meets its contract at a call site** (`SampleVec.CallSpec`) on the placed code, under
the runtime's contracts. -/
theorem sampleVec_spec_of_runtime {kv kd : Nat}
    (hpv : Placed ProverX64V3Clmul.Transcript.ProverStateSampleVec.code kv)
    (hpd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hC : RuntimeContracts rt S0 Sw tb cell off) (hS0 : S0 + SampleVec.frameSize ≤ S)
    (hSd : duplexStack + SampleVec.frameSize ≤ S) : SampleVec.CallSpec rt S := by
  obtain ⟨⟨-, -, -, -, -, -, hM, -⟩, -⟩ := hC
  exact SampleVec.sampleVec_spec hpv hM (Duplex.duplex_spec hpd) hS0 hSd

end

#guard_axioms reserve_of_runtime
#guard_axioms grindCallees_of_runtime
#guard_axioms grind_spec_of_runtime
#guard_axioms intoProof_spec_of_runtime
#guard_axioms observe_spec_placed
#guard_axioms sampleVec_spec_of_runtime

end ProverAsm.Transcript.X64Tier.Callees
