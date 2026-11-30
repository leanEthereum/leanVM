module

public import X86.Pilot.Program
public import X86.Pilot.SOCS0Step
public import X86.Pilot.SOCS35
public import X86.Pilot.SOCRest
public import X86.Pilot.SweepRPProgram
public import X86.Pilot.SweepGF2Program
public import X86.Pilot.SweepNProgram
public import X86.Code.F.Sample_vec
public import X86.Code.F.Multilinear_eq_sums
public import X86.Code.F.Add_scalar
public import X86.Code.F.Rustc_rust_alloc
public import X86.Code.F.Sample
public import X86.Code.F.Stack_open_commit
public import X86.Code.F.Whir_commit_words
public import X86.Code.Placed

/-!
# `stack_open::commit` in the program

`Stack_open_commit` by `SOCCuts.spec_of`, every step proved: its entry to `commit_words`' return (`SOCS0.s0`), on to
`hash_to_scalars`' (`SOCS35.s35`), `add_scalars`' (`SOCS48.s48`), `grind`'s (`SOCS52.s52`), then `sample_vec`,
`eq_sums`, `add_scalar`, the sums' `free` and the return (`SOCCuts.rest55`). Discharged by program theorems:
`hash_to_scalars`, `grind` (`proverGrindN'`, given `dispatch`'s contract and the pool task's label below `2 ^ 32`),
`sample_vec` with `self`'s first word zero after a sample (`sampleVecZ`, here), `add_scalar` (`proverAddScalar`),
libc's `free`. Hypotheses: `commit_words`' contract with the registry and its invariant `Alloc.RegInv` kept
(`SOCS0.CWPost0`, the program's `whirCommitWordsCW` given the pool tasks'), `add_scalars`' with `RegInv` kept
(`SOCS48.ASPost`; `grind` needs `Reg0`, from `RegInv`, at its entry), `eq_sums`' (`LeafBalanceCallees.EqSums`).
-/

namespace X86.Pilot

@[expose] public section

/-- `ProverState::sample_vec` with `self`'s first word zero after a sample: its contract at its address in the
program, `sample`'s and `__rust_alloc`'s (nonnull) discharged. -/
theorem sampleVecZ [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Sample_vec.offset) SampleVec.Pre SVz.PostZ :=
  SVz.specZ (X86.Code.F.Sample_vec.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (rustAllocNN h hlibc))
    (Spec.at_entry (X86.Code.F.Sample.placed h) X86.Code.F.Sample.entry_at (sample h))

/-- **`stable_pcs::stack_open::commit`**: its contract at its address in the program, for `K` bytes of stack below its
frame (`KG` of them for `grind`, `D` for `dispatch`, `KE` for `eq_sums`), given `dispatch`'s contract, the pool
task's label below `2 ^ 32`, `commit_words`' and `add_scalars`' contracts keeping `RegInv` and `eq_sums`' contract. -/
theorem stackOpenCommit [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {K SX KG D : Nat} (hK : SX + 1128 ≤ K) (hKG : KG + 16 ≤ K) (hD : D + 3696 ≤ KG)
    (hd : DispatchKit.DispatchSpec D) (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (hcw : Spec (Host.addrOf X86.Code.F.Whir_commit_words.offset) (WhirCommit.Pre SX) (SOCS0.CWPost0 SX))
    (has : Spec (Host.addrOf X86.Code.F.Add_scalars.offset) AddScalars.Pre SOCS48.ASPost)
    {KE : Nat} (hKE : KE ≤ K + 16)
    (hes : Spec (Host.addrOf X86.Code.F.Multilinear_eq_sums.offset) (LeafBalanceCallees.EqSums.Pre KE)
      (LeafBalanceCallees.EqSums.Post KE)) :
    Spec (Host.addrOf X86.Code.F.Stack_open_commit.offset) (SOCModel.Pre K) (SOCModel.Post K) :=
  SOCCuts.spec_of (((SOCCuts.rest55 (X86.Code.F.Stack_open_commit.placed h) (by omega) hKE
    (Spec.at_entry (X86.Code.F.Sample_vec.placed h) X86.Code.F.Sample_vec.entry_at (sampleVecZ h hlibc))
    (Spec.at_entry (X86.Code.F.Multilinear_eq_sums.placed h) X86.Code.F.Multilinear_eq_sums.entry_at hes)
    (Spec.at_entry (X86.Code.F.Add_scalar.placed h) X86.Code.F.Add_scalar.entry_at (proverAddScalar h hlibc))
    hlibc.free).rest (SOCS48.s48 (X86.Code.F.Stack_open_commit.placed h) (by omega)
    (Spec.at_entry (X86.Code.F.Add_scalars.placed h) X86.Code.F.Add_scalars.entry_at has))
    (SOCS52.s52 (X86.Code.F.Stack_open_commit.placed h) hKG hD
      (Spec.at_entry (X86.Code.F.Grind.placed h) X86.Code.F.Grind.entry_at (proverGrindN' h hlibc hd hz)))).steps
    (SOCS0.s0 (X86.Code.F.Stack_open_commit.placed h) hK
      (Spec.at_entry (X86.Code.F.Whir_commit_words.placed h) X86.Code.F.Whir_commit_words.entry_at hcw))
    (SOCS35.s35 (X86.Code.F.Stack_open_commit.placed h) hK
      (Spec.at_entry (X86.Code.F.Merkle_hash_to_scalars.placed h) X86.Code.F.Merkle_hash_to_scalars.entry_at
        (hashToScalars h))))

end

end X86.Pilot
