module

public import X86.Pilot.Program
public import X86.Pilot.SOCS0Step
public import X86.Pilot.SOCS35
public import X86.Pilot.SOCRest
public import X86.Pilot.SweepRPProgram
public import X86.Pilot.SweepGF2Program
public import X86.Code.F.Stack_open_commit
public import X86.Code.F.Whir_commit_words
public import X86.Code.Placed

/-!
# `stack_open::commit` in the program

`Stack_open_commit` by `SOCCuts.spec_of`: its entry to `commit_words`' return (`SOCS0.s0`), on to `hash_to_scalars`'
return (`SOCS35.s35`), to `add_scalars`' return (`SOCS48.s48`) and to `grind`'s return (`SOCS52.s52`) proved,
`hash_to_scalars` and `grind` (`proverGrindN'`, given `dispatch`'s contract and the pool task's label below `2 ^ 32`)
discharged by their program theorems. Hypotheses: `commit_words`' contract with the registry kept and `Reg0` kept
(`SOCS0.CWPost0`; the program's `whirCommitWordsPDTL` gives `CWPost`, not `Reg0`), `add_scalars`' with `Reg0` kept
(`SOCS48.ASPost`; `grind` needs `Reg0` at its entry), and the steps after `grind`'s return (`SOCCuts.Rest55`).
-/

namespace X86.Pilot

@[expose] public section

/-- **`stable_pcs::stack_open::commit`**: its contract at its address in the program, for `K` bytes of stack below its
frame (`KG` of them for `grind`, `D` for `dispatch`), given `dispatch`'s contract, the pool task's label below
`2 ^ 32`, `commit_words`' and `add_scalars`' contracts keeping `Reg0` and the steps after `grind`'s return. -/
theorem stackOpenCommit [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {K SX KG D : Nat} (hK : SX + 1128 ≤ K) (hKG : KG + 16 ≤ K) (hD : D + 3696 ≤ KG)
    (hd : DispatchKit.DispatchSpec D) (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (hcw : Spec (Host.addrOf X86.Code.F.Whir_commit_words.offset) (WhirCommit.Pre SX) (SOCS0.CWPost0 SX))
    (has : Spec (Host.addrOf X86.Code.F.Add_scalars.offset) AddScalars.Pre SOCS48.ASPost)
    (hrest : SOCCuts.Rest55 K X86.Code.F.Stack_open_commit.offset) :
    Spec (Host.addrOf X86.Code.F.Stack_open_commit.offset) (SOCModel.Pre K) (SOCModel.Post K) :=
  SOCCuts.spec_of ((hrest.rest (SOCS48.s48 (X86.Code.F.Stack_open_commit.placed h) (by omega)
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
