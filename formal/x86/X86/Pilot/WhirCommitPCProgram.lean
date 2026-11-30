module

public import X86.Pilot.SweepWCProgram
public import X86.Pilot.WhirCommitPCD
public import X86.Code.F.Inv

/-!
# `commit_words`' outer twiddle loop in the program

`WhirCommit.PCOk` at `commit_words`' address, `F64::inv` discharged (`whirCommitPC`), and the contract with that
step proved (`whirCommitWordsPC`: `PBOk` and `PDOk` remain hypotheses).
-/

namespace X86.Pilot

@[expose] public section

/-- A step of `AdditiveNttF64::standard`'s outer loop inside `commit_words`, in the program. -/
theorem whirCommitPC [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {SX : Nat} (hSX : 296 ≤ SX) :
    WhirCommit.PCOk SX X86.Code.F.Whir_commit_words.offset :=
  WhirCommit.pcOk (X86.Code.F.Whir_commit_words.placed h)
    (Spec.at_entry (X86.Code.F.Inv.placed h) X86.Code.F.Inv.entry_at (f64Inv h)) hSX

/-- `stable_pcs::whir::commit_words`: its contract at its address in the program, the twiddles' outer loop proved,
`PBOk` and `PDOk` as hypotheses. -/
theorem whirCommitWordsPC [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {SX : Nat} (hSX : 296 ≤ SX)
    (hb : WhirCommit.PBOk SX X86.Code.F.Whir_commit_words.offset)
    (hd : WhirCommit.PDOk SX X86.Code.F.Whir_commit_words.offset) :
    Spec (Host.addrOf X86.Code.F.Whir_commit_words.offset) (WhirCommit.Pre SX) (WhirCommit.Post SX) :=
  whirCommitWords h hSX hb (whirCommitPC h hSX) hd

end

end X86.Pilot
