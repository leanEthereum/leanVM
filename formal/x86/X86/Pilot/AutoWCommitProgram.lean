module

public import X86.Auto.WCommitCall
public import X86.Pilot.WhirCommitPDTLProgram
public import X86.Code.Placed

/-!
# `stable_pcs::whir::commit` in the program (X86/Auto)

`Whir_commit_5f76cc46` by `Auto.WCommit.spec`: its contract as views (`PreV`/`PostV`, with `Amb`), from
`commit_words` by `whirCommitWordsCW` (`SOCS0.CWPost0`, the contract `stack_open::commit` asks, at `D = D' = 144`).
-/

namespace X86.Pilot

open X86 X86.Alloc X86.AllocModel

@[expose] public section

/-- **`whir::commit`**, its contract as views, given `commit_words`' (the retired `whirCommitWordsRg5`'s statement,
as in `whirCommitWordsCW`). -/
theorem whirCommitV [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (htop : Sd.TopOk)
    {SX : Nat} (hSX : 65824 ≤ SX ∧ AllocModel.stack + 18344 ≤ SX)
    (hz34 : (Labels.label WhirCommitWalks.t34L).toBitVec.toNat < 2 ^ 32)
    (hz30 : (Labels.label WhirCommitWalks.t30L).toBitVec.toNat < 2 ^ 32)
    (hz24 : (Labels.label WhirCommitWalks.t24L).toBitVec.toNat < 2 ^ 32)
    (hz26 : (Labels.label WhirCommitPDTWalks.t26L).toBitVec.toNat < 2 ^ 32)
    (hz27 : (Labels.label WhirCommitPDTWalks.t27L).toBitVec.toNat < 2 ^ 32)
    (hzL : (KeccakF.tbl NC24Walks.zL).toNat < 2 ^ 32) (hsz : 0 < AllocModel.size)
    (hbL : (Labels.label NttButterfly.tblL).toBitVec.toNat < 2 ^ 32)
    (hvL : (Labels.label WhirCommit.vtL).toBitVec.toNat < 2 ^ 32)
    (hWhirCommitWordsRg5 : ∀ (_ : Alloc.Libc) (_ : Sd.TopOk) {SX D D' : Nat} (_ : DispatchKit.DispatchSpecI D)
      (_ : DispatchAllocRg.ADispatchSpecRgI D') (_ : (Labels.label WhirCommitWalks.t34L).toBitVec.toNat < 2 ^ 32)
      (_ : (Labels.label WhirCommitWalks.t30L).toBitVec.toNat < 2 ^ 32)
      (_ : (Labels.label WhirCommitWalks.t24L).toBitVec.toNat < 2 ^ 32)
      (_ : (Labels.label WhirCommitPDTWalks.t26L).toBitVec.toNat < 2 ^ 32)
      (_ : (Labels.label WhirCommitPDTWalks.t27L).toBitVec.toNat < 2 ^ 32)
      (_ : (KeccakF.tbl NC24Walks.zL).toNat < 2 ^ 32) (_ : 0 < AllocModel.size)
      (_ : (Labels.label NttButterfly.tblL).toBitVec.toNat < 2 ^ 32)
      (_ : (Labels.label WhirCommit.vtL).toBitVec.toNat < 2 ^ 32) (_ : 296 ≤ SX)
      (_ : AllocModel.stack + 304 ≤ SX) (_ : D + 65680 ≤ SX) (_ : D' + AllocModel.stack + 18200 ≤ SX),
      Spec (Host.addrOf X86.Code.F.Whir_commit_words_41efdcb8.offset)
        (fun m => WhirCommit.Pre SX m ∧ Amb (1128 + SX) m)
        (WhirCommit.PostRg SX)) :
    Spec (Host.addrOf X86.Code.F.Whir_commit_5f76cc46.offset) (fun m => Auto.WCommit.PreV SX m ∧ Amb (1160 + SX) m)
      (Auto.WCommit.PostV SX) :=
  Auto.WCommit.spec (X86.Code.F.Whir_commit_5f76cc46.placed h) hlibc.fsKept
    (Spec.at_entry (X86.Code.F.Whir_commit_words_41efdcb8.placed h)
      X86.Code.F.Whir_commit_words_41efdcb8.entry_at
      (whirCommitWordsCW h hlibc htop (D := 144) (D' := 144) (by decide) (by decide) hz34 hz30 hz24 hz26 hz27 hzL
        hsz hbL hvL (by omega) (by omega) (by omega) (by omega) hWhirCommitWordsRg5))
    (by omega)

end

end X86.Pilot
