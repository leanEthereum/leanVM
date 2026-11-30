module

public import X86.Pilot.WhirCommitPDTXProgram
public import X86.Pilot.SOCS0Post
public import X86.Pilot.PoolInlineRg

/-!
# `commit_words` in the program with the registry and its invariant kept

`whirCommitWordsCW`: `commit_words`' contract with `PostRg` (the registry's entries at the entry's data bytes and
`Alloc.RegInv` kept) as `stack_open::commit` states it (`SOCS0.CWPost0`, which is `PostRg`), from `WhirCommit.Pre`
with the single-thread ambient state (`Amb`: `commit_words` calls `dispatch`). Its proof (`whirCommitWordsRg5`) was
retired with the switch to the verification-stabilized binary: the contract is the hypothesis `hWhirCommitWordsRg5`,
given `dispatch`'s single-thread contracts, which are discharged (`DispatchKit.dispatchSpecI_of`,
`DispatchAllocRg.adispatchSpecRgI_of`, for `144 ≤ D, D'`).
-/

namespace X86.Pilot

open X86 X86.Alloc X86.AllocModel

@[expose] public section

/-- `commit_words`' contract as `stack_open::commit` assumes it (`SOCS0.CWPost0`), given the retired
`whirCommitWordsRg5`'s statement over the precondition with `Amb`. -/
theorem whirCommitWordsCW [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (htop : Sd.TopOk) {SX D D' : Nat} (hD0 : 144 ≤ D) (hD0' : 144 ≤ D')
    (hz34 : (Labels.label WhirCommitWalks.t34L).toBitVec.toNat < 2 ^ 32)
    (hz30 : (Labels.label WhirCommitWalks.t30L).toBitVec.toNat < 2 ^ 32)
    (hz24 : (Labels.label WhirCommitWalks.t24L).toBitVec.toNat < 2 ^ 32)
    (hz26 : (Labels.label WhirCommitPDTWalks.t26L).toBitVec.toNat < 2 ^ 32)
    (hz27 : (Labels.label WhirCommitPDTWalks.t27L).toBitVec.toNat < 2 ^ 32)
    (hzL : (KeccakF.tbl NC24Walks.zL).toNat < 2 ^ 32) (hsz : 0 < AllocModel.size)
    (hbL : (Labels.label NttButterfly.tblL).toBitVec.toNat < 2 ^ 32)
    (hvL : (Labels.label WhirCommit.vtL).toBitVec.toNat < 2 ^ 32) (hSX : 296 ≤ SX)
    (hS : AllocModel.stack + 304 ≤ SX) (hD : D + 65680 ≤ SX)
    (hD' : D' + AllocModel.stack + 18200 ≤ SX)
    (hWhirCommitWordsRg5 : ∀ (_ : Alloc.Libc) (_ : Sd.TopOk) {SX D D' : Nat} (_ : DispatchKit.DispatchSpecI D)
      (_ : DispatchAllocRg.ADispatchSpecRgI D') (_ : (Labels.label WhirCommitWalks.t34L).toBitVec.toNat < 2 ^ 32)
      (_ : (Labels.label WhirCommitWalks.t30L).toBitVec.toNat < 2 ^ 32)
      (_ : (Labels.label WhirCommitWalks.t24L).toBitVec.toNat < 2 ^ 32)
      (_ : (Labels.label WhirCommitPDTWalks.t26L).toBitVec.toNat < 2 ^ 32)
      (_ : (Labels.label WhirCommitPDTWalks.t27L).toBitVec.toNat < 2 ^ 32)
      (_ : (KeccakF.tbl NC24Walks.zL).toNat < 2 ^ 32) (_ : 0 < AllocModel.size)
      (_ : (Labels.label NttButterfly.tblL).toBitVec.toNat < 2 ^ 32)
      (_ : (Labels.label WhirCommit.vtL).toBitVec.toNat < 2 ^ 32) (_ : 296 ≤ SX) (_ : AllocModel.stack + 304 ≤ SX)
      (_ : D + 65680 ≤ SX)
      (_ : D' + AllocModel.stack + 18200 ≤ SX),
      Spec (Host.addrOf X86.Code.F.Whir_commit_words_41efdcb8.offset)
        (fun m => WhirCommit.Pre SX m ∧ Amb (1128 + SX) m)
        (WhirCommit.PostRg SX)) :
    Spec (Host.addrOf X86.Code.F.Whir_commit_words_41efdcb8.offset) (fun m => WhirCommit.Pre SX m ∧ Amb (1128 + SX) m)
      (SOCS0.CWPost0 SX) :=
  hWhirCommitWordsRg5 hlibc htop (DispatchKit.dispatchSpecI_of h hlibc hD0)
    (DispatchAllocRg.adispatchSpecRgI_of h hlibc hD0') hz34 hz30 hz24 hz26 hz27 hzL hsz hbL hvL hSX hS hD hD'

end

end X86.Pilot
