module

public import X86.Pilot.WhirCommitPDTXProgram
public import X86.Pilot.SOCS0Post

/-!
# `commit_words` in the program with the registry and its invariant kept

`whirCommitWordsRg3` to `whirCommitWordsRg5`: `whirCommitWordsPDT3` to `whirCommitWordsPDT5` with `PostRg` (the
registry's entries at the entry's data bytes and `Alloc.RegInv` kept), through `whirCommitWordsPDTRg2`, the pool tasks
by `newCall26Rg` and `newCall27KRg`. `whirCommitWordsCW`: the same as `stack_open::commit` states it
(`SOCS0.CWPost0`, which is `PostRg`).
-/

namespace X86.Pilot

open X86 X86.Alloc X86.AllocModel

@[expose] public section

/-- `whirCommitWordsRg5` as `stack_open::commit` assumes it (`SOCS0.CWPost0`). -/
theorem whirCommitWordsCW [XHost] [AllocModel] (_h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (htop : Sd.TopOk) {SX D D' : Nat} (hdisp : DispatchKit.DispatchSpec D)
    (hadisp : DispatchAllocRg.ADispatchSpecRg D')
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
    (hWhirCommitWordsRg5 : ∀ (_ : Alloc.Libc) (_ : Sd.TopOk) {SX D D' : Nat} (_ : DispatchKit.DispatchSpec D) (_ : DispatchAllocRg.ADispatchSpecRg D') (_ : (Labels.label WhirCommitWalks.t34L).toBitVec.toNat < 2 ^ 32) (_ : (Labels.label WhirCommitWalks.t30L).toBitVec.toNat < 2 ^ 32) (_ : (Labels.label WhirCommitWalks.t24L).toBitVec.toNat < 2 ^ 32) (_ : (Labels.label WhirCommitPDTWalks.t26L).toBitVec.toNat < 2 ^ 32) (_ : (Labels.label WhirCommitPDTWalks.t27L).toBitVec.toNat < 2 ^ 32) (_ : (KeccakF.tbl NC24Walks.zL).toNat < 2 ^ 32) (_ : 0 < AllocModel.size) (_ : (Labels.label NttButterfly.tblL).toBitVec.toNat < 2 ^ 32) (_ : (Labels.label WhirCommit.vtL).toBitVec.toNat < 2 ^ 32) (_ : 296 ≤ SX) (_ : AllocModel.stack + 304 ≤ SX) (_ : D + 65680 ≤ SX) (_ : D' + AllocModel.stack + 18200 ≤ SX), Spec (Host.addrOf X86.Code.F.Whir_commit_words_41efdcb8.offset) (WhirCommit.Pre SX) (WhirCommit.PostRg SX)) :
    Spec (Host.addrOf X86.Code.F.Whir_commit_words_41efdcb8.offset) (WhirCommit.Pre SX) (SOCS0.CWPost0 SX) :=
  hWhirCommitWordsRg5 hlibc htop hdisp hadisp hz34 hz30 hz24 hz26 hz27 hzL hsz hbL hvL hSX hS hD hD'

end

end X86.Pilot
