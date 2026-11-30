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

/-- `whirCommitWordsPDT3` with `PostRg`. -/
theorem whirCommitWordsRg3 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (htop : Sd.TopOk) {SX D : Nat} (hdisp : DispatchKit.DispatchSpec D)
    (hz34 : (Labels.label WhirCommitWalks.t34L).toBitVec.toNat < 2 ^ 32)
    (hz30 : (Labels.label WhirCommitWalks.t30L).toBitVec.toNat < 2 ^ 32)
    (hz24 : (Labels.label WhirCommitWalks.t24L).toBitVec.toNat < 2 ^ 32)
    (hzL : (KeccakF.tbl NC24Walks.zL).toNat < 2 ^ 32)
    (hSX : 296 ≤ SX) (hS : AllocModel.stack + 304 ≤ SX) (hD : D + 65680 ≤ SX)
    (hj : WhirCommit.TopJ SX X86.Code.F.Whir_commit_words.offset)
    (hb : WhirCommit.BlkOk SX X86.Code.F.Whir_commit_words.offset) :
    Spec (Host.addrOf X86.Code.F.Whir_commit_words.offset) (WhirCommit.Pre SX) (WhirCommit.PostRg SX) :=
  whirCommitWordsPDTRg2 h hlibc htop hdisp hz34 hz30 hz24 hzL hSX hS hD (WhirCommit.topOk_of h hlibc hSX hS hj) hb

/-- `whirCommitWordsPDT4` with `PostRg`. -/
theorem whirCommitWordsRg4 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (htop : Sd.TopOk) {SX D D' : Nat} (hdisp : DispatchKit.DispatchSpec D)
    (hadisp : DispatchAllocRg.ADispatchSpecRg D')
    (hz34 : (Labels.label WhirCommitWalks.t34L).toBitVec.toNat < 2 ^ 32)
    (hz30 : (Labels.label WhirCommitWalks.t30L).toBitVec.toNat < 2 ^ 32)
    (hz24 : (Labels.label WhirCommitWalks.t24L).toBitVec.toNat < 2 ^ 32)
    (hz26 : (Labels.label WhirCommitPDTWalks.t26L).toBitVec.toNat < 2 ^ 32)
    (hzL : (KeccakF.tbl NC24Walks.zL).toNat < 2 ^ 32) (hbf : WhirCommit.BflyOk SX)
    (hl : ∀ m, WhirCommit.Pre SX m → 0 < (WhirCommit.argsOf m).lir)
    (hSX : 296 ≤ SX) (hS : AllocModel.stack + 304 ≤ SX) (hD : D + 65680 ≤ SX)
    (hD' : D' + AllocModel.stack + 280 ≤ SX)
    (hb : WhirCommit.BlkOk SX X86.Code.F.Whir_commit_words.offset) :
    Spec (Host.addrOf X86.Code.F.Whir_commit_words.offset) (WhirCommit.Pre SX) (WhirCommit.PostRg SX) :=
  whirCommitWordsRg3 h hlibc htop hdisp hz34 hz30 hz24 hzL hSX hS hD
    (WhirCommit.topJ (X86.Code.F.Whir_commit_words.placed h) hadisp
      (Spec.at_entry (X86.Code.F.New_call_26.placed h) X86.Code.F.New_call_26.entry_at (newCall26Rg h hlibc))
      hz26 hbf hSX hD' hl) hb

/-- **`stable_pcs::whir::commit_words` with the registry and `RegInv` kept**: `whirCommitWordsPDT5` with `PostRg`,
every step proved. -/
theorem whirCommitWordsRg5 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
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
    (hD' : D' + AllocModel.stack + 18200 ≤ SX) :
    Spec (Host.addrOf X86.Code.F.Whir_commit_words.offset) (WhirCommit.Pre SX) (WhirCommit.PostRg SX) :=
  whirCommitWordsRg4 h hlibc htop hdisp hadisp hz34 hz30 hz24 hz26 hzL (WhirCommit.bflyOk_of hsz hbL)
    (fun _ hm => hm.lir1) hSX hS hD (by omega)
    (WhirCommit.blkOk_of h hlibc htop hadisp hz27 hsz hbL hvL hSX hS hD')

/-- `whirCommitWordsRg5` as `stack_open::commit` assumes it (`SOCS0.CWPost0`). -/
theorem whirCommitWordsCW [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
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
    (hD' : D' + AllocModel.stack + 18200 ≤ SX) :
    Spec (Host.addrOf X86.Code.F.Whir_commit_words.offset) (WhirCommit.Pre SX) (SOCS0.CWPost0 SX) :=
  whirCommitWordsRg5 h hlibc htop hdisp hadisp hz34 hz30 hz24 hz26 hz27 hzL hsz hbL hvL hSX hS hD hD'

end

end X86.Pilot
