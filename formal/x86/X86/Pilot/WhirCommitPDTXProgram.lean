module

public import X86.Pilot.WhirCommitPDTTop
public import X86.Pilot.WhirCommitPDTXA2
public import X86.Pilot.WhirCommitPDTXD
public import X86.Pilot.WhirCommitPDTXE
public import X86.Pilot.WhirCommitPDTXF
public import X86.Pilot.WhirCommitPDTXH3
public import X86.Pilot.WhirCommitPDTXImg
public import X86.Code.F.New_call_27
public import X86.Pilot.NC27RgProgram

/-!
# `commit_words`' blocks in the program

`WhirCommit.blkOk_of`: `BlkOk` at `commit_words`' address from its steps (`blk_of`), `__rust_alloc`, `free`, `malloc`
and `New_call_27` keeping `RegInv` (`newCall27KRg`) discharged. `whirCommitWordsPDT5`: `commit_words`' contract
with no step hypothesis left; `butterfly`'s table and `done`'s vtable from the image (`bflyOk_of`, `vtOk_of`).
-/

namespace X86.Pilot

open X86 X86.Alloc X86.AllocModel

@[expose] public section

/-- **`transform`'s blocks to the tree's loop in the program.** -/
theorem WhirCommit.blkOk_of [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (htop : Sd.TopOk) {SX D : Nat} (hadisp : DispatchAllocRg.ADispatchSpecRg D)
    (hz27 : (Labels.label WhirCommitPDTWalks.t27L).toBitVec.toNat < 2 ^ 32) (hsz : 0 < AllocModel.size)
    (hbL : (Labels.label NttButterfly.tblL).toBitVec.toNat < 2 ^ 32)
    (hvL : (Labels.label WhirCommit.vtL).toBitVec.toNat < 2 ^ 32) (hSX : 296 ≤ SX) (hS : AllocModel.stack + 304 ≤ SX)
    (hD : D + AllocModel.stack + 18200 ≤ SX) :
    WhirCommit.BlkOk SX X86.Code.F.Whir_commit_words.offset :=
  have hp := X86.Code.F.Whir_commit_words.placed h
  have hra := Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
    (rustAllocNN h hlibc)
  WhirCommit.blk_of (WhirCommit.xA hp hSX) (WhirCommit.xB hp hra hSX hS) (WhirCommit.xC hp hSX)
    (WhirCommit.xD hp hSX)
    (WhirCommit.xE hp hadisp (fun R => Spec.at_entry (X86.Code.F.New_call_27.placed h)
      X86.Code.F.New_call_27.entry_at (newCall27KRg h hlibc R)) hz27
      (WhirCommit.bflyOk_of hsz hbL)
      (WhirCommit.vtOk_of hsz hvL) htop hSX hD fun _ hm => hm.lir1)
    (WhirCommit.xF hp hlibc.free hSX hS) (WhirCommit.xG hp hlibc.free hSX hS)
    (WhirCommit.xH hp hlibc.mallocOk htop hSX hS)

/-- `stable_pcs::whir::commit_words`: its contract at its address in the program, every step proved, given the
allocator's top bound (live blocks end below `2^64`) and a nonempty registry, `dispatch`'s contracts, and the tasks'
labels and the tables' (`hash_many`'s zero state, `butterfly`'s table, `done`'s vtable) below `2^32`. -/
theorem whirCommitWordsPDT5 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (htop : Sd.TopOk) {SX D D' : Nat} (hdisp : DispatchKit.DispatchSpec D)
    (hadisp : DispatchAllocRg.ADispatchSpecRg D')
    (hz34 : (Labels.label WhirCommitWalks.t34L).toBitVec.toNat < 2 ^ 32)
    (hz30 : (Labels.label WhirCommitWalks.t30L).toBitVec.toNat < 2 ^ 32)
    (hz24 : (Labels.label WhirCommitWalks.t24L).toBitVec.toNat < 2 ^ 32)
    (hz26 : (Labels.label WhirCommitPDTWalks.t26L).toBitVec.toNat < 2 ^ 32)
    (hz27 : (Labels.label WhirCommitPDTWalks.t27L).toBitVec.toNat < 2 ^ 32)
    (hzL : (KeccakF.tbl NC24Walks.zL).toNat < 2 ^ 32) (hsz : 0 < AllocModel.size)
    (hbL : (Labels.label NttButterfly.tblL).toBitVec.toNat < 2 ^ 32)
    (hvL : (Labels.label WhirCommit.vtL).toBitVec.toNat < 2 ^ 32) (hSX : 296 ≤ SX) (hS : AllocModel.stack + 304 ≤ SX)
    (hD : D + 65680 ≤ SX)
    (hD' : D' + AllocModel.stack + 18200 ≤ SX) :
    Spec (Host.addrOf X86.Code.F.Whir_commit_words.offset) (WhirCommit.Pre SX) (WhirCommit.Post SX) :=
  whirCommitWordsPDT4 h hlibc htop hdisp hadisp hz34 hz30 hz24 hz26 hzL (WhirCommit.bflyOk_of hsz hbL)
    (fun _ hm => hm.lir1) hSX hS hD (by omega)
    (WhirCommit.blkOk_of h hlibc htop hadisp hz27 hsz hbL hvL hSX hS hD')

end

end X86.Pilot
