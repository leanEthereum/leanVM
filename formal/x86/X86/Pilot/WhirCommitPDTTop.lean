module

public import X86.Pilot.WhirCommitPDTProgram2
public import X86.Pilot.WhirCommitPDTA2
public import X86.Pilot.WhirCommitPDTB2
public import X86.Pilot.WhirCommitPDTC
public import X86.Pilot.WhirCommitPDTD
public import X86.Pilot.WhirCommitPDTE
public import X86.Pilot.WhirCommitPDTF
public import X86.Pilot.WhirCommitPDTG
public import X86.Pilot.WhirCommitPDTH
public import X86.Pilot.WhirCommitPDTI
public import X86.Pilot.WhirCommitPDTK
public import X86.Code.F.Rustc_rust_alloc
public import X86.Pilot.WhirCommitPDTJ
public import X86.Pilot.SweepNC26Program
public import X86.Pilot.NC26RgProgram

/-!
# `commit_words`' `top_layers` in the program

`WhirCommit.topOk_of`: `TopOk` at `commit_words`' address from its steps, `__rust_alloc` and `free` discharged, the
dispatch of `New_call_26` (`TopJ`) left. `whirCommitWordsPDT3`: `whirCommitWordsPDT2` with `TopJ` in place of `TopOk`.
`whirCommitWordsPDT4`: `TopJ` discharged (`topJ`, `newCall26Rg`), the blocks to the tree's loop (`BlkOk`) left.
-/

namespace X86.Pilot

open X86 X86.Alloc X86.AllocModel

@[expose] public section

/-- **`top_layers` in the program** but `New_call_26`'s dispatch. -/
theorem WhirCommit.topOk_of [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {SX : Nat}
    (hSX : 296 ≤ SX) (hS : AllocModel.stack + 304 ≤ SX)
    (hj : WhirCommit.TopJ SX X86.Code.F.Whir_commit_words.offset) :
    WhirCommit.TopOk SX X86.Code.F.Whir_commit_words.offset :=
  have hp := X86.Code.F.Whir_commit_words.placed h
  have hra := Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
    (rustAllocNN h hlibc)
  WhirCommit.top_of (WhirCommit.topA hp hra hSX hS) (WhirCommit.topB hp hSX) (WhirCommit.topC hp hra hSX hS)
    (WhirCommit.topD hp hSX) (WhirCommit.topE hp hSX) (WhirCommit.topF hp hSX) (WhirCommit.topG hp hSX)
    (WhirCommit.topH hp hlibc.free hSX hS) (WhirCommit.topI hp hSX) hj (WhirCommit.topK hp hlibc.free hSX hS)

/-- `stable_pcs::whir::commit_words`: its contract at its address in the program, given the allocator's top bound,
with `New_call_26`'s dispatch (`TopJ`) and the blocks to the tree's loop (`BlkOk`) as hypotheses. -/
theorem whirCommitWordsPDT3 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (htop : Sd.TopOk) {SX D : Nat} (hdisp : DispatchKit.DispatchSpec D)
    (hz34 : (Labels.label WhirCommitWalks.t34L).toBitVec.toNat < 2 ^ 32)
    (hz30 : (Labels.label WhirCommitWalks.t30L).toBitVec.toNat < 2 ^ 32)
    (hz24 : (Labels.label WhirCommitWalks.t24L).toBitVec.toNat < 2 ^ 32)
    (hzL : (KeccakF.tbl NC24Walks.zL).toNat < 2 ^ 32)
    (hSX : 296 ≤ SX) (hS : AllocModel.stack + 304 ≤ SX) (hD : D + 65680 ≤ SX)
    (hj : WhirCommit.TopJ SX X86.Code.F.Whir_commit_words.offset)
    (hb : WhirCommit.BlkOk SX X86.Code.F.Whir_commit_words.offset) :
    Spec (Host.addrOf X86.Code.F.Whir_commit_words.offset) (WhirCommit.Pre SX) (WhirCommit.Post SX) :=
  whirCommitWordsPDT2 h hlibc htop hdisp hz34 hz30 hz24 hzL hSX hS hD (WhirCommit.topOk_of h hlibc hSX hS hj) hb

/-- `stable_pcs::whir::commit_words`: its contract at its address in the program, `top_layers` discharged, given the
allocator's top bound, `butterfly`'s table at the entry and `log_inv_rate > 0`, with the blocks to the tree's loop
(`BlkOk`) as a hypothesis. -/
theorem whirCommitWordsPDT4 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (htop : Sd.TopOk) {SX D D' : Nat} (hdisp : DispatchKit.DispatchSpec D)
    (hadisp : DispatchAllocRg.ADispatchSpecRg D')
    (hz34 : (Labels.label WhirCommitWalks.t34L).toBitVec.toNat < 2 ^ 32)
    (hz30 : (Labels.label WhirCommitWalks.t30L).toBitVec.toNat < 2 ^ 32)
    (hz24 : (Labels.label WhirCommitWalks.t24L).toBitVec.toNat < 2 ^ 32)
    (hz26 : (Labels.label WhirCommitPDTWalks.t26L).toBitVec.toNat < 2 ^ 32)
    (hzL : (KeccakF.tbl NC24Walks.zL).toNat < 2 ^ 32) (hbf : WhirCommit.BflyOk SX)
    (hl : ∀ m, WhirCommit.Pre SX m → 0 < (WhirCommit.argsOf m).lir)
    (hSX : 296 ≤ SX) (hS : AllocModel.stack + 304 ≤ SX) (hD : D + 65680 ≤ SX) (hD' : D' + AllocModel.stack + 280 ≤ SX)
    (hb : WhirCommit.BlkOk SX X86.Code.F.Whir_commit_words.offset) :
    Spec (Host.addrOf X86.Code.F.Whir_commit_words.offset) (WhirCommit.Pre SX) (WhirCommit.Post SX) :=
  whirCommitWordsPDT3 h hlibc htop hdisp hz34 hz30 hz24 hzL hSX hS hD
    (WhirCommit.topJ (X86.Code.F.Whir_commit_words.placed h) hadisp
      (Spec.at_entry (X86.Code.F.New_call_26.placed h) X86.Code.F.New_call_26.entry_at (newCall26Rg h hlibc))
      hz26 hbf hSX hD' hl) hb

end

end X86.Pilot
