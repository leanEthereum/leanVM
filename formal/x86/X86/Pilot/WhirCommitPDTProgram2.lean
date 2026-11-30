module

public import X86.Pilot.WhirCommitPDTProgram
public import X86.Pilot.SdTail
public import X86.Cfg.Rec

/-!
# `commit_words` in the program, from the allocator's top bound

`feT`: `from_elem::<[u8; 32]>`'s block ends below `2^64` (`FEPostT`) from `FromElemB32`'s contract (the block is live
at the return) and `Sd.TopOk` (no live block ends at the top of the address space). `lt_of_top`: the same for each
level of `M538`'s `lt` (each level's block is live). `whirCommitWordsPDT2`, `whirCommitWordsPDTRg2`:
`whirCommitWordsPDT` and `whirCommitWordsPDTRg` with `Sd.TopOk` in place of `FEPostT`'s contract.
-/

namespace X86.Pilot

open X86 X86.Alloc X86.AllocModel

@[expose] public section

/-- `from_elem::<[u8; 32]>`'s block ends below `2^64`, from the allocator's top bound. -/
theorem WhirCommit.feT [XHost] [AllocModel] {e : Int64} (htop : Sd.TopOk)
    (hfe : Spec e FromElemB32.Pre FromElemB32.Post) : Spec e FromElemB32.Pre WhirCommit.FEPostT :=
  Spec.post hfe fun _ _ _ hq => ⟨hq, fun hn => htop _ _ _ (hq.2.2.2.1 hn).2.2.2.1⟩

/-- Each level's block ends below `2^64` (`M538`'s `lt`), from the allocator's top bound. -/
theorem WhirCommit.lt_of_top [XHost] [AllocModel] (htop : Sd.TopOk) {a : WhirCommit.Args} {d0 d : DataMem}
    {lp : BitVec 64} {n : Nat} (hl : ∀ t < n, WhirCommit.LevelAt a d0 d lp t) :
    ∀ t < n, (WhirCommit.lvP d lp t).toNat + 32 * 2 ^ (a.ld - t) < 2 ^ 64 :=
  fun t ht => htop _ _ _ (hl t ht).blk.lv

/-- `stable_pcs::whir::commit_words`: its contract at its address in the program, given the allocator's top bound,
with `top_layers` (`TopOk`) and the blocks to the tree's loop (`BlkOk`) as hypotheses. -/
theorem whirCommitWordsPDT2 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (htop : Sd.TopOk) {SX D : Nat} (hdisp : DispatchKit.DispatchSpec D)
    (hz34 : (Labels.label WhirCommitWalks.t34L).toBitVec.toNat < 2 ^ 32)
    (hz30 : (Labels.label WhirCommitWalks.t30L).toBitVec.toNat < 2 ^ 32)
    (hz24 : (Labels.label WhirCommitWalks.t24L).toBitVec.toNat < 2 ^ 32)
    (hzL : (KeccakF.tbl NC24Walks.zL).toNat < 2 ^ 32)
    (hSX : 296 ≤ SX) (hS : AllocModel.stack + 304 ≤ SX) (hD : D + 65680 ≤ SX)
    (ht : WhirCommit.TopOk SX X86.Code.F.Whir_commit_words.offset)
    (hb : WhirCommit.BlkOk SX X86.Code.F.Whir_commit_words.offset) :
    Spec (Host.addrOf X86.Code.F.Whir_commit_words.offset) (WhirCommit.Pre SX) (WhirCommit.Post SX) :=
  whirCommitWordsPDT h hlibc hdisp hz34 hz30 hz24 hzL (WhirCommit.feT htop (fromElemB32 h hlibc)) hSX hS hD ht hb

/-- `whirCommitWordsPDT2` with the registry's entries at the entry's data bytes and `RegInv` kept (`PostRg`). -/
theorem whirCommitWordsPDTRg2 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (htop : Sd.TopOk) {SX D : Nat} (hdisp : DispatchKit.DispatchSpec D)
    (hz34 : (Labels.label WhirCommitWalks.t34L).toBitVec.toNat < 2 ^ 32)
    (hz30 : (Labels.label WhirCommitWalks.t30L).toBitVec.toNat < 2 ^ 32)
    (hz24 : (Labels.label WhirCommitWalks.t24L).toBitVec.toNat < 2 ^ 32)
    (hzL : (KeccakF.tbl NC24Walks.zL).toNat < 2 ^ 32)
    (hSX : 296 ≤ SX) (hS : AllocModel.stack + 304 ≤ SX) (hD : D + 65680 ≤ SX)
    (ht : WhirCommit.TopOk SX X86.Code.F.Whir_commit_words.offset)
    (hb : WhirCommit.BlkOk SX X86.Code.F.Whir_commit_words.offset) :
    Spec (Host.addrOf X86.Code.F.Whir_commit_words.offset) (WhirCommit.Pre SX) (WhirCommit.PostRg SX) :=
  whirCommitWordsPDTRg h hlibc hdisp hz34 hz30 hz24 hzL (WhirCommit.feT htop (fromElemB32 h hlibc)) hSX hS hD ht hb

end

end X86.Pilot
