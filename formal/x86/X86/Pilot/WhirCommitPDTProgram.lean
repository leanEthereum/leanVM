module

public import X86.Pilot.WhirCommitPDProgram
public import X86.Pilot.WhirCommitPDL
public import X86.Pilot.WhirCommitPDMTB2
public import X86.Pilot.WhirCommitPDMTC
public import X86.Pilot.WhirCommitPDMTD
public import X86.Pilot.SweepWCProgram
public import X86.Pilot.GrowNNProgram
public import X86.Code.F.New_call_24
public import X86.Code.F.Grow_one_18
public import X86.Code.F.Vec_from_elem_global
public import X86.Code.F.Lanes_hash_many_from_state_uninit

/-!
# `commit_words`' Merkle loop in the program

`merkleTaskR`: the pool task of `MerkleTree::from_leaves` (`New_call_24`) under `NC24.R.PreR`, `hash_many`'s contract
discharged. `whirCommitMT`: `WhirCommit.MTurnOk` (a turn of the tree's loop) at `commit_words`' address, `grow_one`
and the task discharged; `dispatch`'s contract (`DispatchSpec D`), the task's and the zero state's labels 32-bit
immediates, and `from_elem::<[u8; 32]>` returning a block that ends below `2^64` (`FEPostT`; `FromElemB32`'s
contract gives the rest) hypotheses. `whirCommitWordsPDT`: the contract with `TopOk` and `BlkOk` left;
`whirCommitWordsPDTRg`: the same with `PostRg` (the registry's entries at the entry's data bytes and `RegInv` kept).
-/

namespace X86.Pilot

open X86

@[expose] public section

/-- The pool task of `MerkleTree::from_leaves` under `PreR` (its range's parents only), in the program. -/
theorem merkleTaskR [XHost] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_24.offset) NC24.R.PreR NC24.Post :=
  NC24.R.spec (X86.Code.F.New_call_24.placed h)
    (Spec.at_entry (X86.Code.F.Lanes_hash_many_from_state_uninit.placed h)
      X86.Code.F.Lanes_hash_many_from_state_uninit.entry_at (hashMany h))

/-- A turn of `commit_words`' Merkle loop, in the program. -/
theorem whirCommitMT [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {SX D : Nat}
    (hdisp : DispatchKit.DispatchSpec D) (hz24 : (Labels.label WhirCommitWalks.t24L).toBitVec.toNat < 2 ^ 32)
    (hzL : (KeccakF.tbl NC24Walks.zL).toNat < 2 ^ 32)
    (hfe : Spec (Host.addrOf X86.Code.F.Vec_from_elem_global.offset) FromElemB32.Pre WhirCommit.FEPostT)
    (hSX : 296 ≤ SX) (hS : AllocModel.stack + 304 ≤ SX) (hD : D + 3120 ≤ SX) :
    WhirCommit.MTurnOk SX X86.Code.F.Whir_commit_words.offset :=
  WhirCommit.mturn_of
    (fun _ hpre _ _ hM hn => WhirCommit.tA (X86.Code.F.Whir_commit_words.placed h)
      (Spec.at_entry (X86.Code.F.Vec_from_elem_global.placed h) X86.Code.F.Vec_from_elem_global.entry_at hfe) hSX hS
      hpre hM hn)
    (fun _ hpre _ _ hF => WhirCommit.tB (X86.Code.F.Whir_commit_words.placed h) hdisp
      (Spec.at_entry (X86.Code.F.New_call_24.placed h) X86.Code.F.New_call_24.entry_at (merkleTaskR h)) hz24 hzL hSX
      hD hpre hF)
    (fun _ hpre _ _ hD' => WhirCommit.tC (X86.Code.F.Whir_commit_words.placed h)
      (Spec.at_entry (X86.Code.F.Grow_one_18.placed h) X86.Code.F.Grow_one_18.entry_at (GrowNN.growOne_18 h
        hlibc)) hSX hS
      hpre hD')
    fun _ hpre _ _ hP => WhirCommit.tD (X86.Code.F.Whir_commit_words.placed h) hSX hpre hP

/-- `stable_pcs::whir::commit_words`: its contract at its address in the program, with `top_layers` (`TopOk`) and the
blocks to the tree's loop (`BlkOk`) as hypotheses. -/
theorem whirCommitWordsPDT [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {SX D : Nat}
    (hdisp : DispatchKit.DispatchSpec D) (hz34 : (Labels.label WhirCommitWalks.t34L).toBitVec.toNat < 2 ^ 32)
    (hz30 : (Labels.label WhirCommitWalks.t30L).toBitVec.toNat < 2 ^ 32)
    (hz24 : (Labels.label WhirCommitWalks.t24L).toBitVec.toNat < 2 ^ 32)
    (hzL : (KeccakF.tbl NC24Walks.zL).toNat < 2 ^ 32)
    (hfe : Spec (Host.addrOf X86.Code.F.Vec_from_elem_global.offset) FromElemB32.Pre WhirCommit.FEPostT)
    (hSX : 296 ≤ SX) (hS : AllocModel.stack + 304 ≤ SX) (hD : D + 65680 ≤ SX)
    (ht : WhirCommit.TopOk SX X86.Code.F.Whir_commit_words.offset)
    (hb : WhirCommit.BlkOk SX X86.Code.F.Whir_commit_words.offset) :
    Spec (Host.addrOf X86.Code.F.Whir_commit_words.offset) (WhirCommit.Pre SX) (WhirCommit.Post SX) :=
  whirCommitWordsPDM h hlibc hdisp hz34 hz30 hSX hS hD ht hb
    (whirCommitMT h hlibc hdisp hz24 hzL hfe hSX hS (by omega))

/-- `whirCommitWordsPDT` with the registry's entries at the entry's data bytes and `RegInv` kept (`PostRg`). -/
theorem whirCommitWordsPDTRg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {SX D : Nat}
    (hdisp : DispatchKit.DispatchSpec D) (hz34 : (Labels.label WhirCommitWalks.t34L).toBitVec.toNat < 2 ^ 32)
    (hz30 : (Labels.label WhirCommitWalks.t30L).toBitVec.toNat < 2 ^ 32)
    (hz24 : (Labels.label WhirCommitWalks.t24L).toBitVec.toNat < 2 ^ 32)
    (hzL : (KeccakF.tbl NC24Walks.zL).toNat < 2 ^ 32)
    (hfe : Spec (Host.addrOf X86.Code.F.Vec_from_elem_global.offset) FromElemB32.Pre WhirCommit.FEPostT)
    (hSX : 296 ≤ SX) (hS : AllocModel.stack + 304 ≤ SX) (hD : D + 65680 ≤ SX)
    (ht : WhirCommit.TopOk SX X86.Code.F.Whir_commit_words.offset)
    (hb : WhirCommit.BlkOk SX X86.Code.F.Whir_commit_words.offset) :
    Spec (Host.addrOf X86.Code.F.Whir_commit_words.offset) (WhirCommit.Pre SX) (WhirCommit.PostRg SX) :=
  have hp := X86.Code.F.Whir_commit_words.placed h
  WhirCommit.specRg_of (WhirCommit.entry hp (memcpy h) hSX)
    (WhirCommit.kTurn hp (Spec.at_entry (X86.Code.F.Keccak256_keccak_f.placed h)
      X86.Code.F.Keccak256_keccak_f.entry_at (keccak256KeccakF h)) hSX)
    (WhirCommit.kBack hp (memcpy h) hSX)
    (WhirCommit.restOkRg_of (whirCommitPB h hlibc hdisp hz34 hSX hS (by omega)) (whirCommitPC h hSX)
      (WhirCommit.pdOkRg_of (whirCommitW h hlibc hdisp hz30 hSX hS hD)
        (WhirCommit.restARg_of (fun _ hpre _ hA => WhirCommit.pdS1 hp hSX hpre hA)
          (fun _ hpre _ hH => WhirCommit.pdS2 hp hSX hpre hH) (fun _ hpre _ _ hH => WhirCommit.pdS3 hp hSX hpre hH) ht
          (WhirCommit.restLRg_of hb (whirCommitMT h hlibc hdisp hz24 hzL hfe hSX hS (by omega))
            fun _ hpre _ hM => WhirCommit.pdMExitRg hp hSX hpre hM))))

end

end X86.Pilot
