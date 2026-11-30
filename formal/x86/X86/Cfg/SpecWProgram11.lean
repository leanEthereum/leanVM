module

public import X86.Cfg.SpecWProgram9
public import X86.Cfg.SpecWNC18Spec
public import X86.Cfg.SpecWHashFromState
public import X86.Cfg.SpecWHashManyC
public import X86.Cfg.SpecWNC24
public import X86.Cfg.SpecWSplitEqLanes
public import X86.Cfg.SpecWGkrMsg
public import X86.Cfg.SpecWNC13Outer
public import X86.Cfg.SpecWNC13BodyA

/-!
# Pool tasks, every step's writes confined (continued)

`build_leaves`' pool task (`New_call_18`); `keccak256::hash_from_state`, `hash_many_from_state_uninit` and the pool
task of `MerkleTree::from_leaves` (`New_call_24`); `SplitEq::lanes`, `gkr::add_message` and the pool task of
`gkr::Layer::pass` (`New_call_13`).
-/

namespace X86.Pilot.ProgramW

open X86.Pilot

@[expose] public section

/-- **`build_leaves`' pool task** (`New_call_18`), every step's writes confined to the range's rows and the stack below
the return address (`Post`'s frame); `leaf::leaves`' confined contract discharged. -/
theorem buildLeavesTaskW [XHost] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_18.offset) NC18Model.Pre NC18Model.Wt NC18Model.Post :=
  NC18.specW (X86.Code.F.New_call_18.placed h)
    (SpecW.at_entry (X86.Code.F.Leaves.placed h) X86.Code.F.Leaves.entry_at (leavesW h))

theorem buildLeavesTaskG [XHost] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_18.offset) NC18Model.Pre NC18Model.Wt
      NC18Model.Post :=
  (buildLeavesTaskW h).specG

/-- `keccak256::hash_from_state`, confined to the digest and the stack below the return address (`Post`'s frame);
`keccak_f`'s and `memcpy`'s confined contracts discharged. -/
theorem hashFromStateW [XHost] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Keccak256_hash_from_state.offset) HashFromState.Pre HashFromState.Wt
      HashFromState.Post :=
  HashFromState.specW (X86.Code.F.Keccak256_hash_from_state.placed h)
    (SpecW.at_entry (X86.Code.F.Keccak256_keccak_f.placed h) X86.Code.F.Keccak256_keccak_f.entry_at (keccakFW h))
    (memcpyW h)

/-- `keccak256::lanes::hash_many_from_state_uninit`, confined to the digests and the stack below the return address
(`Post`'s frame); `memset`'s, `memcpy`'s, `permute::<Avx2>`'s and `hash_from_state`'s confined contracts discharged. -/
theorem hashManyW [XHost] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Lanes_hash_many_from_state_uninit.offset) HashMany.Pre HashMany.Wt
      HashMany.Post :=
  HashMany.specW (X86.Code.F.Lanes_hash_many_from_state_uninit.placed h) (memsetW h) (memcpyW h)
    (SpecW.at_entry (X86.Code.F.Lanes_permute_2.placed h) X86.Code.F.Lanes_permute_2.entry_at (permuteAvx2W h))
    (SpecW.at_entry (X86.Code.F.Keccak256_hash_from_state.placed h) X86.Code.F.Keccak256_hash_from_state.entry_at
      (hashFromStateW h))

/-- **The pool task of `MerkleTree::from_leaves`** (`New_call_24`), every step's writes confined to the range's parents
and the stack below the return address (`Post`'s frame); `hash_many`'s confined contract discharged. -/
theorem merkleLeavesTaskW [XHost] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_24.offset) NC24.Pre NC24.Wt NC24.Post :=
  NC24.specW (X86.Code.F.New_call_24.placed h)
    (SpecW.at_entry (X86.Code.F.Lanes_hash_many_from_state_uninit.placed h)
      X86.Code.F.Lanes_hash_many_from_state_uninit.entry_at (hashManyW h))

theorem merkleLeavesTaskG [XHost] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_24.offset) NC24.Pre NC24.Wt NC24.Post :=
  (merkleLeavesTaskW h).specG

/-- `SplitEq::lanes`, confined to its output and the stack below the return address (`Post`'s frame);
`partial::<F128>`'s, `mul_unreduced`'s and `reduce`'s confined contracts discharged. -/
theorem splitEqLanesW [XHost] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Lanes.offset) SplitEqLanes.Pre SplitEqLanes.Wt SplitEqLanes.Post :=
  SplitEqLanes.specW (X86.Code.F.Lanes.placed h)
    (SpecW.at_entry (X86.Code.F.Multilinear_partial_2.placed h) X86.Code.F.Multilinear_partial_2.entry_at
      (partialF128W h))
    (SpecW.at_entry (X86.Code.F.Mul_unreduced.placed h) X86.Code.F.Mul_unreduced.entry_at (mulUnreducedW h))
    (SpecW.at_entry (X86.Code.F.Reduce.placed h) X86.Code.F.Reduce.entry_at (accReduceW h))

/-- `gkr::add_message`, confined to `acc`, its frame and its pushes (`Post`'s frame); `mul_unreduced`'s and `reduce`'s
confined contracts discharged. -/
theorem gkrAddMessageW [XHost] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Gkr_add_message.offset) GkrMsgModel.Pre GkrMsgModel.Wt GkrMsgModel.Post :=
  GkrMsgSpec.specW (X86.Code.F.Gkr_add_message.placed h)
    (SpecW.at_entry (X86.Code.F.Mul_unreduced.placed h) X86.Code.F.Mul_unreduced.entry_at (mulUnreducedW h))
    (SpecW.at_entry (X86.Code.F.Reduce.placed h) X86.Code.F.Reduce.entry_at (accReduceW h))

/-- **`gkr::Layer::pass`' pool task body's steps**, every step's writes confined, in the program: `memset`, `known`,
`mul_unreduced`, `reduce`, `SplitEq::lanes` and `add_message` confined. -/
theorem nc13StepsW [XHost] (h : Host.prog = X86.Code.prog) :
    NC13BodyInv.StepsW X86.Code.F.New_call_13.offset := by
  have hp := X86.Code.F.New_call_13.placed h
  have hkn := SpecW.at_entry (X86.Code.F.Gkr_known.placed h) X86.Code.F.Gkr_known.entry_at (gkrKnownW h)
  have hmul := SpecW.at_entry (X86.Code.F.Mul_unreduced.placed h) X86.Code.F.Mul_unreduced.entry_at
    (mulUnreducedW h)
  have hred := SpecW.at_entry (X86.Code.F.Reduce.placed h) X86.Code.F.Reduce.entry_at (accReduceW h)
  have hln := SpecW.at_entry (X86.Code.F.Lanes.placed h) X86.Code.F.Lanes.entry_at (splitEqLanesW h)
  have hadd := SpecW.at_entry (X86.Code.F.Gkr_add_message.placed h) X86.Code.F.Gkr_add_message.entry_at
    (gkrAddMessageW h)
  exact ⟨NC13BodyK.s58W hp, NC13BodyK.s109W hp (memsetW h), NC13BodyG.s133W hp hkn, NC13BodyG.s153W hp,
    NC13BodyF.s195W hp hmul, NC13BodyF.s217W hp hred, NC13BodyF.s220W hp hln, NC13BodyA.s246W hp hadd,
    NC13BodyN.s250W hp, NC13BodyG.s262W hp hkn, NC13BodyA3.s270W hp hln, NC13BodyA.s286W hp hadd,
    NC13BodyN.s291W hp, NC13BodyN.s164W hp, NC13BodyZ.s300W hp⟩

/-- **The pool task of `gkr::Layer::pass`** (`New_call_13`), every step's writes confined to the blocks' outputs,
their groups and the stack (`Post`'s frame), under `PreY`; every callee's confined contract discharged (`block`,
`memset`, `known`, `mul_unreduced`, `reduce`, `SplitEq::lanes`, `add_message`, `memcpy`). -/
theorem layerPassTaskW [XHost] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_13.offset) NC13SpecY.PreY NC13Model.Wt NC13Model.Post :=
  NC13SpecY.specW (X86.Code.F.New_call_13.placed h) (NC13BodyInv.taskOkY_ofW (nc13StepsW h))
    (SpecW.at_entry (X86.Code.F.Stable_parallel_block.placed h) X86.Code.F.Stable_parallel_block.entry_at
      (blockW h))
    (memcpyW h)

theorem layerPassTaskG [XHost] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_13.offset) NC13SpecY.PreY NC13Model.Wt
      NC13Model.Post :=
  (layerPassTaskW h).specG

end

end X86.Pilot.ProgramW
