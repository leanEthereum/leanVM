/-
  Rv64mcFaithful.ProofF.Alloc.GrowOneTmpl

  **The eight `RawVec<T>::grow_one` templates of the image as one** (`tmpl L al sz`): they are the same 31
  instructions but for the two constants `finish_grow` gets, `T`'s alignment (`a4`) and size (`a5`). Each instance's
  template is `tmpl` at its link and constants (`tmpl_eq_*`, by `rfl`), so one proof covers the eight.

  ## Main definitions

  * `GLink`, `c0`, `tmpl`, `GLink.WF`, `glink_*`

  ## Main results

  * `tmpl_u16`, `tmpl_k`, `tmpl_e`, `tmpl_vecForm`, `tmpl_foldRound`, `tmpl_tVecUsizeEE`, `tmpl_columnClaim`,
    `tmpl_gluedClaim`: each instance as `tmpl`; `wf_*`: its link's facts as `GLink.WF`
-/

import Rv64mc.GenF.Tmpl.Alloc.RawVec.RawVecU16.GrowOne
import Rv64mc.GenF.Tmpl.Alloc.RawVec.RawVecK.GrowOne
import Rv64mc.GenF.Tmpl.Alloc.RawVec.RawVecE.GrowOne
import Rv64mc.GenF.Tmpl.Alloc.RawVec.RawVecVecForm.GrowOne
import Rv64mc.GenF.Tmpl.Alloc.RawVec.RawVecFoldRound.GrowOne
import Rv64mc.GenF.Tmpl.Alloc.RawVec.RawVecTVecUsizeEE.GrowOne
import Rv64mc.GenF.Tmpl.Alloc.RawVec.RawVecColumnClaim.GrowOne
import Rv64mc.GenF.Tmpl.Alloc.RawVec.RawVecGluedClaim.GrowOne

namespace Rv64mc.ProofF.Alloc.GrowOne

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

noncomputable section

/-- A `grow_one` template's link: its name and entry, `finish_grow` and `handle_error`, the two call sites. -/
structure GLink where
  name : String
  base : Word
  finishGrow : Callee
  handleError : Callee
  s0 : Site
  s1 : Site

def c0 (L : GLink) (al sz : Word) : Lcmd (Op Reg) Reg := [
  .Llabel .internal 0,
  .Lopn (.set .x2 (.bin .add (.reg .x2) (.imm 0xffffffffffffffd0#64))),
  .Llabel .internal 1,
  .Lopn (.store .b8 (.bin .add (.reg .x2) (.imm 0x0000000000000028#64)) (.reg .x1)),
  .Llabel .internal 2,
  .Lopn (.store .b8 (.bin .add (.reg .x2) (.imm 0x0000000000000020#64)) (.reg .x8)),
  .Llabel .internal 3,
  .Lopn (.store .b8 (.bin .add (.reg .x2) (.imm 0x0000000000000018#64)) (.reg .x9)),
  .Llabel .internal 4,
  .Lopn (.set .x8 (.bin .add (.reg .x10) (.imm 0#64))),
  .Llabel .internal 5,
  .Lopn (.set .x10 (.bin .add (.imm 0#64) (.imm 0x0000000000000004#64))),
  .Llabel .internal 6,
  .Lopn (.load .x11 .b8 false (.bin .add (.reg .x8) (.imm 0#64))),
  .Llabel .internal 7,
  .Lopn (.set .x9 (.bin .shl (.reg .x11) (.imm 0x0000000000000001#64))),
  .Llabel .internal 8,
  .Lcond (.cmp "ltu" (.reg .x10) (.reg .x9)) 10,
  .Llabel .internal 9,
  .Lopn (.set .x9 (.bin .add (.imm 0#64) (.imm 0x0000000000000004#64))),
  .Llabel .internal 10,
  .Lopn (.load .x12 .b8 false (.bin .add (.reg .x8) (.imm 0x0000000000000008#64))),
  .Llabel .internal 11,
  .Lopn (.set .x10 (.bin .add (.reg .x2) (.imm 0#64))),
  .Llabel .internal 12,
  .Lopn (.set .x14 (.bin .add (.imm 0#64) (.imm al))),
  .Llabel .internal 13,
  .Lopn (.set .x15 (.bin .add (.imm 0#64) (.imm sz))),
  .Llabel .internal 14,
  .Lopn (.set .x13 (.bin .add (.reg .x9) (.imm 0#64))),
  .Llabel .internal 15,
  .Lopn (.set .x1 (.imm L.s0.hi)),
  .Llabel .internal 16,
  .Lcall (L.base + 0x44#64) 
    (.indirect (.bin .and (.bin .add (.reg .x1) (.imm L.s0.lo)) (.imm 0xfffffffffffffffe#64)) [L.finishGrow.idx]),
  .Llabel .internal 17,
  .Lopn (.load .x10 .b8 false (.bin .add (.reg .x2) (.imm 0#64))),
  .Llabel .internal 18,
  .Lcond (.cmp "ne" (.reg .x10) (.imm 0)) 27,
  .Llabel .internal 19,
  .Lopn (.load .x10 .b8 false (.bin .add (.reg .x2) (.imm 0x0000000000000008#64))),
  .Llabel .internal 20,
  .Lopn (.store .b8 (.bin .add (.reg .x8) (.imm 0#64)) (.reg .x9)),
  .Llabel .internal 21,
  .Lopn (.store .b8 (.bin .add (.reg .x8) (.imm 0x0000000000000008#64)) (.reg .x10)),
  .Llabel .internal 22,
  .Lopn (.load .x1 .b8 false (.bin .add (.reg .x2) (.imm 0x0000000000000028#64))),
  .Llabel .internal 23,
  .Lopn (.load .x8 .b8 false (.bin .add (.reg .x2) (.imm 0x0000000000000020#64))),
  .Llabel .internal 24,
  .Lopn (.load .x9 .b8 false (.bin .add (.reg .x2) (.imm 0x0000000000000018#64))),
  .Llabel .internal 25,
  .Lopn (.set .x2 (.bin .add (.reg .x2) (.imm 0x0000000000000030#64))),
  .Llabel .internal 26,
  .Lret,
  .Llabel .internal 27,
  .Lopn (.load .x10 .b8 false (.bin .add (.reg .x2) (.imm 0x0000000000000008#64))),
  .Llabel .internal 28,
  .Lopn (.load .x11 .b8 false (.bin .add (.reg .x2) (.imm 0x0000000000000010#64))),
  .Llabel .internal 29,
  .Lopn (.set .x1 (.imm L.s1.hi)),
  .Llabel .internal 30,
  .Lcall (L.base + 0x7c#64) 
    (.indirect (.bin .and (.bin .add (.reg .x1) (.imm L.s1.lo)) (.imm 0xfffffffffffffffe#64)) [L.handleError.idx])]


/-- The function, its addresses those of `L`, `T`'s alignment `al` and size `sz`. -/
def tmpl (L : GLink) (al sz : Word) : Lfundef (Op Reg) Reg :=
  { name := L.name, addr := L.base, depth := 0, body := List.flatten [c0 L al sz] }

/-- What the link step proves of `L`. -/
structure GLink.WF (p : Lprog (Op Reg) Reg) (L : GLink) : Prop where
  finishGrow : (p[L.finishGrow.idx]?).map (·.addr) = some L.finishGrow.entry
  handleError : (p[L.handleError.idx]?).map (·.addr) = some L.handleError.entry
  s0 : (L.s0.hi + L.s0.lo) &&& 0xfffffffffffffffe#64 = L.finishGrow.entry
  s1 : (L.s1.hi + L.s1.lo) &&& 0xfffffffffffffffe#64 = L.handleError.entry

end

open Rv64mc.GenF.Alloc.RawVec

/-- `RawVecU16`'s link as a `GLink`. -/
def glink_u16 (L : RawVecU16.GrowOne.Link) : GLink :=
    ⟨L.name, L.base, L.finishGrow, L.handleError, L.s0, L.s1⟩

theorem tmpl_u16 (L : RawVecU16.GrowOne.Link) :
    RawVecU16.GrowOne.tmpl L = tmpl (glink_u16 L) 2#64 2#64 := rfl

theorem wf_u16 {p : Lprog (Op Reg) Reg} {L : RawVecU16.GrowOne.Link}
    (h : RawVecU16.GrowOne.Link.WF p L) : (glink_u16 L).WF p :=
  ⟨h.finishGrow, h.handleError, h.s0, h.s1⟩

/-- `RawVecK`'s link as a `GLink`. -/
def glink_k (L : RawVecK.GrowOne.Link) : GLink :=
    ⟨L.name, L.base, L.finishGrow, L.handleError, L.s0, L.s1⟩

theorem tmpl_k (L : RawVecK.GrowOne.Link) :
    RawVecK.GrowOne.tmpl L = tmpl (glink_k L) 8#64 8#64 := rfl

theorem wf_k {p : Lprog (Op Reg) Reg} {L : RawVecK.GrowOne.Link}
    (h : RawVecK.GrowOne.Link.WF p L) : (glink_k L).WF p :=
  ⟨h.finishGrow, h.handleError, h.s0, h.s1⟩

/-- `RawVecE`'s link as a `GLink`. -/
def glink_e (L : RawVecE.GrowOne.Link) : GLink :=
    ⟨L.name, L.base, L.finishGrow, L.handleError, L.s0, L.s1⟩

theorem tmpl_e (L : RawVecE.GrowOne.Link) :
    RawVecE.GrowOne.tmpl L = tmpl (glink_e L) 8#64 16#64 := rfl

theorem wf_e {p : Lprog (Op Reg) Reg} {L : RawVecE.GrowOne.Link}
    (h : RawVecE.GrowOne.Link.WF p L) : (glink_e L).WF p :=
  ⟨h.finishGrow, h.handleError, h.s0, h.s1⟩

/-- `RawVecVecForm`'s link as a `GLink`. -/
def glink_vecForm (L : RawVecVecForm.GrowOne.Link) : GLink :=
    ⟨L.name, L.base, L.finishGrow, L.handleError, L.s0, L.s1⟩

theorem tmpl_vecForm (L : RawVecVecForm.GrowOne.Link) :
    RawVecVecForm.GrowOne.tmpl L = tmpl (glink_vecForm L) 8#64 24#64 := rfl

theorem wf_vecForm {p : Lprog (Op Reg) Reg} {L : RawVecVecForm.GrowOne.Link}
    (h : RawVecVecForm.GrowOne.Link.WF p L) : (glink_vecForm L).WF p :=
  ⟨h.finishGrow, h.handleError, h.s0, h.s1⟩

/-- `RawVecFoldRound`'s link as a `GLink`. -/
def glink_foldRound (L : RawVecFoldRound.GrowOne.Link) : GLink :=
    ⟨L.name, L.base, L.finishGrow, L.handleError, L.s0, L.s1⟩

theorem tmpl_foldRound (L : RawVecFoldRound.GrowOne.Link) :
    RawVecFoldRound.GrowOne.tmpl L = tmpl (glink_foldRound L) 8#64 32#64 := rfl

theorem wf_foldRound {p : Lprog (Op Reg) Reg} {L : RawVecFoldRound.GrowOne.Link}
    (h : RawVecFoldRound.GrowOne.Link.WF p L) : (glink_foldRound L).WF p :=
  ⟨h.finishGrow, h.handleError, h.s0, h.s1⟩

/-- `RawVecTVecUsizeEE`'s link as a `GLink`. -/
def glink_tVecUsizeEE (L : RawVecTVecUsizeEE.GrowOne.Link) : GLink :=
    ⟨L.name, L.base, L.finishGrow, L.handleError, L.s0, L.s1⟩

theorem tmpl_tVecUsizeEE (L : RawVecTVecUsizeEE.GrowOne.Link) :
    RawVecTVecUsizeEE.GrowOne.tmpl L = tmpl (glink_tVecUsizeEE L) 8#64 40#64 := rfl

theorem wf_tVecUsizeEE {p : Lprog (Op Reg) Reg} {L : RawVecTVecUsizeEE.GrowOne.Link}
    (h : RawVecTVecUsizeEE.GrowOne.Link.WF p L) : (glink_tVecUsizeEE L).WF p :=
  ⟨h.finishGrow, h.handleError, h.s0, h.s1⟩

/-- `RawVecColumnClaim`'s link as a `GLink`. -/
def glink_columnClaim (L : RawVecColumnClaim.GrowOne.Link) : GLink :=
    ⟨L.name, L.base, L.finishGrow, L.handleError, L.s0, L.s1⟩

theorem tmpl_columnClaim (L : RawVecColumnClaim.GrowOne.Link) :
    RawVecColumnClaim.GrowOne.tmpl L = tmpl (glink_columnClaim L) 8#64 48#64 := rfl

theorem wf_columnClaim {p : Lprog (Op Reg) Reg} {L : RawVecColumnClaim.GrowOne.Link}
    (h : RawVecColumnClaim.GrowOne.Link.WF p L) : (glink_columnClaim L).WF p :=
  ⟨h.finishGrow, h.handleError, h.s0, h.s1⟩

/-- `RawVecGluedClaim`'s link as a `GLink`. -/
def glink_gluedClaim (L : RawVecGluedClaim.GrowOne.Link) : GLink :=
    ⟨L.name, L.base, L.finishGrow, L.handleError, L.s0, L.s1⟩

theorem tmpl_gluedClaim (L : RawVecGluedClaim.GrowOne.Link) :
    RawVecGluedClaim.GrowOne.tmpl L = tmpl (glink_gluedClaim L) 8#64 80#64 := rfl

theorem wf_gluedClaim {p : Lprog (Op Reg) Reg} {L : RawVecGluedClaim.GrowOne.Link}
    (h : RawVecGluedClaim.GrowOne.Link.WF p L) : (glink_gluedClaim L).WF p :=
  ⟨h.finishGrow, h.handleError, h.s0, h.s1⟩

end Rv64mc.ProofF.Alloc.GrowOne
