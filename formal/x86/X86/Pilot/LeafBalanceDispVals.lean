module

public import X86.Pilot.LeafBalanceDispDefs

/-!
# `prove_balance`: the pass's task's values at the call

`DV`: what `New_call_13`'s closure gives at the call's state `d1` (`dv d1`): the closure's and environments'
pointers in the frame, the tasks and blocks, the views' words, the trees' rows and `ones`, `chunk`, `span`, `eq`.
`dvOf`: `DV` from `P1095` and `Call1095`.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.NC13Model
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

theorem dv_dmem (d : MachineData) : (dv d).dmem = d.dmem := rfl

theorem dv_rdi (d : MachineData) : (dv d).regs.get64 .rdi = DispatchKit.dataOf d := by
  simp only [dv]
  rw [get64_set64_ne _ _ (by intro h; cases h), get64_set64_ne _ _ (by intro h; cases h), get64_set64_self]

theorem dv_rsi (d : MachineData) : (dv d).regs.get64 .rsi = 0#64 := by
  simp only [dv]
  rw [get64_set64_ne _ _ (by intro h; cases h), get64_set64_self]

theorem dv_rdx (d : MachineData) : (dv d).regs.get64 .rdx = BitVec.ofNat 64 (DispatchKit.nOf d) := by
  simp only [dv]
  rw [get64_set64_self]

/-- **The task's values at the call.** -/
structure DV (m : MachineData) (point : List V) (j : Nat) (L : LSt) (p : BitVec 64) (d0 d1 : MachineData) :
    Prop where
  n : DispatchKit.nOf d1 = blkN L
  cl : clP (dv d1) = fa m 672
  np : nP (dv d1) = fa m 656
  bp : bP (dv d1) = fa m 664
  fp : fP (dv d1) = fa m 1088
  ob : outB (dv d1) = p
  nt : nT (dv d1) = BitVec.ofNat 64 (mxN L)
  nbl : nBl (dv d1) = BitVec.ofNat 64 (blkN L)
  vp : viewsP (dv d1) = fa m 1568
  gp : gP (dv d1) = fa m 1688
  tp : treesP (dv d1) = fa m 400
  chp : chunkP (dv d1) = fa m 648
  spp : spanP (dv d1) = fa m 640
  rp : rP (dv d1) = fa m 1408
  epp : eqPP (dv d1) = fa m 632
  chv : chunkV (dv d1) = BitVec.ofNat 64 (chunkN (grps L 3))
  sp : span (dv d1) = 32#64
  es : eqS (dv d1) = eqRef m point j
  vw : ∀ t < 3, vw (dv d1) t 0 = ptrAt d0.dmem (fa m (544 + 24 * t)) ∧ vw (dv d1) t 8 = BitVec.ofNat 64 (widN L) ∧
    vw (dv d1) t 16 = BitVec.ofNat 64 (spLen L t) ∧ vw (dv d1) t 24 = BitVec.ofNat 64 (cntN L t)
  tw : ∀ t < 3, rowsP (dv d1) t = ptrAt d0.dmem (fa m (400 + 48 * t)) ∧
    rowsN (dv d1) t = word d0.dmem (fa m (416 + 48 * t)) ∧ onesP (dv d1) t = ptrAt d0.dmem (fa m (424 + 48 * t)) ∧
    onesN (dv d1) t = lenAt d0.dmem (fa m (424 + 48 * t))
  eqw : eqS (dv d1) ≠ 0 → ∀ o, o + 8 ≤ 56 → eqW (dv d1) o = word d0.dmem (fa m (1816 + o))

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

end

end

end X86.Pilot.LeafBalanceRound
