module

public import X86.Pilot.LeafBalancePass979V

/-!
# `prove_balance`: the setup's words (979 to 1095)

The walks' values at 979 as the model's numbers (`x3vals`); the words the setup's walks write before the partials
(`wkWs`: the tasks, the blocks, the fold's environment, `Layer::pass`'s closure; with the views `viewWs`) from a walk's
end (`walkWs`); the words after the partials (`pWs`); what a cut of the setup keeps from 979 (`SrcF`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalancePW X86.Code.F.Leaf_prove_balance_bdf7219a
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

/-- The words the setup's walks write before the partials, but the views. -/
def wkWs (m : MachineData) (L : LSt) : List (Nat × BitVec 64) :=
  [(656, BitVec.ofNat 64 (mxN L)), (664, BitVec.ofNat 64 (blkN L)), (1088, fa m 1568), (1096, fa m 1688),
    (1688, fa m 400), (1696, fa m 648), (1704, fa m 640), (1712, fa m 1408), (1720, fa m 632)]

/-- The words written with the partials `p`: the pointer (8, 704), the capacity (40), `dispatch`'s closure. -/
def pWs (m : MachineData) (L : LSt) (p : BitVec 64) : List (Nat × BitVec 64) :=
  [(8, p), (40, BitVec.ofNat 64 (if mxN L = 0 then 0 else blkN L)), (672, fa m 79), (680, fa m 656),
    (688, fa m 664), (696, fa m 1088), (704, p)]

section
variable [XHostV] [AllocModel] (k K : Nat)

/-- **What a cut of the setup keeps from 979**: `P979`'s words, `r`'s tag and splat, `eq`, the spare buffers. -/
structure SrcF (m : MachineData) (point : List V) (j : Nat) (r : Option V) (L : LSt) (st : MachineState) : Prop where
  ws : WordsAt st.data.dmem (B m) (spWs st.data.dmem m point j ++ [(648, BitVec.ofNat 64 (chunkN (grps L 3)))])
  tag : st.data.dmem.get? (fa m 1408) = some (if r.isSome then 1 else 0)
  spl : ∀ x, r = some x → ∀ e < 8, word st.data.dmem (fa m (1440 + 16 * e)) = FieldPowers.lo x ∧
    word st.data.dmem (fa m (1448 + 16 * e)) = FieldPowers.hi x
  eq : EqAt st.data.dmem m (eqOf point j)
  sp : ∀ t' < 3, VecAt st.data.dmem (fa m (544 + 24 * t')) 16 ∧
    lenAt st.data.dmem (fa m (544 + 24 * t')) = spLen L t'

variable {k K} {C : LeafBalanceModel.Callees} {I : In} {m : MachineData}

theorem P979.src {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat}
    {r : Option V} {L : LSt} {chi : List V} {st : MachineState} (h : P979 C I k K m al be point ls lam j r L chi st) :
    SrcF m point j r L st :=
  ⟨h.ws, h.tag, h.spl, h.eq, h.sp⟩

end

end

end X86.Pilot.LeafBalanceRound
