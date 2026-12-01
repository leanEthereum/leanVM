module

public import X86.Pilot.LeafBalanceAS3
public import X86.Pilot.LeafBalanceRootDefs
public import X86.Pilot.LeafBalanceRootKit

/-!
# `prove_balance`: the roots' tail (745 at the third tree to 779 or 1441), its points

After the third root's store the roots are checked, roots 0 and 2 sent (`add_scalar` at 764 and 768), then the
layers start (779) or, with no layer, the levels are dropped (1410). `RT rest`: what the points share (the frame's
`mu`, the trees' fields, the levels stacked, the owned blocks, the rest of the run `rest`). `T765`: back from the
first send, root 2 in RBX and R14; `T769`: back from the second.
-/

namespace X86.Pilot.LeafBalanceTail

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalanceRoot
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)
open X86.Pilot.StackOpenModel.Mv (sendE)
open X86.Code.F.Leaf_prove_balance_bdf7219a (code)

@[expose] public section

/-- The run after the roots' sends: the layers, `claim_boundary`, the bytecode share. -/
def gkrRest (C : LeafBalanceModel.Callees) (I : In) (al : List V) (be : V) : Mv Out :=
  (gkrM (muP I al be) (muP I al be + 1) [] (stacksT I al be)).bind (bdryM C I al be)

/-- Every tree has as many levels stacked. -/
theorem stack_len (I : In) (al : List V) (be : V) (t : Nat) :
    (stackOf (muP I al be) (levelsT I al be t)).length = (stackOf (muP I al be) (levelsT I al be 0)).length := by
  simp only [stackOf, levelsT, levelsOf]
  split <;> simp

theorem stacksT_getD (I : In) (al : List V) (be : V) {t : Nat} (ht : t < 3) :
    (stacksT I al be).getD t [] = stackOf (muP I al be) (levelsT I al be t) := by
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;> rfl

section
variable [XHostV] [AllocModel]

variable (C : LeafBalanceModel.Callees) (I : In) (k K : Nat)

/-- **What the tail's points share**: the frame's `mu`, the trees' fields, the levels stacked, the owned blocks, the
rest of the run. -/
structure RT (m : MachineData) (al : List V) (be : V) (rest : Mv Out) (st : MachineState) : Prop where
  bd : Body K m st
  ws : WordsAt st.data.dmem (B m) [(80, BitVec.ofNat 64 (muP I al be))]
  tr : TreesAt st.data.dmem m I al be
  lvs : ∀ t' < 3, LevelsAt st.data.dmem (fa m (1728 + 24 * t')) (stackOf (muP I al be) (levelsT I al be t'))
  own : Own K m st.data.dmem (treeBlks st.data.dmem (fa m 2080) ++ levsBlks st.data.dmem m)
  cont : CT0 C I m rest st.data.dmem

/-- **Back from the first send** (765): root 2 in RBX and R14, the prover state in R15. -/
structure T765 (m : MachineData) (al : List V) (be : V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 765)
  rt : RT C I K m al be ((sendE (rootT I al be 2)).bind fun _ => gkrRest C I al be) st
  rbx : reg st.data .rbx = FieldPowers.lo (rootT I al be 2)
  r14 : reg st.data .r14 = FieldPowers.hi (rootT I al be 2)
  r15 : reg st.data .r15 = psR m

/-- **Back from the second send** (769). -/
structure T769 (m : MachineData) (al : List V) (be : V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 769)
  rt : RT C I K m al be (gkrRest C I al be) st

variable {C I k K}

/-- The tail's start from the third root's store: the roots checked, the levels stacked. -/
theorem rt_of_r745 {m : MachineData} {al : List V} {be : V} {st : MachineState} (h : R745 C I k K m al be 2 st) :
    RT C I K m al be ((sendE (rootT I al be 0)).bind fun _ => (sendE (rootT I al be 2)).bind fun _ =>
      gkrRest C I al be) st ∧ rootT I al be 0 = rootT I al be 1 := by
  refine ⟨⟨h.bd, fun p hp => h.ws p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; exact .inl hp),
    h.tr, fun t' ht' => ?_, h.own, LeafBalanceKit.ContO.assert_rest (f := fun _ => _) h.cont⟩,
    (LeafBalanceKit.afterLeaves_facts h.cont).2⟩
  have := h.lvs t' ht'
  simp only [pushLv, show t' ≤ 2 by omega, ite_true] at this
  exact this

end

end

end X86.Pilot.LeafBalanceTail
