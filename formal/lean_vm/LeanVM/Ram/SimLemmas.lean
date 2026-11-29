module

public import LeanVM.Ram.Sim
public import LeanVM.Ram.Steps
public import LeanVM.Ram.Repr

/-!
# Lemmas the simulations share

A leaf's slot operand, the reserve within a price, and a child of a node (`subTerm`): a leaf's
operand, or its code into a fresh slot.
-/

namespace LeanVM.Ram

open LeanVM.Cost (MachineValue MachineProgram Term PrimitiveOperation)
open LeanVM.Machine (Instruction Program State Op limbs)

@[expose] public section

/-- The destination's cell: its slot, or `rRes`. -/
def destCell (fp : ℕ) : Dest → ℕ
  | .slot o => fp + o
  | .res => rRes

/-- A leaf's slot operand is one of the environment's. -/
theorem leafOp_mem {L : Layout} {ops : List Operand} {t : Term} {off : ℕ}
    (h : leafOp L ops t = .slot off) : Operand.slot off ∈ ops := by
  cases t with
  | position i =>
    simp only [leafOp, List.getD_eq_getElem?_getD] at h
    cases hi : ops[i]? with
    | none => rw [hi] at h; cases h
    | some o => rw [hi] at h; cases h; exact List.mem_of_getElem? hi
  | literal v => cases v <;> simp_all [leafOp]
  | constructor k ts => cases ts <;> simp_all [leafOp]
  | _ => simp [leafOp] at h

theorem reserve_le_priceFactor (a : ℕ) : reserve a ≤ priceFactor a := by
  simp only [reserve, priceFactor]; omega

theorem reserve_le_mul {a c : ℕ} (hc : 1 ≤ c) : reserve a ≤ priceFactor a * c :=
  Nat.le_trans (reserve_le_priceFactor a) (Nat.le_mul_of_pos_right _ hc)

/-- A child of a node (`subTerm`): a leaf's operand, or its code into the fresh slot `next`. -/
theorem sim_sub {P : MachineProgram} {a Hmax : ℕ} {env : List MachineValue} {t : Term}
    {v : MachineValue} {c : ℕ} {ops : List Operand} {next pc : ℕ} {s : State} {D : ℕ → Prop}
    {f fp : ℕ} (ht : SimTerm P a Hmax env t v c) (hin : InProgram P t)
    (hc : CodeAt (compile P) pc (subTerm (layoutOf P) ops next pc t).1) (hpc : s.pc = pc)
    (hle : (subTerm (layoutOf P) ops next pc t).2.2 ≤ (layoutOf P).frameSize f)
    (hI : Inv (layoutOf P) D s Hmax) (hF : FrameInv (layoutOf P) D s f fp next)
    (hE : EnvOK (layoutOf P) D s.m fp ops env)
    (hops : ∀ off, Operand.slot off ∈ ops → off < next)
    (hH : s.m rHP + ((layoutOf P).maxFrame + 2) * c ≤ Hmax) :
    ∃ s' D', Steps (compile P) s s' ∧
      s'.pc = pc + (subTerm (layoutOf P) ops next pc t).1.length ∧ Inv (layoutOf P) D' s' Hmax ∧
      FrameInv (layoutOf P) D' s' f fp (subTerm (layoutOf P) ops next pc t).2.2 ∧
      Extends D D' s.m s'.m ∧
      Footprint D D' fp next (subTerm (layoutOf P) ops next pc t).2.2 .res (s.m rHP) ∧
      OpOK (layoutOf P) D' s'.m fp (subTerm (layoutOf P) ops next pc t).2.1 v ∧
      (∀ off, Operand.slot off ∈ (subTerm (layoutOf P) ops next pc t).2.1 :: ops →
        off < (subTerm (layoutOf P) ops next pc t).2.2) ∧
      next ≤ (subTerm (layoutOf P) ops next pc t).2.2 ∧ s.m rHP ≤ s'.m rHP ∧
      s'.m rHP ≤ s.m rHP + ((layoutOf P).maxFrame + 2) * c ∧
      s'.cost + reserve a ≤ s.cost + priceFactor a * c ∧ s'.input = s.input ∧
      s'.output = s.output := by
  cases hl : isLeaf t
  · rw [subTerm_of_not_leaf hl] at hc hle ⊢
    dsimp only at hc hle ⊢
    have hn := compileTerm_next_le (layoutOf P) ops (next + 1) pc (.slot next) t
    have hnf : next < (layoutOf P).frameSize f := by omega
    obtain ⟨s', D', hs, hpc', hI', hF', hE', hfp, hd, hhp, hhp', hcost, hin', hout'⟩ :=
      ht.2 hin hc hpc hle hI (hF.mono_next (Nat.le_succ _)) hE
        (fun off ho ↦ Nat.lt_succ_of_lt (hops off ho))
        ⟨Nat.lt_succ_self _, hF.unwritten _ (Nat.le_refl _) hnf⟩ hH
    refine ⟨s', D', hs, hpc', hI', hF', hE',
      (hfp.mono (Nat.le_succ _) (Nat.le_refl _) (Nat.le_refl _)).res_of_slot (Nat.le_refl _)
        (by omega),
      ⟨fun off ho ↦ by cases ho; exact hd.1, hd.2⟩, fun off ho ↦ ?_, by omega, hhp, hhp',
      hcost, hin', hout'⟩
    rcases List.mem_cons.1 ho with ho | ho
    · cases ho; omega
    · have := hops off ho; omega
  · rw [subTerm_of_leaf hl] at hc hle ⊢
    dsimp only at hc hle ⊢
    obtain ⟨h1, hop⟩ := ht.1 hl
    refine ⟨s, D, .refl s, by simp [hpc], hI, hF, Extends.refl _ _, Footprint.refl,
      hop hin hI.static hE, fun off ho ↦ ?_, Nat.le_refl _, Nat.le_refl _, Nat.le_add_right _ _,
      Nat.add_le_add_left (reserve_le_mul h1) _, rfl, rfl⟩
    rcases List.mem_cons.1 ho with ho | ho
    · exact hops off (leafOp_mem ho.symm)
    · exact hops off ho

end

end LeanVM.Ram
