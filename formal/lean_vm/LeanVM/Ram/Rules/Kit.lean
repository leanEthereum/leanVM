module

public import LeanVM.Ram.Runs
public import LeanVM.Ram.SimData

/-!
# What the core rules share

The snippets' lemmas (`Ram/SimData.lean`: `fetch_op`, `put_word`, `alloc_tail`, `fields_spec`, …)
are stated at a bound `Hmax` on the heap pointer and `limbs Hmax ≤ a`. The core rules run them at
`Hmax = heapCap - 1` and `a = A`: a construct's own price is positive, so the heap pointer is below
`heapCap` when its own code runs (`Inv.below`), and back at `heapCap` after (`Inv.cap`). Their
writes are below `Hmax`, so they keep the dictionary (`DictOK.frame`). A child of a node runs into
its operand by `RunsS.sub`.
-/

namespace LeanVM.Ram

open LeanVM.Cost (MachineValue MachineProgram Term)
open LeanVM.Machine (State limbs)

@[expose] public section

theorem heapTop_lt : heapCap - 1 < heapCap := Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos

/-- Below `heapCap`, an address has at most `A` limbs. -/
theorem limbs_heapTop : limbs (heapCap - 1) ≤ A :=
  (LeanVM.Cost.limbs_le_iff (by decide)).2 heapTop_lt

theorem regEnd_lt_heapCap : regEnd < heapCap := by decide

/-- The heap's share of a price's parts, `W` cells per unit: `x` for the children, `y` cells of
the construct's own. -/
theorem heap_le {W x y z : ℕ} (hW : 0 < W) (h : x + y ≤ z) : W * x + y ≤ W * z :=
  calc W * x + y ≤ W * x + W * y := Nat.add_le_add_left (Nat.le_mul_of_pos_left y hW) _
    _ = W * (x + y) := (Nat.mul_add ..).symm
    _ ≤ W * z := Nat.mul_le_mul_left W h

section Cap

variable {L : Layout} {D : ℕ → Prop} {s : State}

/-- The heap pointer below `heapCap`: the snippets' bound. -/
theorem Inv.below (h : Inv L D s heapCap) (hp : s.m rHP < heapCap) : Inv L D s (heapCap - 1) :=
  { h with hp := ⟨h.hp.1, by omega⟩ }

theorem Inv.cap (h : Inv L D s (heapCap - 1)) : Inv L D s heapCap :=
  { h with hp := ⟨h.hp.1, by have := h.hp.2; omega⟩ }

end Cap

/-- Memory unchanged from `heapCap` on keeps the dictionary. -/
theorem DictOK.frame {m m' : ℕ → ℕ} {d : Dict} (h : DictOK m d)
    (hm : ∀ x, heapCap - 1 < x → m' x = m x) : DictOK m' d := fun k ↦ by
  rw [hm _ (Nat.lt_of_lt_of_le heapTop_lt (heapCap_le_dictAddr k))]; exact h k

/-- A register is below `heapCap`. -/
theorem ne_of_heapTop {x r : ℕ} (hx : heapCap - 1 < x) (hr : r < regEnd := by decide) : x ≠ r := by
  have := regEnd_lt_heapCap; omega

/-- A child of a node (`subTerm`): a leaf's operand, or its code into the fresh slot `next`. -/
theorem RunsS.sub {P : MachineProgram} {env : List MachineValue} {d d' : Dict} {t : Term}
    {v : MachineValue} {c : ℕ} {ops : List Operand} {next pc : ℕ} {s : State} {D : ℕ → Prop}
    {f fp : ℕ} (ht : RunsS P env d t v d' c) (hP : RamSupported P = true)
    (hin : InProgram P t) (hc : CodeAt (compile P) pc (subTerm (layoutOf P) ops next pc t).1)
    (hpc : s.pc = pc) (hle : (subTerm (layoutOf P) ops next pc t).2.2 ≤ (layoutOf P).frameSize f)
    (hI : Inv (layoutOf P) D s heapCap) (hF : FrameInv (layoutOf P) D s f fp next)
    (hE : EnvOK (layoutOf P) D s.m fp ops env)
    (hops : ∀ off, Operand.slot off ∈ ops → off < next) (hd : DictOK s.m d)
    (hH : s.m rHP + ((layoutOf P).maxFrame + 2) * c ≤ heapCap) :
    ∃ s' D', Steps (compile P) s s' ∧
      s'.pc = pc + (subTerm (layoutOf P) ops next pc t).1.length ∧
      Inv (layoutOf P) D' s' heapCap ∧
      FrameInv (layoutOf P) D' s' f fp (subTerm (layoutOf P) ops next pc t).2.2 ∧
      Extends D D' s.m s'.m ∧
      Footprint D D' fp next (subTerm (layoutOf P) ops next pc t).2.2 .res (s.m rHP) ∧
      OpOK (layoutOf P) D' s'.m fp (subTerm (layoutOf P) ops next pc t).2.1 v ∧
      (∀ off, Operand.slot off ∈ (subTerm (layoutOf P) ops next pc t).2.1 :: ops →
        off < (subTerm (layoutOf P) ops next pc t).2.2) ∧
      next ≤ (subTerm (layoutOf P) ops next pc t).2.2 ∧ s.m rHP ≤ s'.m rHP ∧
      s'.m rHP ≤ s.m rHP + ((layoutOf P).maxFrame + 2) * c ∧ DictOK s'.m d' ∧
      s'.cost ≤ s.cost + c ∧ s'.input = s.input ∧ s'.output = s.output := by
  cases hl : isLeaf t
  · rw [subTerm_of_not_leaf hl] at hc hle ⊢
    dsimp only at hc hle ⊢
    have hn := compileTerm_next_le (layoutOf P) ops (next + 1) pc (.slot next) t
    have hnf : next < (layoutOf P).frameSize f := by omega
    obtain ⟨s', D', hs, hpc', hI', hF', hE', hfp, hdh, hhp, hhp', hd', hcost, hin', hout'⟩ :=
      (ht hP hin).2 hl hc hpc hle hI (hF.mono_next (Nat.le_succ _)) hE
        (fun off ho ↦ Nat.lt_succ_of_lt (hops off ho))
        ⟨Nat.lt_succ_self _, hF.unwritten _ (Nat.le_refl _) hnf⟩ hd hH
    refine ⟨s', D', hs, hpc', hI', hF', hE',
      (hfp.mono (Nat.le_succ _) (Nat.le_refl _) (Nat.le_refl _)).res_of_slot (Nat.le_refl _)
        (by omega),
      ⟨fun off ho ↦ by cases ho; exact hdh.1, hdh.2⟩, fun off ho ↦ ?_, by omega, hhp, hhp',
      hd', hcost, hin', hout'⟩
    rcases List.mem_cons.1 ho with ho | ho
    · cases ho; omega
    · have := hops off ho; omega
  · rw [subTerm_of_leaf hl] at hc hle ⊢
    dsimp only at hc hle ⊢
    obtain ⟨rfl, hop⟩ := (ht hP hin).1 hl
    refine ⟨s, D, .refl s, by simp [hpc], hI, hF, Extends.refl _ _, Footprint.refl,
      hop hI.static hE, fun off ho ↦ ?_, Nat.le_refl _, Nat.le_refl _, Nat.le_add_right _ _, hd,
      Nat.le_add_right _ _, rfl, rfl⟩
    rcases List.mem_cons.1 ho with ho | ho
    · exact hops off (leafOp_mem ho.symm)
    · exact hops off ho

end

end LeanVM.Ram
