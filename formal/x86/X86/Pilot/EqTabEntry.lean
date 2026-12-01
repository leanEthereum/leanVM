module

public import X86.Pilot.EqTabKit
public import X86.Cfg.Tac2Alloc

/-!
# `multilinear::eq_table`: the entry

The pushes, then below 16 variables the pops and the tail jump to `eq_table_serial` (its contract `Post` here, by
`eqTab_lt`), else `calloc(16384, 1)` for `low` (`AtB`).
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks X86.Code.F.Multilinear_eq_table_522dbc3e
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt outOf rP nOf rV lenOf szOf blk)

@[expose] public section

/-- The entry's test: more than 15 variables. -/
def c15 : SBool := .and (.not (.cmp .ult .W64 (.reg .rdx) (.lit 15))) (.not (.cmp .eq .W64 (.reg .rdx) (.lit 15)))

theorem c15_eval [Labels] (E : Env) : c15.eval E = decide (15 < (E.regs .rdx).toNat) := by
  simp only [c15, SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat]
  by_cases h1 : (E.regs .rdx).toNat < 15
  · simp only [show (E.regs .rdx).toNat < 15 % 2 ^ 64 from h1, decide_true, Bool.not_true, Bool.false_and]
    exact (decide_eq_false (by omega)).symm
  · have e1 : decide ((E.regs .rdx).toNat < 15 % 2 ^ 64) = false := decide_eq_false h1
    rw [e1, Bool.not_false, Bool.true_and]
    by_cases h2 : (E.regs .rdx).toNat = 15
    · have e2 : (E.regs .rdx == BitVec.ofNat 64 15) = true :=
        beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [h2]; rfl))
      rw [e2]
      exact (decide_eq_false (by omega)).symm
    · have e2 : (E.regs .rdx == BitVec.ofNat 64 15) = false :=
        beq_eq_false_iff_ne.mpr fun he => h2 (by rw [he]; rfl)
      rw [e2]
      exact (decide_eq_true (by omega)).symm

section
variable [XHostV] [AllocModel]

/-- The entry's environment: the frame. -/
abbrev EA (k : Nat) (m : MachineData) : Env :=
  Env.ofMachine m [(B m, 120)] (fun _ => 0) (Host.addrOf (k + 22)).toBitVec

/-- The frame at the entry. -/
theorem match_E {D k : Nat} {m : MachineData} (hpre : Pre D m) : (EA k m).WF ∧ Match (EA k m) SE m := by
  obtain ⟨-, hBm, hBn, -⟩ := frame hpre
  exact ⟨Env.wf_of ⟨⟨hBm, hBn⟩, trivial⟩ (List.pairwise_singleton _ _),
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 112).trans (b_add m)).symm, trivial⟩ trivial trivial trivial⟩

end

end

end X86.Pilot.EqTab
