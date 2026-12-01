module

public import X86.Pilot.Along
public import X86.Cfg.SpecWKit

/-!
# `keccak_gkr::kernels::along`, every step's writes confined

The pilot's one walk writes no memory: `Wt` is empty.
-/

namespace X86.Pilot.Along

open X86.Sym X86.Code.F.Kernels_along_0a7fbf93

@[expose] public section

/-- What every step may write: nothing. -/
abbrev Wt (_ : MachineData) : BitVec 64 → Prop := fun _ => False

section
variable [XHostV]

/-- **The contract**, no step writing memory. -/
theorem specW {k : Nat} (hp : Placed code k) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m ⟨hk, hmap, hnw⟩
  let E := Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E A0 m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hok := aA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hax, hsp⟩, hcs⟩, hmem⟩ := hok
  refine walk_thenW hp aA hwf (by walk_ret) ⟨written_none hmem, trivial⟩ rfl hm
    ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hmem
  obtain ⟨hpcR, hspR⟩ := hm'.ret_frame (r := 0) (sz := 8) rfl hmap (by decide) rfl hsp hpc'
  exact ⟨hpcR, hspR, (hm'.regs .rax _ hax).trans (resS_eval E hk), hd, hm'.calleeSaved hcs, hd ▸ Kept.refl _, hm'.df⟩

end

end

end X86.Pilot.Along
