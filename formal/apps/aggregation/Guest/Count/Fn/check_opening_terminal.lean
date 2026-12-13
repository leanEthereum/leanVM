/-
  Guest.Count.Fn.check_opening_terminal

  The terminal's callees' weights at the xmss arm's weights (`termWeqc`, `termW15`, `termWst`, `kCsW`,
  `termWrsw`), from the `W` count certificates (`kuSB`) and the ratios of `check_opening_terminal_loop0` and
  `ring_switch_weight` (`Count/RatioV`), and its weight bound as one closed form (`termWForm`, `termW_form`).
-/

module

public import Guest.CoreRef
public import Guest.Count.StaticW
public import Guest.Functions.Lmax
public import Guest.Functions.Terminal.TermWeight
import Guest.LitRef
public import Guest.Data.NameStrings
public import Guest.Count.RatioVData

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest

@[expose] public section

/-- The column selectors' weights, at most. -/
noncomputable def kCsW (op : Opcode) : ℕ :=
  Functions.lmax ((List.range 31).map fun κ => kuSB op (Functions.Tables.lName Functions.columnSelectorS κ))

/-- The column selectors' certificates at every opcode, in one decision: the opcodes share the selectors' names. -/
theorem cs_okW_all : [Opcode.xor, .mulNative, .setConstant, .deref, .jump, .keccak].all (fun op =>
    (List.range 31).all fun κ => kuOkB op (idx% column_selector__L0 + κ) (Functions.Tables.lName Functions.columnSelectorS κ)) =
      true := by
  decide +kernel

theorem cs_okW (op : Opcode) : (List.range 31).all (fun κ =>
    kuOkB op (idx% column_selector__L0 + κ) (Functions.Tables.lName Functions.columnSelectorS κ)) = true :=
  List.all_eq_true.mp cs_okW_all op (by cases op <;> simp)

theorem cs_weightLe (op : Opcode) : ∀ κ < 31, WeightLe coreProgram (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op)
    (Functions.Tables.lName Functions.columnSelectorS κ) (fun _ => kCsW op) := by
  intro κ hκ rd t args rets hn hv hb
  refine (kuSB_weightLe (List.all_eq_true.mp (cs_okW op) κ (List.mem_range.mpr hκ)) rd t args rets hn hv hb).trans ?_
  exact Functions.le_lmax (List.mem_map.mpr ⟨κ, List.mem_range.mpr hκ, rfl⟩)

/-- `eq_prefix_chain`'s weight. -/
noncomputable def termWeqc (op : Opcode) : ℕ := kuSB op fn_idx% «eq_prefix_chain»

/-- `selector_tables`' weight. -/
noncomputable def termWst (op : Opcode) : ℕ := kuSB op fn_idx% «selector_tables»

/-- `check_opening_terminal_loop0`'s weight, by its ratio at its words. -/
noncomputable def termW15 (op : Opcode) : ℕ :=
  krVl15A op * max (BytecodeLevel.fs (fn_idx% check_opening_terminal_loop0)) (32 * 38) / 1000

/-- **A cap on `rs_eq_run`'s words under `ring_switch_weight`** (`Brs`), at which `ring_switch_weight`'s ratio
bounds its weight: what its rule file reads. -/
def rswBrsCap : ℕ := 16433

/-- `ring_switch_weight`'s weight, by its ratio at its words. -/
noncomputable def termWrsw (op : Opcode) : ℕ :=
  krVrswA op * (BytecodeLevel.fs fn_idx% «ring_switch_weight» + lit% Functions.VerifySub.termRswChain + lit% rswBrsCap) / 1000

/-- **The terminal's weight bound as one closed form** in an opcode's frame weights `ω`, the `W`
certificates' bounds `KB` (`kuSB` at the opcode), the frame sizes `fs` and the two ratios at the opcode:
what `Count/VsWB` instantiates. -/
noncomputable def termWForm (ω KB fs : FnId → ℕ) (r15 rrsw : ℕ) : ℕ :=
  ω fn_idx% «check_opening_terminal» + (Functions.VerifySub.termWs (fun _ : Unit => KB fn_idx% «eq_prefix_chain»)
    (fun _ => r15 * max (fs (fn_idx% check_opening_terminal_loop0)) (32 * 38) / 1000)
    (fun _ => KB fn_idx% «selector_tables»)
    (fun _ => Functions.lmax ((List.range 31).map fun κ => KB (Functions.Tables.lName Functions.columnSelectorS κ)))
    (fun _ => rrsw * (fs fn_idx% «ring_switch_weight» + lit% Functions.VerifySub.termRswChain + lit% rswBrsCap) / 1000) ()).sum

theorem termW_form (op : Opcode) : BytecodeLevel.ωArm BytecodeLevel.xmssArmC op fn_idx% «check_opening_terminal» +
    (Functions.VerifySub.termWs termWeqc termW15 termWst kCsW termWrsw op).sum =
    termWForm (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op) (kuSB op) BytecodeLevel.fs (krVl15A op) (krVrswA op) := rfl

end
end LeanVM.Guest.Count
