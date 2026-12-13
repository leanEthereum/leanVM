/-
  Guest.Functions.VerifySub.WordsB

  `verify_sub`'s callees' words facts (`VsWords`) and `verify_tables`' and the terminal's weight
  bounds (`vtWB`, `termWB`), apart from `verify_sub`'s completeness.
-/

module

public import Guest.Functions.Tables.VtWords
public import Guest.Functions.Gkr.VbgWords
public import Guest.Memory.LoopPre
public import Guest.Functions.Terminal.TermWeight
public import Guest.Data.NameStrings
import Guest.LitRef

/-!
# `verify_sub`'s callees' words

What the budget's instances (`Count/VsWords`, `Count/VsWB`) and `verify_tables`' bounded
completeness need of `VerifySub/CompleteB`, without its proof's imports.

`VsWords fs`: the words facts of `verify_sub`'s callees' pure callees, at the frame sizes `fs`
(`TotalLe`, `TotalLeOn`), with their constants, and the weights of `verify_tables`' and the
terminal's callees. `vsStaticS`: the statically bounded callees `Kst` bounds, the grind checks,
the opening message and the arms of the `squeeze_point_from` and `bus_grind_check` dispatches
(`armMax`: a dispatch's bound). `VerifySub/CompleteB` adds `open_stacked`'s facts (`VsWordsOs`)
and the bounds over the fifteen callees.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

/-! ## The statically bounded callees -/

/-- `squeeze_point_from`'s arms, by the stack log `20 .. 30`. -/
def squeezeNames : List FnId :=
  [fn_idx% «squeeze_point_from__L20», fn_idx% «squeeze_point_from__L21», fn_idx% «squeeze_point_from__L22», fn_idx% «squeeze_point_from__L23», fn_idx% «squeeze_point_from__L24», fn_idx% «squeeze_point_from__L25», fn_idx% «squeeze_point_from__L26», fn_idx% «squeeze_point_from__L27», fn_idx% «squeeze_point_from__L28», fn_idx% «squeeze_point_from__L29», fn_idx% «squeeze_point_from__L30»]

/-- `bus_grind_check`'s arms, by the push depth's excess `0 .. 13`. -/
def busGrindNames : List FnId :=
  [fn_idx% «bus_grind_check__L0», fn_idx% «bus_grind_check__L1», fn_idx% «bus_grind_check__L2», fn_idx% «bus_grind_check__L3», fn_idx% «bus_grind_check__L4», fn_idx% «bus_grind_check__L5», fn_idx% «bus_grind_check__L6», fn_idx% «bus_grind_check__L7», fn_idx% «bus_grind_check__L8», fn_idx% «bus_grind_check__L9», fn_idx% «bus_grind_check__L10», fn_idx% «bus_grind_check__L11», fn_idx% «bus_grind_check__L12», fn_idx% «bus_grind_check__L13»]

/-- **`verify_sub`'s statically bounded callees** but `g_power_of_word`, `log2_ceil_in_the_exponent`
and `certify_placement`: the opening message, `keccak_claims` and the two dispatches' arms. -/
def vsStaticS : List FnId :=
  [fn_idx% «opening_message__L1_L1», fn_idx% «keccak_claims»] ++ squeezeNames ++ busGrindNames

/-- A dispatch's bound: the largest of its arms'. -/
def armMax (K : FnId → ℕ) (names : List FnId) : ℕ := lmax (names.map K)

theorem le_armMax (K : FnId → ℕ) {names : List FnId} {f : FnId} (h : f ∈ names) :
    K f ≤ armMax K names :=
  le_lmax (List.mem_map.2 ⟨f, h, rfl⟩)

/-! ## The words facts -/

/-- **`verify_sub`'s callees' words facts**, at the frame sizes `fs`: `g_power_of_word`'s (`Bg`),
the statically bounded callees' (`Kst`), `verify_bus_gkr`'s and `verify_tables`' words interfaces (`vbg`,
`vt`), the point-copy loop's words per iteration (`Krho`), `ring_switch_target`'s loop (`B14`),
the terminal's pure callees (`Beqc`,
`K15`, `Bcs`, `Brs`): a loop's words per iteration, its run's one phantom frame charged once by the
`TotalLeOn … LoopPre` fact; and, at the weights `ωv op` (an opcode's instructions per frame), the
weights interface of `verify_tables` (`vtW`) and the weights of the terminal's callees (`Weqc`, `W15`,
`Wst`, `Wcs`, `Wrsw`), which bound those two callees' trees (`vtWB`, `termWB`). -/
structure VsWords (fs : FnId → ℕ) : Type where
  Bg : ℕ
  hg : TotalLe coreProgram fs fn_idx% «g_power_of_word» fun _ ↦ Bg
  Kst : FnId → ℕ
  hst : ∀ g ∈ vsStaticS, TotalLe coreProgram fs g fun _ ↦ Kst g
  vbg : Tables.VbgWords fs
  vt : Tables.VtWords fs
  Krho : ℕ
  hrho : TotalLeOn coreProgram fs fn_idx% «verify_sub_loop0» LoopPre
    fun a ↦ logG (a.getD 1 0) * Krho + fs fn_idx% «verify_sub_loop0»
  B14 : ℕ
  hl14 : TotalLeOn coreProgram fs fn_idx% «ring_switch_target_loop0» (fun a ↦ a.getD 0 0 = 1) fun _ ↦
      B14
  Beqc : ℕ
  K15 : ℕ
  Bcs : ℕ
  Brs : ℕ
  hEqc : TotalLe coreProgram fs fn_idx% «eq_prefix_chain» fun _ ↦ Beqc
  hL15 : TotalLeOn coreProgram fs fn_idx% «check_opening_terminal_loop0» LoopPre
    fun a ↦ logG (a.getD 1 0) * K15 + fs fn_idx% «check_opening_terminal_loop0»
  hCsF : ∀ κ' < 31, fs (Tables.lName columnSelectorS κ') ≤ Bcs
  hrs : RsBound fs Brs
  ωv : Opcode → FnId → ℕ
  vtW : Tables.VtWeights ωv
  Weqc : Opcode → ℕ
  W15 : Opcode → ℕ
  Wst : Opcode → ℕ
  Wcs : Opcode → ℕ
  Wrsw : Opcode → ℕ
  hEqcW : ∀ op, WeightLe coreProgram (ωv op) fn_idx% «eq_prefix_chain» fun _ ↦ Weqc op
  hStW : ∀ op, WeightLe coreProgram (ωv op) fn_idx% «selector_tables» fun _ ↦ Wst op
  hCsW : ∀ op, ∀ κ' < 31, WeightLe coreProgram (ωv op) (Tables.lName columnSelectorS κ')
    fun _ ↦ Wcs op
  h15W : ∀ op (rd : Reader) (t : Tree) (args rets : List E),
      t.name = fn_idx% «check_opening_terminal_loop0» →
    t.Valid coreProgram rd args rets → t.BufsOk coreProgram →
    t.total fs ≤ (32 * K15 + fs fn_idx% «check_opening_terminal_loop0») → t.weight (ωv op) ≤ W15 op
  hrswW : ∀ op (rd : Reader) (t : Tree) (args rets : List E), t.name = fn_idx% «ring_switch_weight» →
    t.Valid coreProgram rd args rets → t.BufsOk coreProgram →
    t.total fs ≤ fs fn_idx% «ring_switch_weight» + lit% termRswChain + Brs → t.weight (ωv op) ≤ Wrsw op

/-! ## The bounds -/

/-- **`verify_tables`' weight bound** at `W.ωv op`. -/
noncomputable def vtWB {fs : FnId → ℕ} (W : VsWords fs) (op : Opcode) : ℕ :=
  Tables.vtWeightB W.vtW op

/-- **The terminal's weight bound** at `W.ωv op`: its frame's and its calls' (`termWs`). -/
noncomputable def termWB {fs : FnId → ℕ} (W : VsWords fs) (op : Opcode) : ℕ :=
  W.ωv op fn_idx% «check_opening_terminal» + (termWs W.Weqc W.W15 W.Wst W.Wcs W.Wrsw op).sum

end
end LeanVM.Guest.Functions.VerifySub
