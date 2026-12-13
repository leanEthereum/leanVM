/-
  Guest.CoreMode.Fn.verify_bus_gkr.ResGkrS

  The facts about `verify_bus_gkr`'s radix-four layers' code that the core route's cursor families
  (`ResGkrQ`, `ResGkrL`) carry down: their callers and call sites, the dispatch on the depth's parity,
  and the slots' cursors along the layers.
-/

module

public import Guest.CoreMode.Fam.Down
public import Guest.CoreMode.Fam.LoopDefs
public import Guest.CoreMode.Gen.FnData
public import Guest.Functions.Gkr.Vbg
public import Guest.Functions.Gkr.GlsWords
import Guest.ValRef
import Guest.Data.ValNames.gkr_last_layers__L
import Guest.Data.ValNames.gkr_layer__L_loop0
import Guest.Data.ValNames.gkr_layers__L
import Guest.Data.ValNames.gkr_layers__L_loop0
import Guest.Data.ValNames.verify_bus_gkr
import Guest.Data.ValNames.gkr_layer__L
import Guest.StmtsAppend
public import Guest.Data.NameStrings
public import Guest.CoreMode.Fam.TermDefs
public import Guest.CoreMode.Fam.FamDefs
public import Guest.Functions.Gkr.GlCLayers
public import Guest.Functions.Sig.Decide
public import Guest.Memory.SizeTotal
import Guest.Functions.Gkr.Gls
import Guest.Functions.Placement.Common
import Guest.Functions.Tables.Basic
import Guest.Functions.Common.Find
import Guest.Value.FieldBits
import Common.KernelRfl
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The radix-four layers' code

* `gl_callers_mem`: each gkr callee's callers (`Res.glCallers`, read by `GlCaller.gl_caller`);
  `notLoopB`, `loopB`, `gl_loopsB`: which are loops; `gl_sites`, `vbg_ls_sites`: their call sites' arguments;
* `walk_disp_sel`: a call of a dispatch's callee, named nowhere else in the body, is the arm its
  selector picks (`verify_bus_gkr`'s on the depth's parity, `vbg_split`);
* `vbg_ls`: `verify_bus_gkr`'s tables and root slot, its cursor `14` or `8` words past the frame's;
* `gl_cursR`: a layer's records' cursors, from its relation (`glLayer_iff`) at any reader: the slot of
  `L` (`LAYER_SLOTS = 6` words, the cursor at `1`) holds `cur`, record `i` (`ROUND_SLOTS = 3` words, the
  cursor at `1`) `cur·g^(8p + 32i)`, and the next slot `cur·g^(4L + 12)`;
* `gl_next`, `gl_slots`, `glsl_run`: so a layer's call moves its slot's cursor `4L + 12` words on to the
  next slot, `140` at most a layer.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Guest.Functions LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
  LeanVM.Guest.Functions Common.Parameters
open LeanVM.Guest.Functions.Tables
open LeanVM.Guest.Value (gen_pow_eq_ofK e_add_eq_zero_iff e_add_self gen_pow_inj)
open LeanVM.Guest.BytecodeLevel (idxOf fsN cellJ siteOf)
open LeanVM.Guest.Res (topAtoms)
open LeanVM.Protocol LeanVM.Protocol.Verifier Common.Parameters

@[expose] public section

/-- A function, if any, is no loop. -/
noncomputable def notLoopB (f : FnId) : Bool := (coreProgram.find? f).all fun fn ↦ !fn.loop

/-- A loop helper ending at its second parameter, which calls itself only by its tail. -/
noncomputable def loopB (f : FnId) : Bool :=
  (coreProgram.find? f).all fun fn ↦
    fn.loop && Res.endOfFn fn == some none && !(Stmt.blockCallees (loopBody fn)).contains f

/-- `gkr_layers__L{o}`'s call arguments in `verify_bus_gkr`. -/
def vbgLsArgs : List V := [val% «verify_bus_gkr» "layers", val% «verify_bus_gkr» "rounds", val% «verify_bus_gkr» "gkr_pts", val% «verify_bus_gkr» "n_four", val% «verify_bus_gkr» "rem_g", val% «verify_bus_gkr» "start_g", val% «verify_bus_gkr» "g_bus_mu", val% «verify_bus_gkr» "tabs", val% «verify_bus_gkr» "stream"].map .n

/-- `gkr_layers__L{o}`'s loop's arguments to `gkr_layer__L{p}_L{o}`. -/
def glLsLArgs (p : ℕ) : List V := [.n (valf% «gkr_layers» «_loop0» "layers"), .n (valf% «gkr_layers» «_loop0» "rounds"), .n (valf% «gkr_layers» «_loop0» "gkr_pts"), .n (valf% «gkr_layers» «_loop0» "x_m"), .n (glcXj 10 11 p), .n (valf% «gkr_layers» «_loop0» "start_g"), .n (valf% «gkr_layers» «_loop0» "g_bus_mu"), .n (valf% «gkr_layers» «_loop0» "tabs"), .n (valf% «gkr_layers» «_loop0» "stream")]

/-- `gkr_last_layers`' arguments to `gkr_layer__L{p}_L{o}`. -/
def glLastArgs (p : ℕ) : List V := [.n (valf% «gkr_last_layers» "layers"), .n (valf% «gkr_last_layers» "rounds"), .n (valf% «gkr_last_layers» "gkr_pts"), .n (valf% «gkr_last_layers» "n_four"), .n (glcXj 4 9 p), .n (valf% «gkr_last_layers» "start_g"), .n (valf% «gkr_last_layers» "g_bus_mu"), .n (valf% «gkr_last_layers» "tabs"), .n (valf% «gkr_last_layers» "stream")]

/-- The loop's counter's argument in the layer: the constant `1`. -/
def glA0 (p : ℕ) : ℕ := glOne p + 2

/-- The loop's call arguments in the layer. -/
def glLoopArgs (p : ℕ) : List V :=
  .n (glA0 p) :: .n (valf% «gkr_layer» "x_m") :: (glLRest p)

/-- `gkr_layer__L{p}_L{o}`. -/
abbrev glName : ℕ → ℕ → FnId := glLayerName

/-- `gkr_layer__L{p}_L{o}`'s parameters. -/
def glParams : List V := glcPar9

/-- Its loop's parameters. -/
def glLoopParams : List V := (List.range 6).map V.n

/-- `gkr_layer__L{p}_L{o}`'s body. -/
noncomputable def glBody (p o : ℕ) : List Stmt := (glFn p o).body

/-- `gkr_layer__L{p}_L{o}`'s loop. -/
noncomputable def glLoopFn : ℕ → ℕ → Fn
  | 0, 0 => fn% «gkr_layer__L0_L0_loop0»
  | 1, 0 => fn% «gkr_layer__L1_L0_loop0»
  | 2, 0 => fn% «gkr_layer__L2_L0_loop0»
  | 3, 0 => fn% «gkr_layer__L3_L0_loop0»
  | 0, _ => fn% «gkr_layer__L0_L1_loop0»
  | 1, _ => fn% «gkr_layer__L1_L1_loop0»
  | 2, _ => fn% «gkr_layer__L2_L1_loop0»
  | _, _ => fn% «gkr_layer__L3_L1_loop0»

/-- Its loop's body. -/
noncomputable def glLoopBody (p o : ℕ) : List Stmt := (glLoopFn p o).body

/-- `verify_bus_gkr`'s returns. -/
def vbgRets : List V := [val% «verify_bus_gkr» "s38#0", val% «verify_bus_gkr» "s38#0[1]", val% «verify_bus_gkr» "s38#0[2]"].map .n

/-- The tables `depth_odd`, `four_bounds`, `four_rem` at `1 .. 32`, as `verify_bus_gkr` stores them:
`g^(i % 2)`, `g^((i - 1) / 8)`, `g^(((i - 1) / 2) % 4)` at `i`. -/
def vbgTabB : List Stmt :=
  (List.range 32).flatMap fun i ↦
    [.atom (.const (.n (val% «verify_bus_gkr» "s21#0" + 1 + 3 * i)) (word (2 ^ ((i + 1) % 2)) 0)),
      .atom (.load (.n (val% «verify_bus_gkr» "s21#0" + 1 + 3 * i)) (.n (val% «verify_bus_gkr» "depth_odd")) (i + 1)),
      .atom (.const (.n (val% «verify_bus_gkr» "s21#0" + 2 + 3 * i)) (word (2 ^ (i / 8)) 0)),
      .atom (.load (.n (val% «verify_bus_gkr» "s21#0" + 2 + 3 * i)) (.n (val% «verify_bus_gkr» "four_bounds")) (i + 1)),
      .atom (.const (.n (val% «verify_bus_gkr» "s21#0" + 3 + 3 * i)) (word (2 ^ (i / 2 % 4)) 0)),
      .atom (.load (.n (val% «verify_bus_gkr» "s21#0" + 3 + 3 * i)) (.n (val% «verify_bus_gkr» "four_rem")) (i + 1))]

/-- `gkr_layer__L{p}_L{o}`'s index. -/
def glIdx : ℕ → ℕ → ℕ
  | 0, 0 => fn_idx% «gkr_layer__L0_L0»
  | 1, 0 => fn_idx% «gkr_layer__L1_L0»
  | 2, 0 => fn_idx% «gkr_layer__L2_L0»
  | 3, 0 => fn_idx% «gkr_layer__L3_L0»
  | 0, _ => fn_idx% «gkr_layer__L0_L1»
  | 1, _ => fn_idx% «gkr_layer__L1_L1»
  | 2, _ => fn_idx% «gkr_layer__L2_L1»
  | _, _ => fn_idx% «gkr_layer__L3_L1»

end

public section

theorem glLoopArgs_eq (p : ℕ) : ∃ rest, glLoopArgs p = .n (glA0 p) :: .n (valf% «gkr_layer» "x_m") :: .n (valf% «gkr_layer» "head") :: rest := by
  unfold glLoopArgs glLRest
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- **`gkr_layer__L{p}_L{o}` is `glFn p o`**, of parameters `glParams`. -/
theorem gl_fnIs_layers (p : ℕ) (hp : p < 4) (o : ℕ) (ho : o < 2) :
    ∃ fn : Fn, coreProgram.find? (glName p o) = some fn ∧ fn.params = glParams ∧ fn.body = glBody p o :=
  ⟨glFn p o, gl_find p o hp ho, by revert p o; decide +kernel, rfl⟩

private theorem gll_find00 : coreProgram.find? fn_idx% «gkr_layer__L0_L0_loop0» = some fn% «gkr_layer__L0_L0_loop0» :=
  coreProgram_find?_nth (j := idx% «gkr_layer__L0_L0_loop0») (by kernel_rfl) (by kernel_rfl)
private theorem gll_find10 : coreProgram.find? fn_idx% «gkr_layer__L1_L0_loop0» = some fn% «gkr_layer__L1_L0_loop0» :=
  coreProgram_find?_nth (j := idx% «gkr_layer__L1_L0_loop0») (by kernel_rfl) (by kernel_rfl)
private theorem gll_find20 : coreProgram.find? fn_idx% «gkr_layer__L2_L0_loop0» = some fn% «gkr_layer__L2_L0_loop0» :=
  coreProgram_find?_nth (j := idx% «gkr_layer__L2_L0_loop0») (by kernel_rfl) (by kernel_rfl)
private theorem gll_find30 : coreProgram.find? fn_idx% «gkr_layer__L3_L0_loop0» = some fn% «gkr_layer__L3_L0_loop0» :=
  coreProgram_find?_nth (j := idx% «gkr_layer__L3_L0_loop0») (by kernel_rfl) (by kernel_rfl)
private theorem gll_find01 : coreProgram.find? fn_idx% «gkr_layer__L0_L1_loop0» = some fn% «gkr_layer__L0_L1_loop0» :=
  coreProgram_find?_nth (j := idx% «gkr_layer__L0_L1_loop0») (by kernel_rfl) (by kernel_rfl)
private theorem gll_find11 : coreProgram.find? fn_idx% «gkr_layer__L1_L1_loop0» = some fn% «gkr_layer__L1_L1_loop0» :=
  coreProgram_find?_nth (j := idx% «gkr_layer__L1_L1_loop0») (by kernel_rfl) (by kernel_rfl)
private theorem gll_find21 : coreProgram.find? fn_idx% «gkr_layer__L2_L1_loop0» = some fn% «gkr_layer__L2_L1_loop0» :=
  coreProgram_find?_nth (j := idx% «gkr_layer__L2_L1_loop0») (by kernel_rfl) (by kernel_rfl)
private theorem gll_find31 : coreProgram.find? fn_idx% «gkr_layer__L3_L1_loop0» = some fn% «gkr_layer__L3_L1_loop0» :=
  coreProgram_find?_nth (j := idx% «gkr_layer__L3_L1_loop0») (by kernel_rfl) (by kernel_rfl)

/-- **`gkr_layer__L{p}_L{o}`'s loop is `glLoopFn p o`**, of parameters `glLoopParams`. -/
theorem gl_fnIs_loops (p : ℕ) (hp : p < 4) (o : ℕ) (ho : o < 2) :
    ∃ fn : Fn, coreProgram.find? (glLoopName p o) = some fn ∧ fn.params = glLoopParams ∧
      fn.body = glLoopBody p o := by
  refine ⟨glLoopFn p o, ?_, by revert p o; decide +kernel, rfl⟩
  match p, o, hp, ho with
  | 0, 0, _, _ => exact gll_find00
  | 1, 0, _, _ => exact gll_find10
  | 2, 0, _, _ => exact gll_find20
  | 3, 0, _, _ => exact gll_find30
  | 0, 1, _, _ => exact gll_find01
  | 1, 1, _, _ => exact gll_find11
  | 2, 1, _, _ => exact gll_find21
  | 3, 1, _, _ => exact gll_find31

theorem glLoopParams_eq : glLoopParams = [.n (valf% «gkr_layer» «_loop0» "y"), .n (valf% «gkr_layer» «_loop0» "bound"), .n (valf% «gkr_layer» «_loop0» "head"), .n (valf% «gkr_layer» «_loop0» "qrow"), .n (valf% «gkr_layer» «_loop0» "nqrow"), .n (valf% «gkr_layer» «_loop0» "tabs")] := rfl

/-- **The layer's index, its stream's cell and its loop's site.** -/
theorem gl_idx : ∀ p < 4, ∀ o < 2, idxOf (glName p o) = some (glIdx p o) ∧ cellJ (glIdx p o) (.n (valf% «gkr_layer» "stream")) = 10 ∧
    10 < fsN (glIdx p o) ∧ (siteOf (glIdx p o) ⟨glLoopName p o, glLoopArgs p, [], true⟩).isSome = true := by
  decide +kernel

/-- **The layer calls its loop only at its site**, its counter the constant `1`. -/
theorem gl_loop_sites : ∀ p < 4, ∀ o < 2,
    Res.sitesB (fun f args rets ↦ f != glLoopName p o || (args == glLoopArgs p && rets == []))
      (glBody p o) = true ∧
    (topAtoms (glBody p o)).contains (.const (.n (glA0 p)) (word 1 0)) = true := by
  decide +kernel

/-- The loop's atoms the cursor moves through: the record `head·y^3`, its cursor at `1`, the next
record's `32` words on at `4`. -/
theorem gll_atoms : ∀ p < 4, ∀ o < 2,
    [Atom.mul (.n (valf% «gkr_layer» «_loop0» "rd~0")) (.n (valf% «gkr_layer» «_loop0» "y")) (.n (valf% «gkr_layer» «_loop0» "y")), .mul (.n (valf% «gkr_layer» «_loop0» "rd~1")) (.n (valf% «gkr_layer» «_loop0» "rd~0")) (.n (valf% «gkr_layer» «_loop0» "y")),
      .mul (.n (valf% «gkr_layer» «_loop0» "rd")) (.n (valf% «gkr_layer» «_loop0» "head")) (.n (valf% «gkr_layer» «_loop0» "rd~1")), .load (.n (valf% «gkr_layer» «_loop0» "cur")) (.n (valf% «gkr_layer» «_loop0» "rd")) 1, .const (.n (valf% «gkr_layer» «_loop0» "s12#0")) (word (2 ^ 32) 0),
      .mul (.n (valf% «gkr_layer» «_loop0» "s12#1")) (.n (valf% «gkr_layer» «_loop0» "cur")) (.n (valf% «gkr_layer» «_loop0» "s12#0")), .load (.n (valf% «gkr_layer» «_loop0» "s12#1")) (.n (valf% «gkr_layer» «_loop0» "rd")) 4].all
      (topAtoms (glLoopBody p o)).contains = true := by
  decide +kernel

theorem find_vbg : coreProgram.find? fn_idx% «verify_bus_gkr» = some fn% «verify_bus_gkr» :=
  coreProgram_find?_nth (j := idx% «verify_bus_gkr») (by kernel_rfl) (by kernel_rfl)

theorem vbg_params : (fn% «verify_bus_gkr»).params = [.n (val% «verify_bus_gkr» "sp"), .n (val% «verify_bus_gkr» "cursor@1"), .n (val% «verify_bus_gkr» "g_bus_mu"), .n (val% «verify_bus_gkr» "zeta"), .n (val% «verify_bus_gkr» "tabs"), .n (val% «verify_bus_gkr» "stream")] := by
  kernel_rfl

theorem vbg_body : (fn% «verify_bus_gkr»).body = vbgPre ⧺ [.ret vbgRets] := by
  have h : LeanVM.Guest.Functions.stmtsEqb ((fn% «verify_bus_gkr»).body.drop ((fn% «verify_bus_gkr»).body.length - 1))
      [.ret vbgRets] = true := by
    decide +kernel
  conv_lhs => rw [← List.take_append_drop ((fn% «verify_bus_gkr»).body.length - 1) (fn% «verify_bus_gkr»).body]
  rw [LeanVM.Guest.Functions.stmtsEqb_sound h, ← List.dropLast_eq_take]
  rfl

theorem vbgPre_noRet : Stmt.noRetList vbgPre = true := by
  unfold vbgPre
  decide +kernel

theorem vbg_not_loop : (fn% «verify_bus_gkr»).loop = false := by decide +kernel

/-- **`verify_bus_gkr` calls `gkr_layers__L{o}` only at `vbgLsArgs`.** -/
theorem vbg_ls_sites : Res.sitesB (fun f args _ ↦ !([glcLsN 0, glcLsN 1].contains f) || args == vbgLsArgs)
    (fn% «verify_bus_gkr»).body = true := by
  decide +kernel

/-- `verify_bus_gkr`'s body around its dispatch on the depth's parity. -/
theorem vbg_split : (fn% «verify_bus_gkr»).body = (fn% «verify_bus_gkr»).body.take (pos% «verify_bus_gkr» "s31#0") ++
    .dispatch (.n (val% «verify_bus_gkr» "odd_g")) [glcLsN 0, glcLsN 1] vbgLsArgs [.n (val% «verify_bus_gkr» "done")] :: (fn% «verify_bus_gkr»).body.drop (pos% «verify_bus_gkr» "s32#0") := by
  have h : LeanVM.Guest.Functions.stmtsEqb ((fn% «verify_bus_gkr»).body.drop (pos% «verify_bus_gkr» "s31#0"))
      (.dispatch (.n (val% «verify_bus_gkr» "odd_g")) [glcLsN 0, glcLsN 1] vbgLsArgs [.n (val% «verify_bus_gkr» "done")] :: (fn% «verify_bus_gkr»).body.drop (pos% «verify_bus_gkr» "s32#0")) =
        true := by
    decide +kernel
  conv_lhs => rw [← List.take_append_drop (pos% «verify_bus_gkr» "s31#0") (fn% «verify_bus_gkr»).body]
  rw [LeanVM.Guest.Functions.stmtsEqb_sound h]

/-- Around the dispatch, `verify_bus_gkr` calls no `gkr_layers__L{o}`. -/
theorem vbg_split_sites :
    Res.sitesB (fun f _ _ ↦ !([glcLsN 0, glcLsN 1].contains f)) ((fn% «verify_bus_gkr»).body.take (pos% «verify_bus_gkr» "s31#0")) = true ∧
      Res.sitesB (fun f _ _ ↦ !([glcLsN 0, glcLsN 1].contains f)) ((fn% «verify_bus_gkr»).body.drop (pos% «verify_bus_gkr» "s32#0")) =
        true := by
  decide +kernel

/-- **The gkr callees' callers** (`Res.glCallers`). -/
theorem gl_callers_mem :
    (∀ o < 2, Res.glCallers.lookup (glcLsN o) = some [fn_idx% «verify_bus_gkr»] ∧
      Res.glCallers.lookup (glcLsLN o) = some [glcLsN o] ∧
      ∀ rr < 4, Res.glCallers.lookup (glcLastN rr o) = some [glcLsN o]) ∧
    ∀ p < 4, ∀ o < 2,
      Res.glCallers.lookup (glName p o) =
          some (glcLsLN o :: ((List.range 4).filter fun rr ↦ decide (p < rr)).map (glcLastN · o)) ∧
        Res.glCallers.lookup (glLoopName p o) = some [glName p o] := by
  decide +kernel

theorem not_loop_of {f : FnId} {fn : Fn} (h : notLoopB f = true) (hf : coreProgram.find? f = some fn) :
    fn.loop = false := by
  unfold notLoopB at h
  rw [hf] at h
  simpa using h

theorem loop_of {f : FnId} {fn : Fn} (h : loopB f = true) (hf : coreProgram.find? f = some fn) :
    fn.loop = true ∧ Res.endOfFn fn = some none ∧ f ∉ Stmt.blockCallees (loopBody fn) := by
  unfold loopB at h
  rw [hf] at h
  simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, fun hm ↦ ?_⟩
  simp [hm] at h3

/-- **Which of them are loops.** -/
theorem gl_loopsB :
    (∀ o < 2, notLoopB (glcLsN o) = true ∧ loopB (glcLsLN o) = true ∧ ∀ rr < 4, notLoopB (glcLastN rr o) = true) ∧
      ∀ p < 4, ∀ o < 2, notLoopB (glName p o) = true ∧ loopB (glLoopName p o) = true := by
  decide +kernel

/-- **The calls of `gkr_layers__L{o}`, its loop and `gkr_last_layers__L{r}_L{o}`.** -/
theorem gl_sites : ∀ o < 2,
    Res.sitesB (fun f args _ ↦ (f != glcLsLN o || args == [11, 3, 0, 1, 2, 5, 6, 7, 8].map .n) &&
      (List.range 4).all fun rr ↦ f != glcLastN rr o || args == [0, 1, 2, 3, 13, 5, 6, 7, 8].map .n)
      (glcLsBody o) = true ∧
    Res.sitesB (fun f args _ ↦ (List.range 4).all fun p ↦ f != glName p o || args == glLsLArgs p)
      (glcLsLBody o) = true ∧
    ∀ rr < 4, Res.sitesB (fun f args _ ↦ (List.range 4).all fun p ↦ f != glName p o || args == glLastArgs p)
      (glcLastBody rr o) = true := by
  decide +kernel

theorem glcPar9_eq : glcPar9 = [.n 0, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7, .n 8] := rfl

theorem glParams_eq : glParams = [.n (valf% «gkr_layer» "layers"), .n (valf% «gkr_layer» "rounds"), .n (valf% «gkr_layer» "gkr_pts"), .n (valf% «gkr_layer» "x_m"), .n (valf% «gkr_layer» "x_j"), .n (valf% «gkr_layer» "start_g"), .n (valf% «gkr_layer» "g_bus_mu"), .n (valf% «gkr_layer» "tabs"), .n (valf% «gkr_layer» "stream")] := rfl

theorem glcLs_sel {o : ℕ} (ho : o < 2) {i : ℕ} (h : [glcLsN 0, glcLsN 1][i]? = some (glcLsN o)) : i = o := by
  have hl : i < 2 := by
    have := (List.getElem?_eq_some_iff.mp h).1
    simpa using this
  interval_cases o <;> interval_cases i <;> first | rfl | (simp [glcLsN] at h)

/-! ## Dispatch -/

/-- **A call of a body's dispatch**: a call of one of its callees, named nowhere else, is the arm its
selector picks. -/
theorem pick_sel {σ : Val} {x : V} {args rets : List V} : ∀ (gs : List FnId) (j : ℕ),
    ∀ c ∈ calls (pick σ x args rets j gs).evs, ∃ i, gs[i]? = some c.f ∧ σ x = ofK (addressOfIndex (j + i))
  | [], _, c, h => by simp [pick, Out.evs, calls] at h
  | g0 :: gs, j, c, h => by
    unfold pick at h
    split_ifs at h with hx
    · simp only [Out.evs, calls, List.filterMap_cons, Ev.call?, List.filterMap_nil, List.mem_cons,
        List.not_mem_nil, or_false] at h
      subst h
      exact ⟨0, rfl, by rw [Nat.add_zero]; exact hx⟩
    · obtain ⟨i, hi, hσ⟩ := pick_sel gs (j + 1) c h
      exact ⟨i + 1, hi, by rw [hσ, Nat.add_assoc, Nat.add_comm 1 i]⟩

theorem walk_disp_sel {σ : Val} {A B : List Stmt} {x : V} {gs : List FnId} {args rets : List V}
    (hA : Res.sitesB (fun f _ _ ↦ !gs.contains f) A = true) (hB : Res.sitesB (fun f _ _ ↦ !gs.contains f) B = true)
    {es : List Ev} {vs : List V} (hw : walk σ (A ++ .dispatch x gs args rets :: B) = .ret es vs) {c : Call}
    (hc : c ∈ calls es) (hf : gs.contains c.f = true) :
    ∃ i, gs[i]? = some c.f ∧ σ x = ofK (addressOfIndex i) := by
  have hc' : c ∈ calls (walk σ (A ++ .dispatch x gs args rets :: B)).evs := by rw [hw]; exact hc
  rw [walk_append] at hc'
  rcases Out.calls_seq hc' with h | h
  · have := Res.walk_sites A hA c h
    simp at this
    exact absurd (by simpa using hf) this
  · rw [walk] at h
    rcases Out.calls_seq h with h | h
    · rw [walk1] at h
      obtain ⟨i, hi, hx⟩ := pick_sel gs 0 c h
      exact ⟨i, hi, by rw [hx, Nat.zero_add]⟩
    · have := Res.walk_sites B hB c h
      simp at this
      exact absurd (by simpa using hf) this


/-! ## The bodies -/

section Sem

theorem noRetList_append : ∀ (a b : List Stmt),
    Stmt.noRetList (a ++ b) = (Stmt.noRetList a && Stmt.noRetList b)
  | [], _ => by simp [Stmt.noRetList]
  | s :: a, b => by
    simp only [List.cons_append, Stmt.noRetList, noRetList_append a b, Bool.and_assoc]

theorem noRetList_flatMap {f : ℕ → List Stmt} (hf : ∀ i, Stmt.noRetList (f i) = true) :
    ∀ n, Stmt.noRetList ((List.range n).flatMap f) = true
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, noRetList_append, noRetList_flatMap hf n]
    simpa using hf n

theorem glcChain_noRet (o : ℕ) (hd : List V) (x0 c0 r : ℕ) : Stmt.noRetList (glcChain o hd x0 c0 r) = true := by
  unfold glcChain
  rw [← List.flatMap_def]
  refine noRetList_flatMap (fun p ↦ ?_) r
  unfold glcStep
  split <;> rfl

variable {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop}

/-- A block of `n` pieces without `ret`, held: each piece held. -/
theorem holds_flatMap {f : ℕ → List Stmt} (hf : ∀ i, Stmt.noRetList (f i) = true) :
    ∀ n, Stmt.HoldsList C rd σ ((List.range n).flatMap f) True kret →
      ∀ i < n, Stmt.HoldsList C rd σ (f i) True kret
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    rw [List.range_succ, List.flatMap_append, holdsList_append,
      holdsList_noRet _ (noRetList_flatMap hf n)] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact holds_flatMap hf n h.1 i hi
    · simpa using h.2

/-- **A chain of layer calls, held**: call `p` at `x_j = x·g^p`. -/
theorem glcChain_sound {o : ℕ} {hd : List V} {x0 c0 : ℕ} :
    ∀ r, Stmt.HoldsList C rd σ (glcChain o hd x0 c0 r) True kret →
      (∀ p < r, σ (.n (glcXj x0 c0 p)) = σ (.n x0) * gen ^ p) ∧
        ∀ p < r, C (glLayerName p o) (hd.map σ ++ [σ (.n x0) * gen ^ p, σ (.n 5), σ (.n 6), σ (.n 7), σ (.n 8)]) []
  | 0, _ => ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | r + 1, h => by
    have e : glcChain o hd x0 c0 (r + 1) = glcChain o hd x0 c0 r ++ glcStep o hd x0 c0 r := by
      simp [glcChain, List.range_succ]
    rw [e, holdsList_append, holdsList_noRet _ (glcChain_noRet o hd x0 c0 r)] at h
    obtain ⟨ih1, ih2⟩ := glcChain_sound r h.1
    have h2 := h.2
    unfold glcStep at h2
    have hx : σ (.n (glcXj x0 c0 r)) = σ (.n x0) * gen ^ r := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp [glcXj]
      · have hr0 : r ≠ 0 := by omega
        simp only [hr0, ↓reduceIte] at h2
        rw [holdsList_append] at h2
        simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h2
        obtain ⟨hc, hm, -⟩ := h2
        have hp := ih1 (r - 1) (by omega)
        rw [Functions.word_gen] at hc
        simp only [glcXj, hr0, ↓reduceIte]
        rw [hm, hc, hp, mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]
    have hcall : C (glLayerName r o) (hd.map σ ++ [σ (.n x0) * gen ^ r, σ (.n 5), σ (.n 6), σ (.n 7), σ (.n 8)]) [] := by
      rw [holdsList_append, holdsList_noRet _ (by split <;> rfl)] at h2
      simpa [Stmt.HoldsList, Stmt.Holds, hx] using h2.2
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
      · exact ih1 p hp
      · exact hx
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
      · exact ih2 p hp
      · exact hcall

/-- **`gkr_layers__L{o}`'s body**: the loop's call at `g^0` while `n_four ≠ 1`, and `m4 = n_four^4`. -/
theorem gls_holds {o : ℕ} (h : Stmt.HoldsList C rd σ (glcLsBody o) False kret) :
    σ (.n (valf% «gkr_layers» "s0#2")) = 1 ∧ σ (.n (valf% «gkr_layers» "s0#1")) = 1 + σ (.n (valf% «gkr_layers» "n_four")) ∧
      (σ (.n (valf% «gkr_layers» "s0#1")) ≠ 0 → C (glcLsLN o) [σ (.n (valf% «gkr_layers» "s0#2")), σ (.n (valf% «gkr_layers» "n_four")), σ (.n (valf% «gkr_layers» "layers")), σ (.n (valf% «gkr_layers» "rounds")), σ (.n (valf% «gkr_layers» "gkr_pts")), σ (.n (valf% «gkr_layers» "start_g")), σ (.n (valf% «gkr_layers» "g_bus_mu")),
        σ (.n (valf% «gkr_layers» "tabs")), σ (.n (valf% «gkr_layers» "stream"))] []) ∧
      σ (.n (valf% «gkr_layers» "m4")) = σ (.n (valf% «gkr_layers» "n_four")) * σ (.n (valf% «gkr_layers» "n_four")) * (σ (.n (valf% «gkr_layers» "n_four")) * σ (.n (valf% «gkr_layers» "n_four"))) := by
  simp only [glcLsBody, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at h
  obtain ⟨c9, a10, c11, -, hloop, m12, m13, -, -⟩ := h
  rw [LeanVM.Guest.Functions.word_one] at c9 c11
  refine ⟨c11, by rw [a10, c9], hloop, by rw [m13, m12]⟩

/-- **`gkr_layers__L{o}`'s loop's body**: its four layers at `x_j = x_m^4·g^p`. -/
theorem glsl_holds {o : ℕ} (h : Stmt.HoldsList C rd σ (glcLsLBody o) False kret) :
    σ (.n (valf% «gkr_layers» «_loop0» "x4")) = σ (.n (valf% «gkr_layers» «_loop0» "x_m")) * σ (.n (valf% «gkr_layers» «_loop0» "x_m")) * (σ (.n (valf% «gkr_layers» «_loop0» "x_m")) * σ (.n (valf% «gkr_layers» «_loop0» "x_m"))) ∧
      (∀ p < 4, σ (.n (glcXj 10 11 p)) = σ (.n (valf% «gkr_layers» «_loop0» "x4")) * gen ^ p) ∧
      ∀ p < 4, C (glName p o) [σ (.n (valf% «gkr_layers» «_loop0» "layers")), σ (.n (valf% «gkr_layers» «_loop0» "rounds")), σ (.n (valf% «gkr_layers» «_loop0» "gkr_pts")), σ (.n (valf% «gkr_layers» «_loop0» "x_m")), σ (.n (valf% «gkr_layers» «_loop0» "x4")) * gen ^ p, σ (.n (valf% «gkr_layers» «_loop0» "start_g")), σ (.n (valf% «gkr_layers» «_loop0» "g_bus_mu")),
        σ (.n (valf% «gkr_layers» «_loop0» "tabs")), σ (.n (valf% «gkr_layers» «_loop0» "stream"))] [] := by
  rw [glcLsLBody, holdsList_append, holdsList_append,
    holdsList_noRet _ (by rfl : Stmt.noRetList [.atom (.mul (.n (valf% «gkr_layers» «_loop0» "x4~0")) (.n (valf% «gkr_layers» «_loop0» "x_m")) (.n (valf% «gkr_layers» «_loop0» "x_m"))),
      .atom (.mul (.n (valf% «gkr_layers» «_loop0» "x4")) (.n (valf% «gkr_layers» «_loop0» "x4~0")) (.n (valf% «gkr_layers» «_loop0» "x4~0")))] = true),
    holdsList_noRet _ (glcChain_noRet ..)] at h
  obtain ⟨hpre, hch, -⟩ := h
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at hpre
  obtain ⟨m9, m10⟩ := hpre
  obtain ⟨hx, hcalls⟩ := glcChain_sound 4 hch
  exact ⟨by rw [m10, m9], hx, fun p hp ↦ by simpa using hcalls p hp⟩

/-- **`gkr_last_layers__L{r}_L{o}`'s body**: its `r` layers at `x_j = m4·g^p`. -/
theorem glast_holds {rr o : ℕ} (h : Stmt.HoldsList C rd σ (glcLastBody rr o) False kret) :
    (∀ p < rr, σ (.n (glcXj 4 9 p)) = σ (.n (valf% «gkr_last_layers» "m4")) * gen ^ p) ∧
      ∀ p < rr, C (glName p o) [σ (.n (valf% «gkr_last_layers» "layers")), σ (.n (valf% «gkr_last_layers» "rounds")), σ (.n (valf% «gkr_last_layers» "gkr_pts")), σ (.n (valf% «gkr_last_layers» "n_four")), σ (.n (valf% «gkr_last_layers» "m4")) * gen ^ p, σ (.n (valf% «gkr_last_layers» "start_g")), σ (.n (valf% «gkr_last_layers» "g_bus_mu")),
        σ (.n (valf% «gkr_last_layers» "tabs")), σ (.n (valf% «gkr_last_layers» "stream"))] [] := by
  rw [glcLastBody, holdsList_append, holdsList_noRet _ (glcChain_noRet ..)] at h
  obtain ⟨hx, hcalls⟩ := glcChain_sound rr h.1
  exact ⟨hx, fun p hp ↦ by simpa using hcalls p hp⟩

end Sem

/-! ## The slots along the layers -/

section Calls

variable {rd : Reader}

/-- **A layer's cursors**, at any reader: from the cursor `cur` of the slot of
`L = 2(4m + p) + 2 - o` (`LAYER_SLOTS = 6` words, the cursor at `1`, the round position at `5`), the
round record `i ≤ m` past the head (`ROUND_SLOTS = 3` words, the cursor at `1`) holds `cur·g^(8p + 32i)`,
and the next slot `cur·g^(4L + 12)`. -/
theorem gl_cursR {p o m : ℕ} (hp : p < 4) (ho : o < 2) (hm : m < 4) {layers rounds pts gmu tabs stream : E}
    (h : coreProgram.Rel rd (glName p o) [layers, rounds, pts, gen ^ m, gen ^ (4 * m + p), gen ^ (2 - o),
      gmu, tabs, stream] [])
    {cur : E} (hcur : LoadHolds rd layers (6 * (2 * (4 * m + p) + 2 - o) + 1) cur) :
    ∃ pos, LoadHolds rd layers (6 * (2 * (4 * m + p) + 2 - o) + 5) pos ∧
      (∀ i ≤ m, LoadHolds rd (rounds * pos) (3 * i + 1) (cur * gen ^ (8 * p + 32 * i))) ∧
      LoadHolds rd layers (6 * (2 * (4 * m + p) + 2 - o + 2) + 1)
        (cur * gen ^ (4 * (2 * (4 * m + p) + 2 - o) + 12)) := by
  rw [glName, glLayer_iff p o hp ho] at h
  obtain ⟨_, -, cur', hcur', hperm⟩ := h
  rw [permFrom_iff (pend := []) (by simp)] at hperm
  obtain ⟨_, -, _, -, _, -, _, -, pos, hpos, hloop⟩ := hperm
  set j := 4 * m + p with hjdef
  have eL : layers * sqE (sqE (gen ^ j * gen ^ j * gen ^ (2 - o)) * (gen ^ j * gen ^ j * gen ^ (2 - o))) =
      layers * gen ^ (6 * (2 * j + 2 - o)) := by
    rw [sqE_pow6, show 2 * j + 2 - o = j + j + (2 - o) by omega]; ring
  rw [eL] at hcur' hpos hloop
  rw [loadHolds_mul_gen_pow] at hcur' hpos
  obtain rfl := loadHolds_unique hcur hcur'
  -- the head's rounds, then the head record
  obtain ⟨_, _, -, -, -, -, -, -, hpostH⟩ := (gkLoopV_some_iff ..).mp hloop
  obtain ⟨_, -, -, hh1, -, -, hcall, _, -, tcur, htcur, _, -, htail⟩ := retRun_iff.mp hpostH
  rw [mulG_eq (by omega)] at hh1
  rw [sqE_pow3, ← pow_mul, loadHolds_mul_gen_pow, Nat.mul_comm m 3] at htcur
  -- the loop's iterations, each a record on
  have hall : ∀ i < m, ∃ qrow nqrow : E,
      GkRoundsOut 8 1 rd (rounds * pos * gen ^ (3 * i)) (qrow * gen ^ (8 * i)) (nqrow * gen ^ (8 * i)) := by
    intro i hi
    have hne : 1 + gen ^ m ≠ 0 := by
      intro h0
      have := gen_pow_inj (by omega) (by decide) ((e_add_eq_zero_iff.mp h0).symm.trans (pow_zero gen).symm)
      omega
    have hrun := hcall hne
    rw [← pow_zero gen] at hrun
    obtain ⟨m', -, hN, hit⟩ := glLoop_sound hp ho hrun
    have hmm : m ≤ m' := by
      by_contra hc
      have := gen_pow_inj (by omega) (by omega) hN
      omega
    exact ⟨_, _, hit i (Nat.zero_le _) (by omega)⟩
  have hrec : ∀ i ≤ m, LoadHolds rd (rounds * pos) (3 * i + 1) (cur * gen ^ (8 * p + 32 * i)) := by
    intro i hi
    induction i with
    | zero => simpa using hh1
    | succ i ih =>
      obtain ⟨_, _, _, c, _, _, _, -, hc, -, -, -, -, -, -, _, -, hc4, -⟩ := hall i (by omega)
      rw [loadHolds_mul_gen_pow] at hc hc4
      obtain rfl := loadHolds_unique hc (ih (by omega))
      rw [show 3 * (i + 1) + 1 = 3 * i + (3 * 1 + 1) by ring,
        show 8 * p + 32 * (i + 1) = 8 * p + 32 * i + 4 * 8 by ring, pow_add, ← mul_assoc]
      exact hc4
  obtain rfl := loadHolds_unique htcur (hrec m le_rfl)
  -- the tail's rounds and children, and the next slot
  rw [show 2 - o = (1 - o) + 1 by omega] at htail
  obtain ⟨_, _, -, -, -, -, -, _, -, -, hpostT⟩ := (gkLoopV_none_iff ..).mp htail
  obtain ⟨e0, -, e1, -, e2, -, e3, -, hk⟩ := oddPad_imp hpostT
  rw [permFrom_iff (pend := [(e0, Common.Transcript.dsObserve), (e1, Common.Transcript.dsObserve), (e2, Common.Transcript.dsObserve), (e3, Common.Transcript.dsObserve)]) (by simp),
    startOf_some] at hk
  obtain ⟨e4, -, e5, -, e6, -, e7, -, hk⟩ := hk
  rw [permFrom_iff (pend := [(e4, Common.Transcript.dsObserve), (e5, Common.Transcript.dsObserve), (e6, Common.Transcript.dsObserve), (e7, Common.Transcript.dsObserve)]) (by simp),
    startOf_some] at hk
  obtain ⟨e8, -, e9, -, e10, -, e11, -, -, hk⟩ := hk
  rw [permFrom_iff (pend := [(e8, Common.Transcript.dsObserve), (e9, Common.Transcript.dsObserve), (e10, Common.Transcript.dsObserve), (e11, Common.Transcript.dsObserve)]) (by simp),
    startOf_some, permFrom_iff (pend := []) (by simp), startOf_some] at hk
  obtain ⟨-, -, hret⟩ := hk
  obtain ⟨_, -, -, hc13, -⟩ := retRun_iff.mp hret
  rw [loadHolds_mul_gen_pow, Functions.word_two_pow (by omega)] at hc13
  refine ⟨pos, hpos, hrec, ?_⟩
  rw [show 6 * (2 * j + 2 - o + 2) + 1 = 6 * (2 * j + 2 - o) + 13 by omega,
    show 4 * (2 * j + 2 - o) + 12 = 8 * p + 32 * m + (4 * (2 - o) + 12) by omega, pow_add, ← mul_assoc]
  exact hc13

/-- **A layer's next slot**, from its call: `4L + 12` words past its own. -/
theorem gl_next {p o m : ℕ} (hp : p < 4) (ho : o < 2) (hm : m < 4) {layers rounds pts gmu tabs stream : E}
    (h : coreProgram.Rel rd (glName p o) [layers, rounds, pts, gen ^ m, gen ^ (4 * m + p), gen ^ (2 - o), gmu,
      tabs, stream] []) {cur : E} (hcur : LoadHolds rd layers (6 * (2 * (4 * m + p) + 2 - o) + 1) cur) :
    LoadHolds rd layers (6 * (2 * (4 * m + p) + 2 - o + 2) + 1)
      (cur * gen ^ (4 * (2 * (4 * m + p) + 2 - o) + 12)) := by
  obtain ⟨-, -, -, h⟩ := gl_cursR hp ho hm h hcur
  exact h

/-- **The slots along a chain of layers** `4m .. 4m + r`, each at most `140` words on. -/
theorem gl_slots {o m : ℕ} (ho : o < 2) (hm : m < 4) {layers rounds pts gmu tabs stream S : E} {q : ℕ}
    (r : ℕ) (hr : r ≤ 4)
    (hR : ∀ p < r, coreProgram.Rel rd (glName p o) [layers, rounds, pts, gen ^ m, gen ^ (4 * m + p),
      gen ^ (2 - o), gmu, tabs, stream] [])
    (h0 : LoadHolds rd layers (6 * (2 * (4 * m) + 2 - o) + 1) (S * gen ^ q)) :
    ∀ p ≤ r, ∃ q', LoadHolds rd layers (6 * (2 * (4 * m + p) + 2 - o) + 1) (S * gen ^ q') ∧
      q' ≤ q + 140 * p := by
  intro p hp
  induction p with
  | zero => exact ⟨q, by simpa using h0, by omega⟩
  | succ p ih =>
    obtain ⟨q', h', hq'⟩ := ih (by omega)
    have hn := gl_next (p := p) (by omega) ho hm (hR p (by omega)) h'
    refine ⟨q' + (4 * (2 * (4 * m + p) + 2 - o) + 12), ?_, by omega⟩
    rw [show 2 * (4 * m + (p + 1)) + 2 - o = 2 * (4 * m + p) + 2 - o + 2 by omega, pow_add, ← mul_assoc]
    exact hn

theorem gl_pow4 (m p : ℕ) : gen ^ m * gen ^ m * (gen ^ m * gen ^ m) * gen ^ p = gen ^ (4 * m + p) := by
  rw [glc_pow4, ← pow_add]

theorem gen_succ_add_ne {m n : ℕ} (hmn : m + 1 < n) (hn : n < 34) : gen ^ m * gen + gen ^ n ≠ 0 := by
  intro h0
  rw [← pow_succ] at h0
  have := gen_pow_inj (by omega) (by omega) (e_add_eq_zero_iff.mp h0)
  omega

/-- **An iteration of `gkr_layers__L{o}`'s loop** at `x_m = x`: its four layers at `x_j = x^4·g^p`,
and the next iteration while `x·g ≠ N`. -/
theorem glsl_step {o : ℕ} (ho : o < 2) (d : ℕ) (x : E) {N layers rounds pts start gmu tabs stream : E}
    (h : coreProgram.relN rd (d + 1) (glcLsLN o) (x :: [N, layers, rounds, pts, start, gmu, tabs, stream]) []) :
    (∀ p < 4, coreProgram.Rel rd (glName p o) [layers, rounds, pts, x, x * x * (x * x) * gen ^ p, start, gmu,
      tabs, stream] []) ∧
      (x * gen + N ≠ 0 → coreProgram.relN rd d (glcLsLN o)
        (x * gen :: [N, layers, rounds, pts, start, gmu, tabs, stream]) []) := by
  have e : glcLsLN o = glsLoopName o := by interval_cases o <;> rfl
  rw [e, glsLoop_iff o ho] at h
  obtain ⟨h1, -, h2, -⟩ := lsCalls_sound h
  exact ⟨fun p hp ↦ by simpa using relN_le_rel coreProgram d _ _ _ (h1 p hp), by rw [e]; exact h2⟩

/-- **The loop's run**: from `x_m = g^m` to `n_four = g^n`, the slot of layer `4m` to that of `4n`. -/
theorem glsl_run {o n : ℕ} (ho : o < 2) (hn : n < 4) {layers rounds pts gmu tabs stream S : E} :
    ∀ d m q, m < n → coreProgram.relN rd d (glcLsLN o)
      (gen ^ m :: [gen ^ n, layers, rounds, pts, gen ^ (2 - o), gmu, tabs, stream]) [] →
      LoadHolds rd layers (6 * (2 * (4 * m) + 2 - o) + 1) (S * gen ^ q) →
      ∃ q', LoadHolds rd layers (6 * (2 * (4 * n) + 2 - o) + 1) (S * gen ^ q') ∧ q' ≤ q + 560 * (n - m)
  | 0, _, _, _, h, _ => h.elim
  | d + 1, m, q, hmn, h, h0 => by
    obtain ⟨hL, hnext⟩ := glsl_step ho d (gen ^ m) h
    have hR : ∀ p < 4, coreProgram.Rel rd (glName p o) [layers, rounds, pts, gen ^ m, gen ^ (4 * m + p),
        gen ^ (2 - o), gmu, tabs, stream] [] := fun p hp ↦ by
      have := hL p hp
      rwa [gl_pow4] at this
    obtain ⟨q1, h1, hq1⟩ := gl_slots ho (by omega) 4 le_rfl hR h0 4 le_rfl
    rw [show 4 * m + 4 = 4 * (m + 1) by ring] at h1
    rcases Nat.lt_or_ge (m + 1) n with hlt | hge
    · have := hnext (gen_succ_add_ne hlt (by omega))
      rw [← pow_succ] at this
      obtain ⟨q', h', hq'⟩ := glsl_run ho hn d (m + 1) q1 hlt this h1
      exact ⟨q', h', by omega⟩
    · obtain rfl : n = m + 1 := by omega
      exact ⟨q1, h1, by omega⟩

end Calls

/-! ## `verify_bus_gkr`'s dispatch -/

theorem vbgArm_noRet_t : Stmt.noRetList (core% «verify_bus_gkr» s386_t) = true := by decide +kernel

theorem vbgArm_noRet_e : Stmt.noRetList (core% «verify_bus_gkr» s386_e) = true := by decide +kernel

/-- **`verify_bus_gkr`'s tables and root slot**: at `g_bus_mu = g^d`, `d < 33`, `odd_g = g^(d % 2)`,
`n_four = g^((d - 1) / 8)`, `rem_g = g^(((d - 1) / 2) % 4)`, `start_g = g^(2 - d % 2)`, and the root
slot, of `L = 2 - d % 2`, holding at `1` the cursor `14` or `8` words past the frame's. -/
theorem vbg_ls {μ : ℕ} (hμ : μ ≤ 32) (Lm : MemoryImage μ) {rd : Reader} (hrd : rd = Lm.read) {C : CallRel}
    {σ : Val} {kret : List E → Prop} (h : Stmt.HoldsList C rd σ vbgPre True kret) :
    ∃ d < 33, σ (.n (val% «verify_bus_gkr» "odd_g")) = gen ^ (d % 2) ∧ σ (.n (val% «verify_bus_gkr» "n_four")) = gen ^ ((d - 1) / 8) ∧
      σ (.n (val% «verify_bus_gkr» "rem_g")) = gen ^ (((d - 1) / 2) % 4) ∧ σ (.n (val% «verify_bus_gkr» "start_g")) = gen ^ (2 - d % 2) ∧
      LoadHolds rd (σ (.n (val% «verify_bus_gkr» "layers"))) (6 * (2 - d % 2) + 1)
        (σ (.n (val% «verify_bus_gkr» "cursor@1")) * gen ^ (if d % 2 = 0 then 14 else 8)) := by
  have hnr := vbgPre_noRet
  have a := fun n a heq => tb_holds_atom (C := C) (rd := rd) (σ := σ) (kret := kret) hnr h n a heq
  have c19 := a (pos% «verify_bus_gkr» "s3#0") (.const (.n (val% «verify_bus_gkr» "s3#0")) (word 4294967296 0)) (by decide +kernel)
  have rc := a (pos% «verify_bus_gkr» "s3#1") (.rangeCheck (.n (val% «verify_bus_gkr» "g_bus_mu")) (.n (val% «verify_bus_gkr» "s3#1")) (.n (val% «verify_bus_gkr» "s3#2")) (.n (val% «verify_bus_gkr» "s3#3")) (.n (val% «verify_bus_gkr» "s3#0"))) (by decide +kernel)
  simp only [Atom.Holds] at c19 rc
  rw [hrd] at rc
  obtain ⟨d, hd, hg⟩ := tb_rc_sound' hμ Lm (K := 33) (by omega) (by norm_num)
    (by rw [c19, show (4294967296 : ℕ) = 2 ^ 32 by norm_num, LeanVM.Guest.Functions.word_two_pow (by norm_num),
      gen_pow_eq_ofK]) rc.1 rc.2.1 rc.2.2
  -- the tables at `d`
  have htab : LoadHolds rd (σ (.n (val% «verify_bus_gkr» "depth_odd"))) d (gen ^ (d % 2)) ∧
      LoadHolds rd (σ (.n (val% «verify_bus_gkr» "four_bounds"))) d (gen ^ ((d - 1) / 8)) ∧
      LoadHolds rd (σ (.n (val% «verify_bus_gkr» "four_rem"))) d (gen ^ (((d - 1) / 2) % 4)) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · have c65 := a (pos% «verify_bus_gkr» "s17#0") (.const (.n (val% «verify_bus_gkr» "s17#0")) (word 1 0)) (by decide +kernel)
      have l65 := a ((pos% «verify_bus_gkr» "s17#0") + 1) (.load (.n (val% «verify_bus_gkr» "s17#0")) (.n (val% «verify_bus_gkr» "depth_odd")) 0) (by decide +kernel)
      have c68 := a (pos% «verify_bus_gkr» "s20#0") (.const (.n (val% «verify_bus_gkr» "s20#0")) (word 1 0)) (by decide +kernel)
      have l68 := a ((pos% «verify_bus_gkr» "s20#0") + 1) (.load (.n (val% «verify_bus_gkr» "s20#0")) (.n (val% «verify_bus_gkr» "four_bounds")) 0) (by decide +kernel)
      have c69 := a (pos% «verify_bus_gkr» "s21#0") (.const (.n (val% «verify_bus_gkr» "s21#0")) (word 1 0)) (by decide +kernel)
      have l69 := a ((pos% «verify_bus_gkr» "s21#0") + 1) (.load (.n (val% «verify_bus_gkr» "s21#0")) (.n (val% «verify_bus_gkr» "four_rem")) 0) (by decide +kernel)
      simp only [Atom.Holds] at c65 l65 c68 l68 c69 l69
      rw [LeanVM.Guest.Functions.word_one] at c65 c68 c69
      rw [c65] at l65
      rw [c68] at l68
      rw [c69] at l69
      simpa using And.intro l65 (And.intro l68 l69)
    · have hT := tb_holds_slice hnr h ((pos% «verify_bus_gkr» "s21#0") + 2) vbgTabB (by decide +kernel)
      unfold vbgTabB at hT
      have hi := holds_flatMap (fun _ ↦ rfl) 32 hT (d - 1) (by omega)
      simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at hi
      obtain ⟨t1, l1, t2, l2, t3, l3⟩ := hi
      rw [Nat.sub_add_cancel hd0] at t1 l1 l2 l3
      rw [t1, LeanVM.Guest.Functions.word_two_pow (by omega)] at l1
      rw [t2, LeanVM.Guest.Functions.word_two_pow (by omega)] at l2
      rw [t3, LeanVM.Guest.Functions.word_two_pow (by omega)] at l3
      exact ⟨l1, l2, l3⟩
  obtain ⟨tOdd, tFour, tRem⟩ := htab
  have m166 := a (pos% «verify_bus_gkr» "s23#0") (.mul (.n (val% «verify_bus_gkr» "odd_g~0")) (.n (val% «verify_bus_gkr» "depth_odd")) (.n (val% «verify_bus_gkr» "g_bus_mu"))) (by decide +kernel)
  have l167 := a (pos% «verify_bus_gkr» "s23#1") (.load (.n (val% «verify_bus_gkr» "odd_g")) (.n (val% «verify_bus_gkr» "odd_g~0")) 0) (by decide +kernel)
  have c168 := a (pos% «verify_bus_gkr» "s25#0") (.const (.n (val% «verify_bus_gkr» "start_g~0")) (word 4 0)) (by decide +kernel)
  have m168 := a (pos% «verify_bus_gkr» "s25#1") (.mul (.n (val% «verify_bus_gkr» "start_g~0")) (.n (val% «verify_bus_gkr» "start_g")) (.n (val% «verify_bus_gkr» "odd_g"))) (by decide +kernel)
  have m399 := a (pos% «verify_bus_gkr» "s28#0") (.mul (.n (val% «verify_bus_gkr» "n_four~0")) (.n (val% «verify_bus_gkr» "four_bounds")) (.n (val% «verify_bus_gkr» "g_bus_mu"))) (by decide +kernel)
  have l400 := a (pos% «verify_bus_gkr» "s28#1") (.load (.n (val% «verify_bus_gkr» "n_four")) (.n (val% «verify_bus_gkr» "n_four~0")) 0) (by decide +kernel)
  have m401 := a (pos% «verify_bus_gkr» "s29#0") (.mul (.n (val% «verify_bus_gkr» "rem_g~0")) (.n (val% «verify_bus_gkr» "four_rem")) (.n (val% «verify_bus_gkr» "g_bus_mu"))) (by decide +kernel)
  have l402 := a (pos% «verify_bus_gkr» "s29#1") (.load (.n (val% «verify_bus_gkr» "rem_g")) (.n (val% «verify_bus_gkr» "rem_g~0")) 0) (by decide +kernel)
  simp only [Atom.Holds] at m166 l167 c168 m168 m399 l400 m401 l402
  rw [m166, hg, LeanVM.Guest.Functions.loadHolds_mul_gen_pow, Nat.add_zero] at l167
  rw [m399, hg, LeanVM.Guest.Functions.loadHolds_mul_gen_pow, Nat.add_zero] at l400
  rw [m401, hg, LeanVM.Guest.Functions.loadHolds_mul_gen_pow, Nat.add_zero] at l402
  have e167 := LeanVM.Guest.Functions.loadHolds_unique l167 tOdd
  have e169 : σ (.n (val% «verify_bus_gkr» "start_g")) = gen ^ (2 - d % 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, LeanVM.Guest.Functions.word_two_pow (by norm_num)] at c168
    rw [c168, e167] at m168
    apply mul_right_cancel₀ (pow_ne_zero (d % 2) LeanVM.Guest.Value.gen_ne_zero)
    rw [← m168, ← pow_add, Nat.sub_add_cancel (by omega)]
  -- the root slot
  have m170 := a (pos% «verify_bus_gkr» "s26#0") (.mul (.n (val% «verify_bus_gkr» "nxt~0")) (.n (val% «verify_bus_gkr» "start_g")) (.n (val% «verify_bus_gkr» "start_g"))) (by decide +kernel)
  have m171 := a (pos% «verify_bus_gkr» "s26#1") (.mul (.n (val% «verify_bus_gkr» "nxt~1")) (.n (val% «verify_bus_gkr» "nxt~0")) (.n (val% «verify_bus_gkr» "start_g"))) (by decide +kernel)
  have m172 := a (pos% «verify_bus_gkr» "s26#2") (.mul (.n (val% «verify_bus_gkr» "nxt~2")) (.n (val% «verify_bus_gkr» "nxt~1")) (.n (val% «verify_bus_gkr» "nxt~1"))) (by decide +kernel)
  have m174 := a (pos% «verify_bus_gkr» "s26#3") (.mul (.n (val% «verify_bus_gkr» "nxt")) (.n (val% «verify_bus_gkr» "layers")) (.n (val% «verify_bus_gkr» "nxt~2"))) (by decide +kernel)
  have c175 := a (pos% «verify_bus_gkr» "s27#0") (.const (.n (val% «verify_bus_gkr» "s27#0")) (word 1 0)) (by decide +kernel)
  have a176 := a (pos% «verify_bus_gkr» "s27#1") (.add (.n (val% «verify_bus_gkr» "s27#1")) (.n (val% «verify_bus_gkr» "odd_g")) (.n (val% «verify_bus_gkr» "s27#0"))) (by decide +kernel)
  simp only [Atom.Holds] at m170 m171 m172 m174 c175 a176
  rw [LeanVM.Guest.Functions.word_one] at c175
  have e174 : σ (.n (val% «verify_bus_gkr» "nxt")) = σ (.n (val% «verify_bus_gkr» "layers")) * gen ^ (6 * (2 - d % 2)) := by
    rw [m174, m172, m171, m170, e169, ← pow_add, ← pow_add, ← pow_add]
    ring_nf
  have hi := tb_holds_slice hnr h ((pos% «verify_bus_gkr» "s27#1") + 1) [.ite (.n (val% «verify_bus_gkr» "s27#1")) (core% «verify_bus_gkr» s386_t)
    (core% «verify_bus_gkr» s386_e)] (by decide +kernel)
  simp only [Stmt.HoldsList] at hi
  rw [tb_holds_ite_noRet _ _ _ vbgArm_noRet_t vbgArm_noRet_e] at hi
  obtain ⟨⟨-, hfour, htwo⟩, -⟩ := hi
  refine ⟨d, hd, e167, LeanVM.Guest.Functions.loadHolds_unique l400 tFour, LeanVM.Guest.Functions.loadHolds_unique l402 tRem, e169, ?_⟩
  rw [← LeanVM.Guest.Functions.loadHolds_mul_gen_pow, ← e174]
  rcases Nat.mod_two_eq_zero_or_one d with h2 | h2
  · have h0 : σ (.n (val% «verify_bus_gkr» "s27#1")) = 0 := by rw [a176, c175, e167, h2, pow_zero, e_add_self]
    have hf := hfour h0
    have b := fun n a heq => tb_holds_atom (C := C) (rd := rd) (σ := σ) (kret := kret) vbgArm_noRet_t
      hf n a heq
    have c261 := b 73 (.const (.n (val% «verify_bus_gkr» "s27.e.s9#0")) (word 16384 0)) (by decide +kernel)
    have m262 := b 74 (.mul (.n (val% «verify_bus_gkr» "s27.e.s9#1")) (.n (val% «verify_bus_gkr» "cursor@1")) (.n (val% «verify_bus_gkr» "s27.e.s9#0"))) (by decide +kernel)
    have l262 := b 75 (.load (.n (val% «verify_bus_gkr» "s27.e.s9#1")) (.n (val% «verify_bus_gkr» "nxt")) 1) (by decide +kernel)
    simp only [Atom.Holds] at c261 m262 l262
    rw [show (16384 : ℕ) = 2 ^ 14 by norm_num, LeanVM.Guest.Functions.word_two_pow (by norm_num)] at c261
    rw [m262, c261] at l262
    simpa [h2] using l262
  · have hne : σ (.n (val% «verify_bus_gkr» "s27#1")) ≠ 0 := by
      rw [a176, c175, e167, h2, pow_one]
      intro h0
      have := gen_pow_inj (a := 1) (b := 0) (by omega) (by omega)
        ((pow_one gen).trans ((e_add_eq_zero_iff.mp h0).trans (pow_zero gen).symm))
      omega
    have hf := htwo hne
    have b := fun n a heq => tb_holds_atom (C := C) (rd := rd) (σ := σ) (kret := kret) vbgArm_noRet_e
      hf n a heq
    have c353 := b 42 (.const (.n (val% «verify_bus_gkr» "s27.t.s7#0")) (word 256 0)) (by decide +kernel)
    have m354 := b 43 (.mul (.n (val% «verify_bus_gkr» "s27.t.s7#1")) (.n (val% «verify_bus_gkr» "cursor@1")) (.n (val% «verify_bus_gkr» "s27.t.s7#0"))) (by decide +kernel)
    have l354 := b 44 (.load (.n (val% «verify_bus_gkr» "s27.t.s7#1")) (.n (val% «verify_bus_gkr» "nxt")) 1) (by decide +kernel)
    simp only [Atom.Holds] at c353 m354 l354
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, LeanVM.Guest.Functions.word_two_pow (by norm_num)] at c353
    rw [m354, c353] at l354
    simpa [h2] using l354

end

end LeanVM.Guest.EndExec
