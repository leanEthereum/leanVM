/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.ShapeQ

  The shape record at every honest instance of the functions under `lean_pcs_open` (`shapeQ_all`),
  carried down the honest tree from `lean_pcs_shape`'s call.
-/

module

public import LeanVM.Core.Memory.SizeTotal
import LeanVM.Guest.CoreMode.Fam.RefAll
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.ShapeDefs
public import LeanVM.Guest.EndExecCoreFn
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.Site
public import LeanVM.Guest.CoreMode.Fam.TermDefs
public import LeanVM.Guest.CoreMode.Fam.LoopDefs
import LeanVM.Guest.CoreMode.Fn.verify_bus_gkr.GlCaller
import LeanVM.Guest.CoreMode.Fam.LoopCtr
import LeanVM.Guest.EndExecW
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.lean_pcs_open
import LeanVM.Guest.Data.Consts
import LeanVM.Core.Value.Bits
import Mathlib.Tactic.Ring
import LeanVM.Guest.Program.LeanPcsOpeningProofs

/-!
# The shape record, carried down

`shapeQ_all`: `ShapeQ` at every honest instance, by `Res.insts_down` (`insts_all`). A step from a
caller to a callee (`shapeQ_step`) reads the callee's parameters off the caller's call site, a check
of the caller's body the kernel decides (`open_sites`, `loop0_sites`, `loop1_sites`, `level0_sites`, `level1_sites`,
`final_sites`):

* `lean_pcs_open` holds the record its dispatch's `lean_pcs_shape` wrote (`open_size`: the callee's relation,
  from the instance's valid tree, and `ShapeSound`). It passes `shape · g^LEAN_PCS_HEAD` to level `0` and
  to its loops, with the bound `shape[SH_MID] · g`, and `levels · last^LEAN_PCS_LS` with `shape[SH_YR]`
  to the final level.
* A loop passes `levels · xl^LEAN_PCS_LS` to its level, and itself on with its counter one step up, below
  its bound (`loop_ctr_lt`).
* A level passes the words it loads from its cells to its tree.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.LeanPcs LeanPcs
open LeanVM.Guest.B1 (loadHolds_unique)
open LeanVM.Core.Value (gen_pow_inj)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-! ## The call sites -/

/-- `lean_pcs_open`'s value `shape`, its record's buffer. -/
abbrev openShape : V := .n (val% «lean_pcs_open» "shape")

/-- The top-level atoms of `lean_pcs_open`. -/
noncomputable def openAtoms : List Atom := Res.topAtoms (fn% «lean_pcs_open»).body

/-- `lean_pcs_open` passes level `0` the record's cells past its head. -/
noncomputable def openLevelB (args : List V) : Bool :=
  match args[param% lean_pcs_level "ls"]? with
  | some a => prodIs openAtoms a openShape openShape 0 leanPcsHead
  | none => false

/-- `lean_pcs_open` enters a loop at the counter `g^j0`, the bound `shape[SH_MID] · g` and the record's
cells past its head. -/
noncomputable def openLoopB (j0 : ℕ) (args : List V) : Bool :=
  match args[0]?, args[1]?, args[3]? with
  | some a0, some a1, some a3 =>
    constIs openAtoms a0 j0 && loadMulIs openAtoms a1 openShape shMid 1 &&
      prodIs openAtoms a3 openShape openShape 0 leanPcsHead
  | _, _, _ => false

/-- `lean_pcs_open` passes the final level its cells, `LEAN_PCS_LS` times `shape[SH_MID] · g` past the head,
and `shape[SH_YR]`. -/
noncomputable def openFinalB (args : List V) : Bool :=
  match args[param% lean_pcs_final "ls"]?, args[param% lean_pcs_final "yrsel"]? with
  | some a, some y =>
    prodLoadIs openAtoms a openShape openShape shMid leanPcsLs
        (leanPcsHead + leanPcsLs) && loadIs openAtoms y openShape shYr
  | _, _ => false

/-- A loop of `lean_pcs_open` passes its level the cells `levels · xl^LEAN_PCS_LS`. -/
noncomputable def loopLevelB (fn : Fn) (k : ℕ) (args : List V) : Bool :=
  match args[k]? with
  | some a => prodIs (Res.topAtoms fn.body) a (.n 3) (.n 0) leanPcsLs 0
  | none => false

/-- A level passes its tree the queries, the cap's depth and the windows it loads from its cells
`ls`. -/
noncomputable def levelTreeB (fn : Fn) (ls : ℕ) (args : List V) : Bool :=
  match args[param% lean_pcs_tree "n_g"]?, args[param% lean_pcs_tree "capsel"]?,
      args[param% lean_pcs_tree "wsel"]? with
  | some a, some b, some c =>
    loadIs (Res.topAtoms fn.body) a (.n ls) lsQ && loadIs (Res.topAtoms fn.body) b (.n ls) lsCap &&
      loadIs (Res.topAtoms fn.body) c (.n ls) lsW
  | _, _, _ => false

end

public section

theorem open_disp : scanDisp (fun x fs args _ ↦ Memory.vBeq x (.n (param% lean_pcs_open "nsel")) &&
    decide (fs = shapeFns) && args == [openShape]) (fn% «lean_pcs_open»).body = true := by
  decide +kernel

theorem open_sites : Res.sitesB (fun f args _ ↦
    (f != fn_idx% «lean_pcs_level__L1_L6» || openLevelB args) &&
    (f != fn_idx% «lean_pcs_open_loop0» || openLoopB 1 args) &&
      (f != fn_idx% «lean_pcs_open_loop1» || openLoopB 0 args) &&
          (f != fn_idx% «lean_pcs_final» || openFinalB args))
    (fn% «lean_pcs_open»).body = true := by
  decide +kernel

theorem loop0_sites : Res.sitesB (fun f args _ ↦ f != fn_idx% «lean_pcs_level__L0_L5» ||
    loopLevelB (fn% «lean_pcs_open_loop0») (param% lean_pcs_level "ls") args)
        (fn% «lean_pcs_open_loop0»).body = true := by
  decide +kernel

theorem loop1_sites : Res.sitesB (fun f args _ ↦ f != fn_idx% «lean_pcs_glued» ||
    loopLevelB (fn% «lean_pcs_open_loop1») (param% lean_pcs_glued "ls") args)
        (fn% «lean_pcs_open_loop1»).body = true := by
  decide +kernel

theorem level1_sites : Res.sitesB (fun f args _ ↦ f != fn_idx% «lean_pcs_tree__L1_L6» ||
    levelTreeB (fn% «lean_pcs_level__L1_L6») (param% lean_pcs_level "ls") args)
        (fn% «lean_pcs_level__L1_L6»).body = true := by
  decide +kernel

theorem level0_sites : Res.sitesB (fun f args _ ↦ f != fn_idx% «lean_pcs_tree__L0_L5» ||
    levelTreeB (fn% «lean_pcs_level__L0_L5») (param% lean_pcs_level "ls") args)
        (fn% «lean_pcs_level__L0_L5»).body = true := by
  decide +kernel

theorem final_sites : Res.sitesB (fun f args _ ↦ f != fn_idx% «lean_pcs_tree__L0_L5» ||
    levelTreeB (fn% «lean_pcs_final») (param% lean_pcs_final "ls") args) (fn% «lean_pcs_final»).body = true := by
  decide +kernel

/-- The callers of the functions the record is carried to (`Own.lean_pcs_shape.glCallers`). -/
theorem shape_callers :
    Res.glCallers.lookup fn_idx% «lean_pcs_open_loop0» = some [fn_idx% «lean_pcs_open»] ∧
    Res.glCallers.lookup fn_idx% «lean_pcs_open_loop1» = some [fn_idx% «lean_pcs_open»] ∧
    Res.glCallers.lookup fn_idx% «lean_pcs_level__L1_L6» = some [fn_idx% «lean_pcs_open»] ∧
    Res.glCallers.lookup fn_idx% «lean_pcs_level__L0_L5» = some [fn_idx% «lean_pcs_open_loop0»] ∧
    Res.glCallers.lookup fn_idx% «lean_pcs_glued» = some [fn_idx% «lean_pcs_open_loop1»] ∧
    Res.glCallers.lookup fn_idx% «lean_pcs_final» = some [fn_idx% «lean_pcs_open»] ∧
    Res.glCallers.lookup fn_idx% «lean_pcs_tree__L1_L6» = some [fn_idx% «lean_pcs_level__L1_L6»] ∧
    Res.glCallers.lookup fn_idx% «lean_pcs_tree__L0_L5» =
        some [fn_idx% «lean_pcs_level__L0_L5», fn_idx% «lean_pcs_final»] := by
  decide +kernel

/-- The two loops of `lean_pcs_open`: loop helpers ended by their bound, their parameters, no call of
themselves but the tail's. -/
theorem open_loops :
    ((fn% «lean_pcs_open_loop0»).loop = true ∧ Res.endOfFn fn% «lean_pcs_open_loop0» = some none ∧
      (fn% «lean_pcs_open_loop0»).params = [.n 0, .n 1, .n 2, .n 3, .n 4, .n 5] ∧
      fn_idx% «lean_pcs_open_loop0» ∉ Stmt.blockCallees (loopBody fn% «lean_pcs_open_loop0»)) ∧
    ((fn% «lean_pcs_open_loop1»).loop = true ∧ Res.endOfFn fn% «lean_pcs_open_loop1» = some none ∧
      (fn% «lean_pcs_open_loop1»).params = [.n 0, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6] ∧
      fn_idx% «lean_pcs_open_loop1» ∉ Stmt.blockCallees (loopBody fn% «lean_pcs_open_loop1»)) := by
  decide +kernel

/-- The other functions: no loop helpers, and where the parameters the record is carried at sit. -/
theorem shape_params :
    ((fn% «lean_pcs_open»).loop = false ∧ (fn% «lean_pcs_level__L1_L6»).loop = false ∧
      (fn% «lean_pcs_level__L0_L5»).loop = false ∧ (fn% «lean_pcs_final»).loop = false ∧
          (fn% «lean_pcs_glued»).loop = false ∧
      (fn% «lean_pcs_tree__L1_L6»).loop = false ∧ (fn% «lean_pcs_tree__L0_L5»).loop = false) ∧
    ((fn% «lean_pcs_level__L1_L6»).params[param% lean_pcs_level "ls"]? = some (.n (param% lean_pcs_level "ls")) ∧
      (fn% «lean_pcs_level__L0_L5»).params[param% lean_pcs_level "ls"]? = some (.n (param% lean_pcs_level "ls")) ∧
      (fn% «lean_pcs_glued»).params[param% lean_pcs_glued "ls"]? = some (.n (param% lean_pcs_glued "ls")) ∧
      (fn% «lean_pcs_final»).params[param% lean_pcs_final "ls"]? = some (.n (param% lean_pcs_final "ls")) ∧
      (fn% «lean_pcs_final»).params[param% lean_pcs_final "yrsel"]? = some (.n (param% lean_pcs_final "yrsel"))) ∧
    ((fn% «lean_pcs_tree__L1_L6»).params[param% lean_pcs_tree "n_g"]? = some (.n (param% lean_pcs_tree "n_g")) ∧
      (fn% «lean_pcs_tree__L1_L6»).params[param% lean_pcs_tree "capsel"]? =
          some (.n (param% lean_pcs_tree "capsel")) ∧
      (fn% «lean_pcs_tree__L1_L6»).params[param% lean_pcs_tree "wsel"]? =
          some (.n (param% lean_pcs_tree "wsel"))) ∧
    ((fn% «lean_pcs_tree__L0_L5»).params[param% lean_pcs_tree "n_g"]? = some (.n (param% lean_pcs_tree "n_g")) ∧
      (fn% «lean_pcs_tree__L0_L5»).params[param% lean_pcs_tree "capsel"]? =
          some (.n (param% lean_pcs_tree "capsel")) ∧
      (fn% «lean_pcs_tree__L0_L5»).params[param% lean_pcs_tree "wsel"]? =
          some (.n (param% lean_pcs_tree "wsel"))) := by
  decide +kernel

/-! ## The record's cells -/

section

variable {rd : Reader}

theorem LevelAt.shape {ls : E} {n l : ℕ} (h : LevelAt rd ls n l) :
    leanPcsMinVars ≤ n ∧ n ≤ leanPcsMaxVars ∧ l < levelCount n ∧ LevelShapeAt rd ls n l := by
  obtain ⟨shape, ⟨h1, h2, -, h3⟩, hl, rfl⟩ := h
  exact ⟨h1, h2, hl, h3 l hl⟩

theorem levelShape_q {ls : E} {n l : ℕ} (h : LevelShapeAt rd ls n l) :
    LoadHolds rd ls lsQ (gen ^ levelQueries n l) := by
  obtain ⟨h, -⟩ := h
  exact h

/-- A level's windows and cap depth, as its cells hold them. -/
theorem levelShape_rest {ls : E} {n l : ℕ} (h : LevelShapeAt rd ls n l) :
    LoadHolds rd ls lsW (gen ^ (levelWindows n l - 1)) ∧
      LoadHolds rd ls lsCap (gen ^ (levelCapDepth n l - leanPcsCapMin)) := by
  obtain ⟨-, -, -, -, -, -, hw, hcap, -⟩ := h
  exact ⟨hw, hcap⟩

theorem levelShape_cap {ls : E} {n l : ℕ} (h : LevelShapeAt rd ls n l) :
    LoadHolds rd ls lsCap (gen ^ (levelCapDepth n l - leanPcsCapMin)) := (levelShape_rest h).2

theorem levelShape_w {ls : E} {n l : ℕ} (h : LevelShapeAt rd ls n l) :
    LoadHolds rd ls lsW (gen ^ (levelWindows n l - 1)) := (levelShape_rest h).1

/-- The levels of a size the guest opens: at least two, at most six. -/
theorem SizeAt.levels {shape : E} {n : ℕ} (h : SizeAt rd shape n) :
    2 ≤ levelCount n ∧ levelCount n ≤ 6 := by
  obtain ⟨h16, h32, -⟩ := h
  exact levelCount_bounds h16 h32

/-- The head of the record of a size: its levels less two and its final polynomial's variables less
one. -/
theorem SizeAt.head {shape : E} {n : ℕ} (h : SizeAt rd shape n) :
    LoadHolds rd shape shMid (gen ^ (levelCount n - 2)) ∧
        LoadHolds rd shape shYr (gen ^ (residualVars n - 1)) := by
  obtain ⟨-, -, ⟨h1, h2, -⟩, -⟩ := h
  exact ⟨h1, h2⟩

end

/-! ## A call of an honest instance (`KidCtx`) -/

section

variable {r : PRef} {I J : Inst} {fI : FnId} {σI : Val} {fnI : Fn} {es : List Ev}
    {vs : List V} {c : Call}

theorem KidCtx.hc (K : KidCtx r I J fI σI fnI es vs c) : c ∈ calls es := by
  obtain ⟨i, hi⟩ := K.hci
  exact List.mem_of_getElem? hi

theorem KidCtx.callee (K : KidCtx r I J fI σI fnI es vs c) {g : FnId} {σ : Val} {bufs : List ℕ}
    {kids : List Tree} (hJt : J.t = .node g σ bufs kids) : c.f = g := by
  rw [← K.hname, hJt]
  rfl

/-- The callee's parameter words are the call's argument words. -/
theorem KidCtx.words (K : KidCtx r I J fI σI fnI es vs c) {g : FnId} {σ : Val} {bufs : List ℕ}
    {kids : List Tree} (hJt : J.t = .node g σ bufs kids) {fn : Fn}
    (hfn : coreProgram.find? g = some fn) {k : ℕ} {v a : V} (hv : fn.params[k]? = some v)
    (ha : c.args[k]? = some a) : σ v = σI a := by
  obtain ⟨fn', hfn', hpar⟩ := kid_fn hJt K.hval K.hph
  obtain rfl : fn = fn' := Option.some.inj (hfn.symm.trans hfn')
  have := congrArg (·[k]?) hpar
  simpa only [List.getElem?_map, hv, ha, Option.map_some, Option.some.injEq] using this

/-- The caller of a callee that is no loop helper and has one caller. -/
theorem KidCtx.caller (K : KidCtx r I J fI σI fnI es vs c) {g A : FnId} {fnG : Fn}
    (hcf : c.f = g) (hL : Res.glCallers.lookup g = some [A]) (hg : coreProgram.find? g = some fnG)
    (hloop : fnG.loop = false) : fI = A := by
  rcases gl_caller K.hfI K.hw K.hc hL hcf with h | ⟨rfl, hl⟩
  · exact List.mem_singleton.mp h
  · obtain rfl := Option.some.inj (K.hfI.symm.trans hg)
    rw [hloop] at hl
    cases hl

/-- The caller's function is the program's. -/
theorem KidCtx.fn (K : KidCtx r I J fI σI fnI es vs c) {fn : Fn}
    (h : coreProgram.find? fI = some fn) : fnI = fn :=
  Option.some.inj (K.hfI.symm.trans h)

/-- **The call is at a site of its caller's body**: what the body's check holds of the arguments of
every call of `g`, it holds of a call of `g`. -/
theorem KidCtx.site (K : KidCtx r I J fI σI fnI es vs c) {g : FnId} {P : List V → Bool}
    (hs : Res.sitesB (fun f args _ ↦ f != g || P args) fnI.body = true) (hcf : c.f = g) :
    P c.args = true := by
  have h := Res.calls_sites hs K.hw c K.hc
  rwa [hcf, bne_self_eq_false, Bool.false_or] at h

theorem KidCtx.atoms (K : KidCtx r I J fI σI fnI es vs c) :
    ∀ a ∈ Res.topAtoms fnI.body, a.Holds r.img.read σI :=
  atoms_hold K.hw K.hh

end

/-! ## `lean_pcs_open` -/

/-- **`lean_pcs_open` holds the shape record of its size**: its dispatch entered `lean_pcs_shape__L{i}` on
`shape`, `i` its size selector's exponent. -/
theorem open_size (hS : ShapeSound) {r : PRef} (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T) {σ : Val} {bufs : List ℕ}
    {kids : List Tree} (ht : I.t = .node fn_idx% «lean_pcs_open» σ bufs kids) :
    ∃ n, SizeAt r.img.read (σ openShape) n ∧ σ (.n (param% lean_pcs_open "nsel")) = gen ^
    (n - leanPcsMinVars) := by
  obtain ⟨args, rets, hv⟩ := inst_valid' hr hI ht
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hk⟩ := hv
  obtain rfl : fn = fn% «lean_pcs_open» := Option.some.inj (hf.symm.trans (find% «lean_pcs_open»))
  obtain ⟨x, fs, as, rs, hp, j, hj, hx, hev⟩ := scanDisp_sound open_disp hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  obtain ⟨⟨hxn, rfl⟩, rfl⟩ := hp
  obtain rfl := Memory.vBeq_iff.mp hxn
  have hrel := Tree.KidsValid.rel σ kids (calls es) hk _ (mem_calls_of_call hev) rfl
  have hsh :=
      hS j hj r.img.read (σ openShape) (rs.map σ) (by rw [List.getD_eq_getElem _ _ hj]; exact hrel)
  have h17 : shapeFns.length = 17 := rfl
  rw [h17] at hj
  exact ⟨leanPcsMinVars + j, ⟨Nat.le_add_right _ _, by show 16 + j ≤ 32; omega, hsh⟩, by
    rw [hx, Nat.add_sub_cancel_left, Value.gen_pow_eq_ofK]⟩

/-! ### The words it passes

What `lean_pcs_open`'s call sites say of the arguments of level `0` and of a loop (`open_sites`), as
words, on a valuation its atoms hold at. -/

section

variable {rd : Reader} {σ : Val} {args : List V}

/-- **`lean_pcs_open` passes level `0`** the record's cells past its head. -/
theorem openLevel_words (hat : ∀ a ∈ openAtoms, a.Holds rd σ) (hb : openLevelB args = true) :
    ∃ a, args[param% lean_pcs_level "ls"]? = some a ∧ σ a = σ openShape * gen ^ leanPcsHead := by
  unfold openLevelB at hb
  split at hb
  · rename_i a ha
    exact ⟨a, ha, by rw [prodIs_sound hb hat, pow_zero, mul_one]⟩
  · cases hb

/-- **`lean_pcs_open` enters a loop** at the counter `g^j0`, `j0 < 64`, with the bound `g^(levels - 1)`
and the record's cells past its head. -/
theorem openLoop_words (hat : ∀ a ∈ openAtoms, a.Holds rd σ) {n : ℕ}
    (hsz : SizeAt rd (σ openShape) n) {j0 : ℕ} (hb : openLoopB j0 args = true) :
    ∃ a0 a1 a3, args[0]? = some a0 ∧ args[1]? = some a1 ∧ args[3]? = some a3 ∧ j0 < 64 ∧
      σ a0 = gen ^ j0 ∧ σ a1 = gen ^ (levelCount n - 1) ∧ σ a3 = σ openShape * gen ^ leanPcsHead := by
  have hlv := (SizeAt.levels hsz).1
  unfold openLoopB at hb
  split at hb
  · rename_i a0 a1 a3 e0 e1 e3
    simp only [Bool.and_eq_true] at hb
    obtain ⟨⟨hc0, hc1⟩, hc3⟩ := hb
    obtain ⟨w, hw1, hw2⟩ := loadMulIs_sound hc1 hat
    refine ⟨a0, a1, a3, e0, e1, e3, ?_, constIs_sound hc0 hat, ?_, ?_⟩
    · unfold constIs at hc0
      rw [Bool.and_eq_true] at hc0
      simpa only [Nat.blt_eq] using hc0.1
    · rw [hw2, loadHolds_unique hw1 (SizeAt.head hsz).1, ← pow_add]
      congr 1
      omega
    · rw [prodIs_sound hc3 hat, pow_zero, mul_one]
  · cases hb

end

/-! ### Its calls -/

section

variable {r : PRef} {I J : Inst} {σI : Val} {fnI : Fn} {es : List Ev} {vs : List V} {c : Call}

/-- The four sites of `lean_pcs_open`, at a call of it: what it passes each callee. -/
theorem open_site (K : KidCtx r I J fn_idx% «lean_pcs_open» σI fnI es vs c) :
    (c.f = fn_idx% «lean_pcs_level__L1_L6» → openLevelB c.args = true) ∧
    (c.f = fn_idx% «lean_pcs_open_loop0» → openLoopB 1 c.args = true) ∧
    (c.f = fn_idx% «lean_pcs_open_loop1» → openLoopB 0 c.args = true) ∧
    (c.f = fn_idx% «lean_pcs_final» → openFinalB c.args = true) := by
  obtain rfl := K.fn (find% «lean_pcs_open»)
  have hs := Res.calls_sites open_sites K.hw c K.hc
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rwa [h, bne_self_eq_false, Bool.false_or] at h1
  · rwa [h, bne_self_eq_false, Bool.false_or] at h2
  · rwa [h, bne_self_eq_false, Bool.false_or] at h3
  · rwa [h, bne_self_eq_false, Bool.false_or] at h4

/-- `lean_pcs_open`'s atoms, at a call of it. -/
theorem open_atoms (K : KidCtx r I J fn_idx% «lean_pcs_open» σI fnI es vs c) :
    ∀ a ∈ openAtoms, a.Holds r.img.read σI := by
  obtain rfl := K.fn (find% «lean_pcs_open»)
  exact K.atoms

variable {n : ℕ} {σ : Val} {bufs : List ℕ} {kids : List Tree}

/-- **`lean_pcs_open` enters a loop** at the counter `g^j0`, on its record. -/
theorem open_loop (hr : r.Ok) (K : KidCtx r I J fn_idx% «lean_pcs_open» σI fnI es vs c)
    (hsz : SizeAt r.img.read (σI openShape) n) {j0 : ℕ} (hb : openLoopB j0 c.args = true)
    {g : FnId} {fn : Fn} (hfn : coreProgram.find? g = some fn) {rest : List V}
    (hps : fn.params = .n 0 :: .n 1 :: .n 2 :: .n 3 :: rest) (hl : fn.loop = true)
    (he : Res.endOfFn fn = some none) (hJt : J.t = .node g σ bufs kids) :
    LoopAt r.img.read σ n j0 := by
  obtain ⟨a0, a1, a3, e0, e1, e3, hj64, w0, w1, w3⟩ := openLoop_words (open_atoms K) hsz hb
  have hlv := SizeAt.levels hsz
  have h0 : σ (.n 0) = gen ^ j0 := (K.words hJt hfn (k := 0) (by rw [hps]; rfl) e0).trans w0
  have h1 : σ (.n 1) = gen ^ (levelCount n - 1) :=
    (K.words hJt hfn (k := 1) (by rw [hps]; rfl) e1).trans w1
  obtain ⟨j, hj, hj0⟩ :=
      loop_ctr_lt hr K.hJ hJt hfn hl he (rest := .n 2 :: .n 3 :: rest) hps h1 (by omega)
  have hjj : j0 = j := gen_pow_inj (by omega) (by omega) (h0.symm.trans hj0)
  exact ⟨σI openShape, hsz, by omega, h0, h1,
    (K.words hJt hfn (k := 3) (by rw [hps]; rfl) e3).trans w3⟩

/-- **`lean_pcs_open` passes level `0`** its row of the record. -/
theorem open_level (K : KidCtx r I J fn_idx% «lean_pcs_open» σI fnI es vs c)
    (hsz : SizeAt r.img.read (σI openShape) n)
    (hJt : J.t = .node fn_idx% «lean_pcs_level__L1_L6» σ bufs kids) :
    LevelAt r.img.read (σ (.n (param% lean_pcs_level "ls"))) n 0 := by
  obtain ⟨-, ⟨hpl1, -⟩, -⟩ := shape_params
  obtain ⟨a, ha, ea⟩ := openLevel_words (open_atoms K) ((open_site K).1 (K.callee hJt))
  refine ⟨σI openShape, hsz, by have := (SizeAt.levels hsz).1; omega, ?_⟩
  rw [K.words hJt (find% «lean_pcs_level__L1_L6») hpl1 ha, ea, levelShapePtr, Nat.mul_zero,
    Nat.add_zero]

/-- **`lean_pcs_open` passes the final level** the record's last row and the final polynomial's
variables less one. -/
theorem open_final (K : KidCtx r I J fn_idx% «lean_pcs_open» σI fnI es vs c)
    (hsz : SizeAt r.img.read (σI openShape) n)
    (hJt : J.t = .node fn_idx% «lean_pcs_final» σ bufs kids) :
    LevelAt r.img.read (σ (.n (param% lean_pcs_final "ls"))) n (levelCount n - 1) ∧
      σ (.n (param% lean_pcs_final "yrsel")) = gen ^ (residualVars n - 1) := by
  obtain ⟨-, ⟨-, -, -, hpf, hpy⟩, -⟩ := shape_params
  have hat := open_atoms K
  have hlv := (SizeAt.levels hsz).1
  have hb := (open_site K).2.2.2 (K.callee hJt)
  unfold openFinalB at hb
  split at hb
  · rename_i a y ha hy
    simp only [Bool.and_eq_true] at hb
    obtain ⟨hb1, hb2⟩ := hb
    obtain ⟨w, hw1, hw2⟩ := prodLoadIs_sound hb1 hat
    obtain ⟨m, hm⟩ : ∃ m, levelCount n = m + 2 := ⟨levelCount n - 2, by omega⟩
    refine ⟨⟨σI openShape, hsz, by omega, ?_⟩, ?_⟩
    · rw [K.words hJt (find% «lean_pcs_final») hpf ha, hw2, loadHolds_unique hw1 (SizeAt.head hsz).1,
        levelShapePtr, hm]
      simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 from rfl]
      ring
    · rw [K.words hJt (find% «lean_pcs_final») hpy hy]
      exact loadHolds_unique (loadIs_sound hb2 hat) (SizeAt.head hsz).2
  · cases hb

end

/-! ## The steps -/

section

variable {r : PRef} {I J : Inst} {fI : FnId} {σI : Val} {fnI : Fn} {es : List Ev}
    {vs : List V} {c : Call}

/-- A loop of `lean_pcs_open` enters itself again one level up. -/
theorem loop_again (hr : r.Ok) (K : KidCtx r I J fI σI fnI es vs c)
    (hfI : coreProgram.find? fI = some fnI) {rest : List V}
    (hps : fnI.params = .n 0 :: .n 1 :: .n 2 :: .n 3 :: rest) (hl : fnI.loop = true)
    (he : Res.endOfFn fnI = some none) (hnc : fI ∉ Stmt.blockCallees (loopBody fnI)) {n l : ℕ}
    (hQ : LoopAt r.img.read σI n l) {σ : Val} {bufs : List ℕ} {kids : List Tree}
    (hJt : J.t = .node fI σ bufs kids) : LoopAt r.img.read σ n (l + 1) := by
  obtain ⟨shape, hsz, hlt, h0, h1, h3⟩ := hQ
  obtain ⟨i, hci⟩ := K.hci
  obtain ⟨p0, prest, i0, hps', hargs, hi0, -⟩ := loop_tail hfI hl hnc K.hw K.hh hci (K.callee hJt)
  rw [hps] at hps'
  obtain ⟨rfl, rfl⟩ := List.cons.inj hps'
  have w0 : σ (.n 0) = σI i0 := K.words hJt hfI (k := 0) (by rw [hps]; rfl) (by rw [hargs]; rfl)
  have w1 : σ (.n 1) = σI (.n 1) := K.words hJt hfI (k := 1) (by rw [hps]; rfl) (by rw [hargs]; rfl)
  have w3 : σ (.n 3) = σI (.n 3) := K.words hJt hfI (k := 3) (by rw [hps]; rfl) (by rw [hargs]; rfl)
  have h0' : σ (.n 0) = gen ^ (l + 1) := by
    rw [w0, hi0, h0, ← Value.gen_pow_eq_ofK, pow_one, pow_succ]
  have hlv := SizeAt.levels hsz
  obtain ⟨j, hj, hj0⟩ :=
      loop_ctr_lt hr K.hJ hJt hfI hl he (rest := .n 2 :: .n 3 :: rest) hps (w1.trans h1) (by omega)
  have hjj : l + 1 = j := gen_pow_inj (by omega) (by omega) (h0'.symm.trans hj0)
  exact ⟨shape, hsz, by omega, h0', w1.trans h1, w3.trans h3⟩

/-- A loop of `lean_pcs_open` passes its level the level's cells. -/
theorem loop_level (K : KidCtx r I J fI σI fnI es vs c) {k : ℕ}
    (hb : loopLevelB fnI k c.args = true) {n l : ℕ} (hQ : LoopAt r.img.read σI n l) {g : FnId}
    {fn : Fn} (hfn : coreProgram.find? g = some fn) (hv : fn.params[k]? = some (.n k)) {σ : Val}
    {bufs : List ℕ} {kids : List Tree} (hJt : J.t = .node g σ bufs kids) :
    LevelAt r.img.read (σ (.n k)) n l := by
  obtain ⟨shape, hsz, hlt, h0, -, h3⟩ := hQ
  unfold loopLevelB at hb
  split at hb
  · rename_i a ha
    refine ⟨shape, hsz, by omega, ?_⟩
    rw [K.words hJt hfn hv ha, prodIs_sound hb K.atoms, h3, h0, levelShapePtr]
    ring
  · cases hb

/-- A level passes its tree its row's queries, cap depth and windows. -/
theorem level_tree (K : KidCtx r I J fI σI fnI es vs c) {ls : ℕ}
    (hb : levelTreeB fnI ls c.args = true) {n l : ℕ}
    (hQ : LevelAt r.img.read (σI (.n ls)) n l) {g : FnId} {fn : Fn}
    (hfn : coreProgram.find? g = some fn)
    (hv : fn.params[param% lean_pcs_tree "n_g"]? = some (.n (param% lean_pcs_tree "n_g")) ∧
      fn.params[param% lean_pcs_tree "capsel"]? = some (.n (param% lean_pcs_tree "capsel")) ∧
      fn.params[param% lean_pcs_tree "wsel"]? = some (.n (param% lean_pcs_tree "wsel")))
    {σ : Val} {bufs : List ℕ} {kids : List Tree} (hJt : J.t = .node g σ bufs kids) :
    TreeAt σ n l := by
  obtain ⟨h16, h32, hl, hsh⟩ := hQ.shape
  unfold levelTreeB at hb
  split at hb
  · rename_i a b d ha hb' hd
    simp only [Bool.and_eq_true] at hb
    obtain ⟨⟨h1, h2⟩, h3⟩ := hb
    refine ⟨h16, h32, hl, ?_, ?_, ?_⟩
    · rw [K.words hJt hfn hv.1 ha]
      exact loadHolds_unique (loadIs_sound h1 K.atoms) (levelShape_q hsh)
    · rw [K.words hJt hfn hv.2.1 hb']
      exact loadHolds_unique (loadIs_sound h2 K.atoms) (levelShape_cap hsh)
    · rw [K.words hJt hfn hv.2.2 hd]
      exact loadHolds_unique (loadIs_sound h3 K.atoms) (levelShape_w hsh)
  · cases hb

end

/-- **The shape record passes down a call.** -/
theorem shapeQ_step (hS : ShapeSound) {r : PRef} (hr : r.Ok) :
    Res.KidStep coreProgram r.img.read r.H (honestInsts coreProgram r.fs r.H r.hdr r.T)
    (ShapeQ r) := by
  intro I hI fI σI bufsI kidsI hIt fnI hfI es vs hw hh i c J hci hJS hk _ _ hname hval hph hQ
  have K : KidCtx r I J fI σI fnI es vs c :=
      ⟨hI, hJS, ⟨bufsI, kidsI, hIt⟩, hfI, hw, hh, ⟨i, hci⟩, hname, hval, hph⟩
  obtain ⟨⟨hl0, he0, hp0, hn0⟩, hl1, he1, hp1, hn1⟩ := open_loops
  obtain ⟨⟨hno, hnl1, hnl0, hnf, hng, hnt1, hnt0⟩, ⟨-, hpl0, hpg, -, -⟩, hpt1,
      hpt0⟩ := shape_params
  obtain ⟨c0, c1, cl1, cl0, cg, cf, ct1, ct0⟩ := shape_callers
  obtain ⟨q0, q1, ql1, ql0, qg, qf, qt1, qt0⟩ := hQ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the levels' loop: entered by `lean_pcs_open` at level `1`, or by itself
    intro σ bufs kids hJt
    have hcf := K.callee hJt
    rcases gl_caller hfI hw K.hc c0 hcf with h | ⟨rfl, -⟩
    · obtain rfl := List.mem_singleton.mp h
      obtain ⟨n, hsz, -⟩ := open_size hS hr hI hIt
      exact ⟨n, 1, le_rfl,
        open_loop hr K hsz ((open_site K).2.1 hcf) (find% «lean_pcs_open_loop0») hp0 hl0 he0 hJt⟩
    · obtain rfl := K.fn (find% «lean_pcs_open_loop0»)
      obtain ⟨n, l, h1, hq⟩ := q0 σI bufsI kidsI hIt
      exact ⟨n, l + 1, by omega, loop_again hr K hfI hp0 hl0 he0 hn0 hq hJt⟩
  · -- the glued weights' loop: entered by `lean_pcs_open` at level `0`, or by itself
    intro σ bufs kids hJt
    have hcf := K.callee hJt
    rcases gl_caller hfI hw K.hc c1 hcf with h | ⟨rfl, -⟩
    · obtain rfl := List.mem_singleton.mp h
      obtain ⟨n, hsz, -⟩ := open_size hS hr hI hIt
      exact ⟨n, 0,
        open_loop hr K hsz ((open_site K).2.2.1 hcf) (find% «lean_pcs_open_loop1») hp1 hl1 he1 hJt⟩
    · obtain rfl := K.fn (find% «lean_pcs_open_loop1»)
      obtain ⟨n, l, hq⟩ := q1 σI bufsI kidsI hIt
      exact ⟨n, l + 1, loop_again hr K hfI hp1 hl1 he1 hn1 hq hJt⟩
  · -- level `0`, from `lean_pcs_open`
    intro σ bufs kids hJt
    obtain rfl := K.caller (K.callee hJt) cl1 (find% «lean_pcs_level__L1_L6») hnl1
    obtain ⟨n, hsz, -⟩ := open_size hS hr hI hIt
    exact ⟨n, open_level K hsz hJt⟩
  · -- a level between, from the levels' loop
    intro σ bufs kids hJt
    have hcf := K.callee hJt
    obtain rfl := K.caller hcf cl0 (find% «lean_pcs_level__L0_L5») hnl0
    obtain rfl := K.fn (find% «lean_pcs_open_loop0»)
    obtain ⟨n, l, h1, hq⟩ := q0 σI bufsI kidsI hIt
    have hlt : l + 1 < levelCount n := by
      obtain ⟨-, -, h, -⟩ := hq
      exact h
    exact ⟨n, l, by omega, hlt,
      loop_level K (K.site loop0_sites hcf) hq (find% «lean_pcs_level__L0_L5») hpl0 hJt⟩
  · -- the glued weights, from their loop
    intro σ bufs kids hJt
    have hcf := K.callee hJt
    obtain rfl := K.caller hcf cg (find% «lean_pcs_glued») hng
    obtain rfl := K.fn (find% «lean_pcs_open_loop1»)
    obtain ⟨n, l, hq⟩ := q1 σI bufsI kidsI hIt
    have hlt : l + 1 < levelCount n := by
      obtain ⟨-, -, h, -⟩ := hq
      exact h
    exact ⟨n, l, hlt, loop_level K (K.site loop1_sites hcf) hq (find% «lean_pcs_glued») hpg hJt⟩
  · -- the final level, from `lean_pcs_open`
    intro σ bufs kids hJt
    obtain rfl := K.caller (K.callee hJt) cf (find% «lean_pcs_final») hnf
    obtain ⟨n, hsz, -⟩ := open_size hS hr hI hIt
    exact ⟨n, open_final K hsz hJt⟩
  · -- level `0`'s tree
    intro σ bufs kids hJt
    have hcf := K.callee hJt
    obtain rfl := K.caller hcf ct1 (find% «lean_pcs_tree__L1_L6») hnt1
    obtain rfl := K.fn (find% «lean_pcs_level__L1_L6»)
    obtain ⟨n, hq⟩ := ql1 σI bufsI kidsI hIt
    exact ⟨n, level_tree K (K.site level1_sites hcf) hq (find% «lean_pcs_tree__L1_L6») hpt1 hJt⟩
  · -- a later level's tree, from a level between or the final one
    intro σ bufs kids hJt
    have hcf := K.callee hJt
    rcases gl_caller hfI hw K.hc ct0 hcf with h | ⟨rfl, hl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · obtain rfl := K.fn (find% «lean_pcs_level__L0_L5»)
        obtain ⟨n, l, h1, -, hq⟩ := ql0 σI bufsI kidsI hIt
        exact ⟨n, l, h1,
          level_tree K (K.site level0_sites hcf) hq (find% «lean_pcs_tree__L0_L5») hpt0 hJt⟩
      · obtain rfl := List.mem_singleton.mp h
        obtain rfl := K.fn (find% «lean_pcs_final»)
        obtain ⟨n, hq, -⟩ := qf σI bufsI kidsI hIt
        obtain ⟨h16, h32, -, -⟩ := hq.shape
        have hlv := (levelCount_bounds h16 h32).1
        exact ⟨n, levelCount n - 1, by omega,
          level_tree K (K.site final_sites hcf) hq (find% «lean_pcs_tree__L0_L5») hpt0 hJt⟩
    · obtain rfl := K.fn (find% «lean_pcs_tree__L0_L5»)
      rw [hnt0] at hl
      cases hl

/-- **The shape record at every honest instance**, given `lean_pcs_shape`'s meaning. -/
theorem shapeQ_all (hS : ShapeSound) {r : PRef} (hr : r.Ok) :
    ∀ J ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, ShapeQ r J := by
  refine insts_all hr (shapeQ_step hS hr) fun J hm ↦ ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro σ bufs kids hJt <;>
      exact absurd (hm _ _ _ _ hJt) (by decide)

end

end LeanVM.Guest.EndExec
