/-
  LeanVM.Guest.CoreMode.Fn.verify_bus_gkr.GlCursS

  A radix-four layer's cursors at an instance of `gkr_layer__L{p}_L{o}`, in its own values: the slot's
  cursor it loads, its round records past `head` and its last record's cursor `tcur`.
-/

module

public import LeanVM.Guest.CoreMode.Fn.verify_bus_gkr.ResGkrS
import LeanVM.Guest.CoreMode.Fam.ResF
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.gkr_layer__L
import LeanVM.Guest.Data.ValNames.gkr_layer__L0_L0
import LeanVM.Guest.Data.ValNames.gkr_layer__L1_L0
import LeanVM.Guest.Data.ValNames.gkr_layer__L2_L0
import LeanVM.Guest.Data.ValNames.gkr_layer__L3_L0
import LeanVM.Guest.Data.ValNames.gkr_layer__L0_L1
import LeanVM.Guest.Data.ValNames.gkr_layer__L1_L1
import LeanVM.Guest.Data.ValNames.gkr_layer__L2_L1
import LeanVM.Guest.Data.ValNames.gkr_layer__L3_L1
import LeanVM.Core.Lemmas
import Mathlib.Tactic.Ring

/-!
# A layer's cursors, at an instance

`gl_cursS`: at `gkr_layer__L{p}_L{o}`'s values `σ`, its body holding, `x_m = g^m`, `x_j = g^(4m + p)`,
`start_g = g^(2 - o)` and the slot of `L = 2(4m + p) + 2 - o` holding the cursor `cur` at `1`: the slot's
cursor it loads (`layer_cur`) is `cur`, round record `i ≤ m` past `head` holds `cur·g^(8p + 32i)` at `1`, and its
last record's cursor (`tcur`) is `cur·g^(8p + 32m)`. From its atoms (`glHeadAtoms`, `glTailAtoms`) and its
relation (`ResGkrS.gl_cursR`), the body returning nothing (`gl_rets`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.B1.Tables
open LeanVM.Guest.Res (topAtoms)
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-- `gkr_layer__L{p}_L{o}`'s last record's pointer and cursor: `rd_last~0`, `rd_last~1`, `rd_last`, `tcur`. -/
def glTail : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, 0 => (val% «gkr_layer__L0_L0» "rd_last~0", val% «gkr_layer__L0_L0» "rd_last~1",
      val% «gkr_layer__L0_L0» "rd_last", val% «gkr_layer__L0_L0» "tcur")
  | 1, 0 => (val% «gkr_layer__L1_L0» "rd_last~0", val% «gkr_layer__L1_L0» "rd_last~1",
      val% «gkr_layer__L1_L0» "rd_last", val% «gkr_layer__L1_L0» "tcur")
  | 2, 0 => (val% «gkr_layer__L2_L0» "rd_last~0", val% «gkr_layer__L2_L0» "rd_last~1",
      val% «gkr_layer__L2_L0» "rd_last", val% «gkr_layer__L2_L0» "tcur")
  | 3, 0 => (val% «gkr_layer__L3_L0» "rd_last~0", val% «gkr_layer__L3_L0» "rd_last~1",
      val% «gkr_layer__L3_L0» "rd_last", val% «gkr_layer__L3_L0» "tcur")
  | 0, _ => (val% «gkr_layer__L0_L1» "rd_last~0", val% «gkr_layer__L0_L1» "rd_last~1",
      val% «gkr_layer__L0_L1» "rd_last", val% «gkr_layer__L0_L1» "tcur")
  | 1, _ => (val% «gkr_layer__L1_L1» "rd_last~0", val% «gkr_layer__L1_L1» "rd_last~1",
      val% «gkr_layer__L1_L1» "rd_last", val% «gkr_layer__L1_L1» "tcur")
  | 2, _ => (val% «gkr_layer__L2_L1» "rd_last~0", val% «gkr_layer__L2_L1» "rd_last~1",
      val% «gkr_layer__L2_L1» "rd_last", val% «gkr_layer__L2_L1» "tcur")
  | _, _ => (val% «gkr_layer__L3_L1» "rd_last~0", val% «gkr_layer__L3_L1» "rd_last~1",
      val% «gkr_layer__L3_L1» "rd_last", val% «gkr_layer__L3_L1» "tcur")

/-- The slot's atoms: `x_layer = x_j^2·start_g`, `layer = layers·x_layer^6`, its cursor `layer_cur` at `1`, its
round position at `5`, `head = rounds·round_pos`. -/
def glHeadAtoms : List Atom :=
  [.mul (.n (valf% «gkr_layer» "x_layer~0")) (.n (valf% «gkr_layer» "x_j")) (.n (valf% «gkr_layer» "x_j")),
    .mul (.n (valf% «gkr_layer» "x_layer")) (.n (valf% «gkr_layer» "x_layer~0")) (.n (valf% «gkr_layer» "start_g")),
    .mul (.n (valf% «gkr_layer» "layer~0")) (.n (valf% «gkr_layer» "x_layer")) (.n (valf% «gkr_layer» "x_layer")),
    .mul (.n (valf% «gkr_layer» "layer~1")) (.n (valf% «gkr_layer» "layer~0")) (.n (valf% «gkr_layer» "x_layer")),
    .mul (.n (valf% «gkr_layer» "layer~2")) (.n (valf% «gkr_layer» "layer~1")) (.n (valf% «gkr_layer» "layer~1")),
    .mul (.n (valf% «gkr_layer» "layer")) (.n (valf% «gkr_layer» "layers")) (.n (valf% «gkr_layer» "layer~2")),
    .load (.n (valf% «gkr_layer» "layer_cur")) (.n (valf% «gkr_layer» "layer")) 1,
    .load (.n (valf% «gkr_layer» "round_pos")) (.n (valf% «gkr_layer» "layer")) 5,
    .mul (.n (valf% «gkr_layer» "head")) (.n (valf% «gkr_layer» "rounds")) (.n (valf% «gkr_layer» "round_pos"))]

/-- The last record's atoms: `rd_last = head·x_m^3`, its cursor `tcur` at `1`. -/
def glTailAtoms (p o : ℕ) : List Atom :=
  [.mul (.n (glTail p o).1) (.n (valf% «gkr_layer» "x_m")) (.n (valf% «gkr_layer» "x_m")),
    .mul (.n (glTail p o).2.1) (.n (glTail p o).1) (.n (valf% «gkr_layer» "x_m")),
    .mul (.n (glTail p o).2.2.1) (.n (valf% «gkr_layer» "head")) (.n (glTail p o).2.1),
    .load (.n (glTail p o).2.2.2) (.n (glTail p o).2.2.1) 1]

/-- A body's last statement is `ret []`. -/
def lastRetNil (ss : List Stmt) : Bool :=
  match ss.getLast? with
  | some (.ret []) => true
  | _ => false

end

public section

theorem getLast?_of_lastRetNil {ss : List Stmt} (h : lastRetNil ss = true) : ss.getLast? = some (.ret []) := by
  unfold lastRetNil at h
  split at h <;> simp_all

theorem gl_atoms : ∀ p < 4, ∀ o < 2,
    (glHeadAtoms ++ glTailAtoms p o).all (topAtoms (glBody p o)).contains = true := by
  decide +kernel

theorem gl_last : ∀ p < 4, ∀ o < 2,
    lastRetNil (glBody p o) = true ∧ Stmt.noRetList (glBody p o).dropLast = true := by
  decide +kernel

/-- **A layer returns nothing.** -/
theorem gl_rets {p o : ℕ} (hp : p < 4) (ho : o < 2) {C : CallRel} {rd : Reader} {σ : Val}
    {kret : List E → Prop} (h : Stmt.HoldsList C rd σ (glBody p o) False kret) : kret [] := by
  obtain ⟨hl, hn⟩ := gl_last p hp o ho
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp (getLast?_of_lastRetNil hl)
  rw [hys, List.dropLast_concat] at hn
  rw [hys, holdsList_append, holdsList_noRet _ hn] at h
  simpa [Stmt.HoldsList, Stmt.Holds] using h.2

/-- **A layer's cursors at an instance**: the slot's cursor it loads, its round records past `head`,
its last record's cursor. -/
theorem gl_cursS {p o m : ℕ} (hp : p < 4) (ho : o < 2) (hm : m < 4) {rd : Reader} {σ : Val} {fn : Fn}
    (hf : coreProgram.find? (glName p o) = some fn) (hpar : fn.params = glParams)
    (hbd : fn.body = glBody p o) {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs)
    (hh : ∀ e ∈ es, e.Holds rd σ) {rets : List E}
    (hb : Stmt.HoldsList (coreProgram.Rel rd) rd σ fn.body False (· = rets))
    (h3 : σ (.n (valf% «gkr_layer» "x_m")) = gen ^ m) (h4 : σ (.n (valf% «gkr_layer» "x_j")) = gen ^ (4 * m + p))
    (h5 : σ (.n (valf% «gkr_layer» "start_g")) = gen ^ (2 - o)) {cur : E}
    (hsl : LoadHolds rd (σ (.n (valf% «gkr_layer» "layers"))) (6 * (2 * (4 * m + p) + 2 - o) + 1) cur) :
    σ (.n (valf% «gkr_layer» "layer_cur")) = cur ∧
      (∀ i ≤ m, LoadHolds rd (σ (.n (valf% «gkr_layer» "head"))) (3 * i + 1) (cur * gen ^ (8 * p + 32 * i))) ∧
      σ (.n (glTail p o).2.2.2) = cur * gen ^ (8 * p + 32 * m) := by
  -- the layer's relation
  have hrel := (rel_iff_sem hf (fn.params.map σ) rets).mpr ⟨σ, rfl, hb⟩
  obtain rfl : rets = [] := by rw [hbd] at hb; exact (gl_rets hp ho hb).symm
  rw [hpar, glParams_eq] at hrel
  simp only [List.map_cons, List.map_nil] at hrel
  rw [h3, h4, h5] at hrel
  obtain ⟨pos, hpos, hrec, -⟩ := gl_cursR hp ho hm hrel hsl
  -- the atoms
  rw [hbd] at hw
  have hA : ∀ a ∈ glHeadAtoms ++ glTailAtoms p o, a.Holds rd σ := fun a ha ↦
    hh _ (topAtoms_on_path hw (List.contains_iff_mem.mp (List.all_eq_true.mp (gl_atoms p hp o ho) a ha)))
  simp only [glHeadAtoms, glTailAtoms, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hA
  obtain ⟨m0, m1, m2, m3, m4, m5, l1, l5, mh, t0, t1, t2, tl⟩ := hA
  simp only [Atom.Holds] at m0 m1 m2 m3 m4 m5 l1 l5 mh t0 t1 t2 tl
  have hx : σ (.n (valf% «gkr_layer» "x_layer")) = gen ^ (2 * (4 * m + p) + 2 - o) := by
    rw [m1, m0, h4, h5, ← pow_add, ← pow_add]
    congr 1
    omega
  have eL : σ (.n (valf% «gkr_layer» "layer")) =
      σ (.n (valf% «gkr_layer» "layers")) * gen ^ (6 * (2 * (4 * m + p) + 2 - o)) := by
    rw [m5, m4, m3, m2, hx]
    ring
  rw [eL, loadHolds_mul_gen_pow] at l1 l5
  have epos := loadHolds_unique l5 hpos
  have hhead : σ (.n (valf% «gkr_layer» "head")) = σ (.n (valf% «gkr_layer» "rounds")) * pos := by rw [mh, epos]
  refine ⟨loadHolds_unique l1 hsl, fun i hi ↦ by rw [hhead]; exact hrec i hi, ?_⟩
  have erd : σ (.n (glTail p o).2.2.1) = σ (.n (valf% «gkr_layer» "rounds")) * pos * gen ^ (3 * m) := by
    rw [t2, t1, t0, h3, hhead]
    ring
  rw [erd, loadHolds_mul_gen_pow] at tl
  exact loadHolds_unique tl (hrec m le_rfl)

end

end LeanVM.Guest.EndExec
