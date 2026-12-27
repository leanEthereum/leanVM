/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.Rows

  The rows of the shape tables against the shape record: a row's fields are the verifier's numbers
  of its level, the record's cells hold them, and the values a function loads from its level's cells
  are at one row.
-/

module

public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.RowDefs
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.ShapeDefs
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.Site
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts

/-!
# The rows at an instance

`RowDefs.lean` decides a residual on the rows of the guest's tables. Here a row is tied to the
record:

* `field_level`, `field_size`: the fields of a row `(n, l)` of a size the guest opens are the
  verifier's numbers of level `l` (`B1.LeanPcs.levelTables`, `sizeTables`, the one kernel check of the
  tables).
* `level_cells`, `level_cells_mu`, `head_cells`: the record's cells hold `g` to those fields, by
  field code.
* `loadsB`, `loads_env`: a function's listed values, each loaded from a cell of its code, are `g` to
  the row's fields; `prodsB`, `prods_env`: a listed value that is another one times `g^k`, the two
  fields `k` apart on every row of the kind.
* `mem_rowsOf`, `levelsAt_mem`: a row of a kind is among the kind's rows.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.LeanPcs LeanPcs
open LeanVM.Guest.B1 (loadHolds_unique)
open LeanVM.Guest.CoreMode.Own.lean_pcs_shape (field rowsOf levelsAt tab rowAt sizeAt envGet)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The fields a level's cells hold, each with its cell: field code, offset. -/
def lsCodes : List (ℕ × ℕ) :=
  [(0, lsQ), (1, lsQb), (2, lsQr), (3, lsSqz), (5, lsGrind), (6, lsPair), (7, lsW), (11, lsCap)]

/-- The fields the cells of a level before the final one also hold. -/
def muCodes : List (ℕ × ℕ) := [(9, lsMusel), (10, lsMu)]

/-- The fields the record's head holds. -/
def headCodes : List (ℕ × ℕ) := [(13, shMid), (15, shYr), (16, shRest)]

/-- **Each listed value** (value number, field code) **is loaded through `p` at the cell of its
code.** -/
def loadsB (atoms : List Atom) (p : V) (codes vals : List (ℕ × ℕ)) : Bool :=
  vals.all fun vc ↦ codes.any fun co ↦ Nat.beq co.1 vc.2 && loadIs atoms (.n vc.1) p co.2

/-- **Each listed product** `(v, cv, u, k)`: `v = u · g^k`, `u` a listed value, and on every row of
the kind the field `cv` is `u`'s field plus `k`. -/
noncomputable def prodsB (atoms : List Atom) (kind : ℕ) (vals : List (ℕ × ℕ))
    (prods : List (ℕ × ℕ × ℕ × ℕ)) :
    Bool :=
  prods.all fun q ↦ match envGet vals q.2.2.1 with
    | some cu => prodIs atoms (.n q.1) (.n q.2.2.1) (.n q.2.2.1) 0 q.2.2.2 &&
        (rowsOf kind).all fun p ↦ Nat.beq (field p.1 p.2 q.2.1) (Nat.add (field p.1 p.2 cu) q.2.2.2)
    | none => false

end

public section

/-! ## A row's fields -/

/-- **The fields of a level's row** are the verifier's numbers of the level. -/
theorem field_level {n l : ℕ} (h16 : leanPcsMinVars ≤ n) (h32 : n ≤ leanPcsMaxVars)
    (hl : l < levelCount n) :
    field n l 0 = levelQueries n l ∧ field n l 1 = levelQueries n l / leanPcsResBatch ∧
    field n l 2 = levelQueries n l % leanPcsResBatch ∧ field n l 3 = levelSqueezes n l - 2 ∧
    field n l 4 = levelSqueezes n l ∧ field n l 5 = levelFoldGrind n l ∧ field n l 6 =
        levelPair n l ∧
    field n l 7 = levelWindows n l - 1 ∧ field n l 8 = levelWindows n l ∧
    field n l 9 = levelVars n l - leanPcsMuMin ∧ field n l 10 = levelVars n l ∧
    field n l 11 = levelCapDepth n l - leanPcsCapMin ∧ field n l 19 = levelDepth n l ∧
    field n l 20 = levelCapDepth n l := by
  have hrow := levelTables h16 h32 hl
  have hq := hrow.queries_eq
  have hg := hrow.grind_eq
  have hd := hrow.pairDepth_eq
  have hc := hrow.capDepth_eq
  have hw := hrow.windows_eq
  have hs := hrow.squeezes_eq
  have hm := hrow.vars_eq
  refine ⟨hq, ?_, ?_, ?_, hs, hg, rfl, ?_, hw, ?_, hm, ?_, hd, hc⟩
  · exact congrArg (· / leanPcsResBatch) hq
  · exact congrArg (· % leanPcsResBatch) hq
  · exact congrArg (· - 2) hs
  · exact congrArg (· - 1) hw
  · exact congrArg (· - leanPcsMuMin) hm
  · exact congrArg (· - leanPcsCapMin) hc

/-- **The fields of a size.** -/
theorem field_size {n : ℕ} (h16 : leanPcsMinVars ≤ n) (h32 : n ≤ leanPcsMaxVars) (l : ℕ) :
    field n l 13 = levelCount n - 2 ∧ field n l 14 = levelCount n - 1 ∧ field n l 15 =
        residualVars n - 1 ∧
    field n l 16 = n - leanPcsFold0 ∧ field n l 17 = n - leanPcsMinVars ∧ field n l 18 = l ∧
        field n l 21 = n ∧
    field n l 22 = levelCount n ∧ field n l 23 = residualVars n := by
  have hrow := sizeTables h16 h32
  have hlv := hrow.levels_eq
  have hyr := hrow.yr_eq
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, hlv, hyr⟩
  · exact congrArg (· - 2) hlv
  · exact congrArg (· - 1) hlv
  · exact congrArg (· - 1) hyr

/-- The levels of a size, as the rows count them. -/
theorem levelsOf_eq {n : ℕ} (h16 : leanPcsMinVars ≤ n) (h32 : n ≤ leanPcsMaxVars) :
    CoreMode.Own.lean_pcs_shape.levelsOf n = levelCount n := by
  have hlv := (sizeTables h16 h32).levels_eq
  exact hlv

/-- **A row of a kind is among the kind's rows.** -/
theorem mem_rowsOf {n l kind : ℕ} (h16 : leanPcsMinVars ≤ n) (h32 : n ≤ leanPcsMaxVars)
    (hl : l ∈ levelsAt kind n) :
    (n, l) ∈ rowsOf kind := by
  refine List.mem_flatMap.mpr ⟨n, List.mem_range'_1.mpr ⟨h16, ?_⟩, List.mem_map.mpr ⟨l, hl, rfl⟩⟩
  have h : n ≤ 32 := h32
  show n < 16 + (33 - 16)
  omega

/-- The levels of each kind: every level, those before the final one, the final one, the first,
those between, those after the first. -/
theorem levelsAt_mem {n l : ℕ} (h16 : leanPcsMinVars ≤ n) (h32 : n ≤ leanPcsMaxVars) :
    (l < levelCount n → l ∈ levelsAt 1 n) ∧ (l + 1 < levelCount n → l ∈ levelsAt 2 n) ∧
    (l + 1 = levelCount n → l ∈ levelsAt 3 n) ∧ (l = 0 → l ∈ levelsAt 0 n ∧ l ∈ levelsAt 4 n) ∧
    (0 < l → l + 1 < levelCount n → l ∈ levelsAt 5 n) ∧
    (0 < l → l < levelCount n → l ∈ levelsAt 6 n) := by
  have e := levelsOf_eq h16 h32
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h0 h ↦ ?_, fun h0 h ↦ ?_⟩
  · show l ∈ List.range (CoreMode.Own.lean_pcs_shape.levelsOf n)
    rw [e]
    exact List.mem_range.mpr h
  · show l ∈ List.range (CoreMode.Own.lean_pcs_shape.levelsOf n - 1)
    rw [e]
    exact List.mem_range.mpr (by omega)
  · show l ∈ [CoreMode.Own.lean_pcs_shape.levelsOf n - 1]
    rw [e]
    exact List.mem_singleton.mpr (by omega)
  · subst h
    exact ⟨List.mem_singleton.mpr rfl, List.mem_singleton.mpr rfl⟩
  · show l ∈ List.range' 1 (CoreMode.Own.lean_pcs_shape.levelsOf n - 2)
    rw [e]
    exact List.mem_range'_1.mpr ⟨h0, by omega⟩
  · show l ∈ List.range' 1 (CoreMode.Own.lean_pcs_shape.levelsOf n - 1)
    rw [e]
    exact List.mem_range'_1.mpr ⟨h0, by omega⟩

/-! ## The record's cells -/

section

variable {rd : Reader}

/-- **A level's cells hold its row's fields.** -/
theorem level_cells {ls : E} {n l : ℕ} (h16 : leanPcsMinVars ≤ n) (h32 : n ≤ leanPcsMaxVars)
    (hl : l < levelCount n) (hsh : LevelShapeAt rd ls n l) :
    ∀ co ∈ lsCodes, LoadHolds rd ls co.2 (gen ^ field n l co.1) := by
  obtain ⟨f0, f1, f2, f3, -, f5, f6, f7, -, -, -, f11, -, -⟩ := field_level h16 h32 hl
  obtain ⟨hQ, hQb, hQr, hSqz, hGr, hPair, hW, hCap, -⟩ := hsh
  intro co hco
  simp only [lsCodes, List.mem_cons, List.not_mem_nil, or_false] at hco
  rcases hco with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [f0]; exact hQ
  · rw [f1]; exact hQb
  · rw [f2]; exact hQr
  · rw [f3]; exact hSqz
  · rw [f5]; exact hGr
  · rw [f6]; exact hPair
  · rw [f7]; exact hW
  · rw [f11]; exact hCap

/-- **The cells of a level before the final one hold the variables it leaves.** -/
theorem level_cells_mu {ls : E} {n l : ℕ} (h16 : leanPcsMinVars ≤ n) (h32 : n ≤ leanPcsMaxVars)
    (hl : l + 1 < levelCount n) (hsh : LevelShapeAt rd ls n l) :
    ∀ co ∈ muCodes, LoadHolds rd ls co.2 (gen ^ field n l co.1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, f9, f10, -⟩ :=
      field_level h16 h32 (by omega : l < levelCount n)
  obtain ⟨-, -, -, -, -, -, -, -, hmu⟩ := hsh
  obtain ⟨hmusel, hmuv⟩ := hmu hl
  intro co hco
  simp only [muCodes, List.mem_cons, List.not_mem_nil, or_false] at hco
  rcases hco with rfl | rfl
  · rw [f9]; exact hmusel
  · rw [f10]; exact hmuv

/-- **The record's head holds its size's fields.** -/
theorem head_cells {shape : E} {n : ℕ} (h : SizeAt rd shape n) (l : ℕ) :
    ∀ co ∈ headCodes, LoadHolds rd shape co.2 (gen ^ field n l co.1) := by
  obtain ⟨h16, h32, ⟨hmid, hyr, hrest⟩, -⟩ := h
  obtain ⟨f13, -, f15, f16, -⟩ := field_size h16 h32 l
  intro co hco
  simp only [headCodes, List.mem_cons, List.not_mem_nil, or_false] at hco
  rcases hco with rfl | rfl | rfl
  · rw [f13]; exact hmid
  · rw [f15]; exact hyr
  · rw [f16]; exact hrest

end

/-! ## A function's listed values -/

section

variable {rd : Reader} {σ : Val} {atoms : List Atom} {n l : ℕ}

/-- **The values loaded from cells of their codes are `g` to the row's fields.** -/
theorem loads_env {p : V} {codes vals : List (ℕ × ℕ)} (hat : ∀ a ∈ atoms, a.Holds rd σ)
    (hcells : ∀ co ∈ codes, LoadHolds rd (σ p) co.2 (gen ^ field n l co.1))
    (h : loadsB atoms p codes vals = true) : ∀ vc ∈ vals, σ (.n vc.1) = gen ^ field n l vc.2 := by
  intro vc hvc
  obtain ⟨co, hco, hb⟩ := List.any_eq_true.mp (List.all_eq_true.mp h vc hvc)
  rw [Bool.and_eq_true] at hb
  rw [← Nat.eq_of_beq_eq_true hb.1]
  exact loadHolds_unique (loadIs_sound hb.2 hat) (hcells co hco)

theorem envGet_mem : ∀ {vals : List (ℕ × ℕ)} {u c : ℕ}, envGet vals u = some c → (u, c) ∈ vals
  | [], _, _, h => by cases h
  | p :: vals, u, c, h => by
    rw [envGet] at h
    cases hb : Nat.beq p.1 u with
    | true =>
      rw [hb, Bool.cond_true] at h
      obtain rfl := Option.some.inj h
      obtain rfl := Nat.eq_of_beq_eq_true hb
      exact List.mem_cons_self
    | false =>
      rw [hb, Bool.cond_false] at h
      exact List.mem_cons_of_mem _ (envGet_mem h)

/-- **The listed products are `g` to the row's fields**, at a row of the kind where the listed
values are. -/
theorem prods_env {kind : ℕ} {vals : List (ℕ × ℕ)} {prods : List (ℕ × ℕ × ℕ × ℕ)}
    (hat : ∀ a ∈ atoms, a.Holds rd σ) (hrow : (n, l) ∈ rowsOf kind)
    (hv : ∀ vc ∈ vals, σ (.n vc.1) = gen ^ field n l vc.2)
    (h : prodsB atoms kind vals prods = true) :
    ∀ q ∈ prods, σ (.n q.1) = gen ^ field n l q.2.1 := by
  intro q hq
  have hb := List.all_eq_true.mp h q hq
  cases hu : envGet vals q.2.2.1 with
  | none => rw [hu] at hb; cases hb
  | some cu =>
    rw [hu] at hb
    simp only [Bool.and_eq_true] at hb
    have hf := Nat.eq_of_beq_eq_true (List.all_eq_true.mp hb.2 (n, l) hrow)
    rw [prodIs_sound hb.1 hat, hv _ (envGet_mem hu), pow_zero, mul_one, ← pow_add]
    exact congrArg (gen ^ ·) hf.symm

end

end

end LeanVM.Guest.EndExec
