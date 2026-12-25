/-
  LeanVM.Guest.B1.Gkr.GlLayP

  The kernel facts of the eight radix-four layer functions `gkr_layer__L{p}_L{o}` that their placed
  completeness reads: the body's shape, its call, its runs, its loads and the atoms its pointers come
  from.
-/

module

public import LeanVM.Guest.B1.Gkr.GlLoopP
public import LeanVM.Guest.B1.Gkr.GlLayerS
import LeanVM.Guest.B1.Common.Find
import LeanVM.KernelRfl

/-!
# A layer's body, by the kernel

`gkr_layer__L{p}_L{o}` (`glLayerFn p o`) is flat: its body is `glLA1 p o`, the guarded call of its
loop (`glCI p`, on `glArgsV p`), `glLA2 p o` and the return. Past the prefix its values sit
`glDA p` (the call and the last record's pointers) or `glDB p` (the tail) on from `p = 0`'s. Its
two runs: the state after the head rounds (`glHR p`, its address `glHA p`, stored in the head
record) and the step's last state (`glNA p o - 16`, its address `glNA p o`, stored in the next slot).
`glNeed p o` (`glNeedC p o ++ glNeedT p`): the atoms the pointers and the call come from;
`glLoadOk p o`: the classes of its loads, each through one of the pointers.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- `gkr_layer__L{p}_L{o}`'s function. -/
noncomputable def glLayerFn : ℕ → ℕ → Fn
  | 0, 0 => fn% «gkr_layer__L0_L0»
  | 1, 0 => fn% «gkr_layer__L1_L0»
  | 2, 0 => fn% «gkr_layer__L2_L0»
  | 3, 0 => fn% «gkr_layer__L3_L0»
  | 0, _ => fn% «gkr_layer__L0_L1»
  | 1, _ => fn% «gkr_layer__L1_L1»
  | 2, _ => fn% «gkr_layer__L2_L1»
  | _, _ => fn% «gkr_layer__L3_L1»

private theorem glLayer_find00 : coreProgram.find? fn_idx% «gkr_layer__L0_L0» = some (fn% «gkr_layer__L0_L0») :=
  coreProgram_find?_nth (j := idx% «gkr_layer__L0_L0») (by kernel_rfl) (by kernel_rfl)
private theorem glLayer_find10 : coreProgram.find? fn_idx% «gkr_layer__L1_L0» = some (fn% «gkr_layer__L1_L0») :=
  coreProgram_find?_nth (j := idx% «gkr_layer__L1_L0») (by kernel_rfl) (by kernel_rfl)
private theorem glLayer_find20 : coreProgram.find? fn_idx% «gkr_layer__L2_L0» = some (fn% «gkr_layer__L2_L0») :=
  coreProgram_find?_nth (j := idx% «gkr_layer__L2_L0») (by kernel_rfl) (by kernel_rfl)
private theorem glLayer_find30 : coreProgram.find? fn_idx% «gkr_layer__L3_L0» = some (fn% «gkr_layer__L3_L0») :=
  coreProgram_find?_nth (j := idx% «gkr_layer__L3_L0») (by kernel_rfl) (by kernel_rfl)
private theorem glLayer_find01 : coreProgram.find? fn_idx% «gkr_layer__L0_L1» = some (fn% «gkr_layer__L0_L1») :=
  coreProgram_find?_nth (j := idx% «gkr_layer__L0_L1») (by kernel_rfl) (by kernel_rfl)
private theorem glLayer_find11 : coreProgram.find? fn_idx% «gkr_layer__L1_L1» = some (fn% «gkr_layer__L1_L1») :=
  coreProgram_find?_nth (j := idx% «gkr_layer__L1_L1») (by kernel_rfl) (by kernel_rfl)
private theorem glLayer_find21 : coreProgram.find? fn_idx% «gkr_layer__L2_L1» = some (fn% «gkr_layer__L2_L1») :=
  coreProgram_find?_nth (j := idx% «gkr_layer__L2_L1») (by kernel_rfl) (by kernel_rfl)
private theorem glLayer_find31 : coreProgram.find? fn_idx% «gkr_layer__L3_L1» = some (fn% «gkr_layer__L3_L1») :=
  coreProgram_find?_nth (j := idx% «gkr_layer__L3_L1») (by kernel_rfl) (by kernel_rfl)

theorem glLayer_find {p o : ℕ} (hp : p < 4) (ho : o < 2) :
    coreProgram.find? (glLayerName p o) = some (glLayerFn p o) :=
  match p, o, hp, ho with
  | 0, 0, _, _ => glLayer_find00
  | 1, 0, _, _ => glLayer_find10
  | 2, 0, _, _ => glLayer_find20
  | 3, 0, _, _ => glLayer_find30
  | 0, 1, _, _ => glLayer_find01
  | 1, 1, _, _ => glLayer_find11
  | 2, 1, _, _ => glLayer_find21
  | 3, 1, _, _ => glLayer_find31

/-! ## Value numbers -/

/-- The call's and the last record's values sit `glDA p` on from `p = 0`'s. -/
def glDA (p : ℕ) : ℕ := if p = 0 then 0 else 132 * p + 4

/-- The tail's values sit `glDB p` on from `p = 0`'s. -/
def glDB (p : ℕ) : ℕ := if p = 0 then 0 else 132 * p + 6

/-- The head run's address. -/
def glHA (p : ℕ) : ℕ := 59 + 132 * p

/-- The head run's first value: the combiner's output, or the last head round's. -/
def glHR (p : ℕ) : ℕ := if p = 0 then 24 else 29 + 132 * p

/-- The next slot's run's address. -/
def glNA (p o : ℕ) : ℕ := 409 + glDB p - 65 * o

/-- The loop's guard. -/
def glCI (p : ℕ) : ℕ := if p = 0 then 61 else 63 + 132 * p

/-- The loop's arguments `[1, x_m, head, qrow, nqrow]`. -/
def glArgsV (p : ℕ) : List V :=
  if p = 0 then [.n 62, .n 3, .n 54, .n 53, .n 64]
  else [.n (64 + 132 * p), .n 3, .n 54, .n (66 + 132 * p), .n (68 + 132 * p)]

/-- The last record `head·x_m^3`. -/
def glRdL (p : ℕ) : ℕ := 67 + glDA p

/-- The tail's eq factors' row `qrow·x_m^8`. -/
def glTpt (p : ℕ) : ℕ := 71 + glDB p

/-- The tail's challenges' row `nqrow·x_m^8`. -/
def glNtpt (p : ℕ) : ℕ := 74 + glDB p

/-- The last record's pointer. -/
def glTT (p : ℕ) : ℕ := 75 + glDB p

/-- The last record's cursor. -/
def glTCur (p : ℕ) : ℕ := 76 + glDB p

/-! ## The body -/

/-- The body but its return. -/
noncomputable def glLB (p o : ℕ) : List Stmt := (glLayerFn p o).body.dropLast

/-- The index of the loop's call. -/
def glCallIdx (p : ℕ) : ℕ := if p = 0 then 49 else 53 + 118 * p

/-- The atoms before the loop's call. -/
noncomputable def glLA1 (p o : ℕ) : List Stmt := (glLB p o).take (glCallIdx p)

/-- The atoms after the loop's call. -/
noncomputable def glLA2 (p o : ℕ) : List Stmt := (glLB p o).drop (glCallIdx p + 1)

/-- The loop's call. -/
def glCallS (p o : ℕ) : Stmt := .callIf (.n (glCI p)) (glLoopName p o) (glArgsV p)

private theorem glLayer_bodyB : ∀ p < 4, ∀ o < 2,
    stmtsEqb (glLayerFn p o).body (glLA1 p o ++ [glCallS p o] ++ glLA2 p o ++ [.ret []]) = true := by
  decide +kernel

theorem glLayer_body {p o : ℕ} (hp : p < 4) (ho : o < 2) :
    (glLayerFn p o).body = (glLA1 p o ++ [glCallS p o] ++ glLA2 p o) ++ [.ret []] :=
  stmtsEqb_sound (glLayer_bodyB p hp o ho)

private theorem glLayer_paramsB : ∀ p < 4, ∀ o < 2, (glLayerFn p o).params = (List.range 7).map V.n := by
  decide +kernel

theorem glLayer_params {p o : ℕ} (hp : p < 4) (ho : o < 2) :
    (glLayerFn p o).params = (List.range 7).map V.n :=
  glLayer_paramsB p hp o ho

private theorem glLayer_loopB : ∀ p < 4, ∀ o < 2, coreProgram.loop (glLayerName p o) = false := by
  decide +kernel

theorem glLayer_loop {p o : ℕ} (hp : p < 4) (ho : o < 2) : coreProgram.loop (glLayerName p o) = false :=
  glLayer_loopB p hp o ho

/-- A statement list's atoms. -/
def glAtomsB (l : List Stmt) : Bool := l.all fun s ↦ match s with | .atom _ => true | _ => false

theorem allAtoms_of_glAtomsB {l : List Stmt} (h : glAtomsB l = true) : AllAtoms l := by
  intro s hs
  have := List.all_eq_true.mp h s hs
  cases s with
  | atom a => exact ⟨a, rfl⟩
  | _ => simp at this

private theorem glLA_atomsB : ∀ p < 4, ∀ o < 2, glAtomsB (glLA1 p o) = true ∧ glAtomsB (glLA2 p o) = true := by
  decide +kernel

theorem glLA1_atoms {p o : ℕ} (hp : p < 4) (ho : o < 2) : AllAtoms (glLA1 p o) :=
  allAtoms_of_glAtomsB (glLA_atomsB p hp o ho).1

theorem glLA2_atoms {p o : ℕ} (hp : p < 4) (ho : o < 2) : AllAtoms (glLA2 p o) :=
  allAtoms_of_glAtomsB (glLA_atomsB p hp o ho).2

/-- The body's frame runs, `HeapBuf`s and branches' loads. -/
private theorem glLayer_shapeB : ∀ p < 4, ∀ o < 2,
    (glLA1 p o ++ [glCallS p o] ++ glLA2 p o).filterMap Main.Stmt.addrS =
        [(.n (glHA p), .n (glHR p)), (.n (glNA p o), .n (glNA p o - 16))] ∧
      (glLA1 p o ++ [glCallS p o] ++ glLA2 p o).filterMap Main.Stmt.allocSz = [] ∧
      (glLA1 p o ++ [glCallS p o] ++ glLA2 p o).all noLoadIte = true := by
  decide +kernel

theorem glLayer_addrS {p o : ℕ} (hp : p < 4) (ho : o < 2) :
    (glLA1 p o ++ [glCallS p o] ++ glLA2 p o).filterMap Main.Stmt.addrS =
      [(.n (glHA p), .n (glHR p)), (.n (glNA p o), .n (glNA p o - 16))] :=
  (glLayer_shapeB p hp o ho).1

theorem glLayer_allocSz {p o : ℕ} (hp : p < 4) (ho : o < 2) :
    (glLA1 p o ++ [glCallS p o] ++ glLA2 p o).filterMap Main.Stmt.allocSz = [] :=
  (glLayer_shapeB p hp o ho).2.1

theorem glLayer_noLoadIte {p o : ℕ} (hp : p < 4) (ho : o < 2) :
    (glLA1 p o ++ [glCallS p o] ++ glLA2 p o).all noLoadIte = true :=
  (glLayer_shapeB p hp o ho).2.2

/-! ## The atoms the pointers come from -/

/-- The atoms of the layer's pointers and runs. -/
def glNeedC (p o : ℕ) : List Atom :=
  [.mul (.n 7) (.n 4) (.n 4), .mul (.n 8) (.n 7) (.n 5), .mul (.n 9) (.n 8) (.n 8),
    .mul (.n 10) (.n 9) (.n 8), .mul (.n 11) (.n 10) (.n 10), .mul (.n 12) (.n 0) (.n 11),
    .load (.n 13) (.n 12) 0, .load (.n 40) (.n 12) 1, .load (.n 44) (.n 12) 5,
    .const (.n 45) (word 2 0), .mul (.n 46) (.n 4) (.n 45), .mul (.n 47) (.n 46) (.n 46),
    .mul (.n 48) (.n 47) (.n 47), .mul (.n 49) (.n 48) (.n 46), .mul (.n 50) (.n 49) (.n 49),
    .mul (.n 51) (.n 50) (.n 50), .mul (.n 52) (.n 51) (.n 51), .mul (.n 53) (.n 2) (.n 52),
    .mul (.n 54) (.n 1) (.n 44), .frameAddr (.n (glHA p)) (vRun (glHR p) 13),
    .load (.n (glHA p)) (.n 54) 0, .frameAddr (.n (glNA p o)) (vRun (glNA p o - 16) 13),
    .load (.n (glNA p o)) (.n 12) 12, .load (.n (glTT p)) (.n (glRdL p)) 0,
    .load (.n (glTCur p)) (.n (glRdL p)) 1]

/-- The atoms of the call's guard and arguments and of the tail's pointers. -/
def glNeedT (p : ℕ) : List Atom :=
  if p = 0 then
    [.const (.n 60) (word 1 0), .add (.n 61) (.n 60) (.n 3), .const (.n 62) (word 1 0),
      .const (.n 63) (word (2 ^ 42) 0), .mul (.n 64) (.n 53) (.n 63), .mul (.n 65) (.n 3) (.n 3),
      .mul (.n 66) (.n 65) (.n 3), .mul (.n 67) (.n 54) (.n 66), .mul (.n 68) (.n 3) (.n 3),
      .mul (.n 69) (.n 68) (.n 68), .mul (.n 70) (.n 69) (.n 69), .mul (.n 71) (.n 53) (.n 70),
      .const (.n 72) (word (2 ^ 42) 0), .mul (.n 73) (.n 53) (.n 72), .mul (.n 74) (.n 73) (.n 70)]
  else
    [.const (.n (62 + 132 * p)) (word 1 0), .add (.n (63 + 132 * p)) (.n (62 + 132 * p)) (.n 3),
      .const (.n (64 + 132 * p)) (word 1 0), .const (.n (65 + 132 * p)) (word (2 ^ (2 * p)) 0),
      .mul (.n (66 + 132 * p)) (.n 53) (.n (65 + 132 * p)),
      .const (.n (67 + 132 * p)) (word (2 ^ (42 + 2 * p)) 0),
      .mul (.n (68 + 132 * p)) (.n 53) (.n (67 + 132 * p)),
      .mul (.n (69 + 132 * p)) (.n 3) (.n 3), .mul (.n (70 + 132 * p)) (.n (69 + 132 * p)) (.n 3),
      .mul (.n (71 + 132 * p)) (.n 54) (.n (70 + 132 * p)), .mul (.n (72 + 132 * p)) (.n 3) (.n 3),
      .mul (.n (73 + 132 * p)) (.n (72 + 132 * p)) (.n (72 + 132 * p)),
      .mul (.n (74 + 132 * p)) (.n (73 + 132 * p)) (.n (73 + 132 * p)),
      .const (.n (75 + 132 * p)) (word (2 ^ (2 * p)) 0),
      .mul (.n (76 + 132 * p)) (.n 53) (.n (75 + 132 * p)),
      .mul (.n (77 + 132 * p)) (.n (76 + 132 * p)) (.n (74 + 132 * p)),
      .const (.n (78 + 132 * p)) (word (2 ^ (42 + 2 * p)) 0),
      .mul (.n (79 + 132 * p)) (.n 53) (.n (78 + 132 * p)),
      .mul (.n (80 + 132 * p)) (.n (79 + 132 * p)) (.n (74 + 132 * p))]

/-- The atoms the pointers, the runs and the call come from. -/
def glNeed (p o : ℕ) : List Atom := glNeedC p o ++ glNeedT p

private theorem glNeedB : ∀ p < 4, ∀ o < 2,
    (glNeed p o).all (fun a ↦ (glLA1 p o ++ glLA2 p o).any fun s ↦ stmtEqb s (.atom a)) = true := by
  decide +kernel

theorem glNeed_mem {p o : ℕ} (hp : p < 4) (ho : o < 2) {a : Atom} (ha : a ∈ glNeed p o) :
    Stmt.atom a ∈ glLA1 p o ++ glLA2 p o := by
  obtain ⟨s, hs, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp (glNeedB p hp o ho) a ha)
  rwa [← stmtEqb_sound e]

/-! ## The loads -/

/-- The layer's loads: the slots (`12`), the input state's capacity (`13`), the head's words
(`40`), the point row and the next row's cells (`53`), the head record (`54`), the last record,
its run's capacity and the tail's words, eq factors and challenges' cells (and the pad). -/
def glLoadOk (p o : ℕ) (q : V × ℕ) : Bool :=
  (decide (q.1 = .n 12) && (decide (q.2 < 6) || decide (12 ≤ q.2) && decide (q.2 < 18))) ||
    (decide (q.1 = .n 13) && decide (8 ≤ q.2) && decide (q.2 < 13)) ||
    (decide (q.1 = .n 40) && decide (q.2 < 8 * p)) ||
    (decide (q.1 = .n 53) && (decide (q.2 < 2 * p) || decide (40 ≤ q.2) && decide (q.2 < 42 + 2 * p))) ||
    (decide (q.1 = .n 54) && decide (q.2 < 3)) ||
    (decide (q.1 = .n (glRdL p)) && decide (q.2 < 3)) ||
    (decide (q.1 = .n (glTT p)) && decide (8 ≤ q.2) && decide (q.2 < 13)) ||
    (decide (q.1 = .n (glTCur p)) && decide (q.2 < 4 * (2 - o) + 12)) ||
    (decide (q.1 = .n (glTpt p)) && decide (q.2 < 2 - o)) ||
    (decide (q.1 = .n (glNtpt p)) && decide (q.2 < 2))

private theorem glLoadsB : ∀ p < 4, ∀ o < 2,
    ((glLA1 p o ++ [glCallS p o] ++ glLA2 p o).filterMap Stmt.loadS).all (glLoadOk p o) = true := by
  decide +kernel

theorem glLayer_loads {p o : ℕ} (hp : p < 4) (ho : o < 2) {q : V × ℕ}
    (hq : q ∈ (glLA1 p o ++ [glCallS p o] ++ glLA2 p o).filterMap Stmt.loadS) : glLoadOk p o q = true :=
  List.all_eq_true.mp (glLoadsB p hp o ho) q hq

end
end LeanVM.Guest.B1.Tables
