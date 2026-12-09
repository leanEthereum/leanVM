/-
  LeanVM.Guest.B1.Gkr.GlKSData

  What the decoration of the radix-four layers and their loops reads off their bodies, checked by the kernel: the
  atoms giving its pointers, its permutations' scalars and kept challenges, its token loads and its calls.
-/

module

public import LeanVM.Guest.B1.Gkr.VbgKDefs
public import LeanVM.Guest.B1.Common.KSpecHeap
public import LeanVM.Guest.B1.Tables.Kids.Loop9
public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs
import LeanVM.Guest.B1.Common.Find

/-!
# The layers' and loops' facts

`gkr_layer__L{p}_L{o}` (member `i`, `p = i % 4`, `o = i / 4`) and its loop name their values alike up to the
first round (`glPre`), then by `p` (`GlVars`, `glVars p`). A body's spine (`Bridge.spine`) holds:

* the atoms giving the slot `.n 14`, its cursor `.n 16`, the point row `.n 35`, the first record `.n 36`, record
  `m`'s pointer, `x_m^8`, the tail's challenge row, record `m`'s cursor and the loop's guard and arguments;
* each round's and child block's four scalars, loaded at a cursor and copied into its cells (`cellsAt`), each kept
  challenge loaded from the next point row (`loadOf`).

`glKSChk i`, `glKSLoopChk i`: these, the body's shape and calls, the chains' lengths, the values re-chosen (every
second cell and the first two child blocks' challenges), the token loads (`tokLoads`), no token copy or parameter,
distinct chain tokens. `GlOk i`, `GlLoopOk i`: what they give (`glOk`, `glLoopOk`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Compile

@[expose] public section

/-! ## Loads and copies on a spine -/

/-- The pointer and offset of the spine's first load into `v`. -/
def loadOf (sp : List Atom) (v : V) : Option (V × ℕ) :=
  sp.findSome? fun a => match a with
    | .load d p off => if d = v then some (p, off) else none
    | _ => none

/-- The value the spine's first copy into `v` copies. -/
def copyOf (sp : List Atom) (v : V) : Option V :=
  sp.findSome? fun a => match a with
    | .copy d s => if d = v then some s else none
    | _ => none

/-- **A cell's load**: the pointer and offset of the load the cell copies. -/
def cellOf (sp : List Atom) (v : V) : Option (V × ℕ) := (copyOf sp v).bind (loadOf sp)

/-- **A permutation's four scalars are loaded at `ptr·g^(base + u)`**, copied into its cells and tagged
`dsObserve`. -/
def cellsAt (sp : List Atom) (ptr : V) (base : ℕ) (p : PermSpec) : Bool :=
  p.cells.length == 4 && (List.range 4).all fun u =>
    (p.cells.getD u (ptr, ptr, 0)).2.2 == dsObserve &&
      cellOf sp (p.cells.getD u (ptr, ptr, 0)).1 == some (ptr, base + u)

variable {sp : List Atom} {rd : Reader} {σ : Val}

theorem loadOf_holds (h : ∀ a ∈ sp, a.Holds rd σ) {v p : V} {off : ℕ} (e : loadOf sp v = some (p, off)) :
    LoadHolds rd (σ p) off (σ v) := by
  obtain ⟨a, ha, he⟩ := List.exists_of_findSome?_eq_some e
  cases a with
  | load d p' off' =>
    by_cases hd : d = v
    · simp only [hd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      subst hd
      exact h _ ha
    · simp [hd] at he
  | _ => simp at he

theorem cellOf_holds (h : ∀ a ∈ sp, a.Holds rd σ) {v p : V} {off : ℕ} (e : cellOf sp v = some (p, off)) :
    LoadHolds rd (σ p) off (σ v) := by
  obtain ⟨w, hw, hl⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨a, ha, he⟩ := List.exists_of_findSome?_eq_some hw
  cases a with
  | copy d s =>
    by_cases hd : d = v
    · simp only [hd, ↓reduceIte, Option.some.injEq] at he
      subst he hd
      have hc : σ d = σ s := h _ ha
      rw [hc]
      exact loadOf_holds h hl
    · simp [hd] at he
  | _ => simp at he

/-- **The scalars of a permutation `cellsAt` a cursor** are the four words there, tagged `dsObserve`. -/
theorem pend_of_cellsAt {ptr : V} {base : ℕ} {p : PermSpec} (hc : cellsAt sp ptr base p = true)
    (h : ∀ a ∈ sp, a.Holds rd σ) {ws : List E} (hr : ReadsAt rd (σ ptr * gen ^ base) ws) (hl : 4 ≤ ws.length) :
    p.pend σ = (ws.take 4).map (·, dsObserve) := by
  simp only [cellsAt, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨h4, hu⟩ := hc
  refine List.ext_getElem (by simp [PermSpec.pend, h4]; omega) fun u hu1 hu2 => ?_
  have hu4 : u < 4 := by simpa [PermSpec.pend, h4] using hu1
  obtain ⟨ht, hcl⟩ := hu u hu4
  rw [List.getD_eq_getElem _ _ (by omega)] at ht hcl
  have hld := cellOf_holds h hcl
  rw [← loadHolds_mul_gen_pow] at hld
  simp only [PermSpec.pend, List.getElem_map, List.getElem_take, ht]
  rw [loadHolds_unique hld (hr u (by omega))]

/-! ## The layers' values -/

/-- A layer member's values past the common ones, by `p`: record `m`'s pointer `lp = .n 36 · x_m^3` (through `a`,
`b`), `e = x_m^8` (through `c`, `d`), the tail's challenge row `tr = .n 35 · g^(42 + 2p) · x_m^8` (through the
constant `kv` and `f`), record `m`'s cursor `tc`, the loop's guard `cond = one + x_m`, its first argument `a0 = 1`,
its rows `qr` and `nq = .n 35 · g^(42 + 2p)` (through the constant `kn`). -/
structure GlVars where
  a : ℕ
  b : ℕ
  lp : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  kv : ℕ
  f : ℕ
  tr : ℕ
  tc : ℕ
  one : ℕ
  cond : ℕ
  a0 : ℕ
  qr : ℕ
  kn : ℕ
  nq : ℕ
  deriving Inhabited

/-- The values of `gkr_layer__L{p}_L{o}`, by `p`. -/
def glVarsL : List GlVars :=
  [⟨46, 47, 48, 49, 50, 51, 53, 54, 55, 57, 41, 42, 43, 35, 44, 45⟩,
    ⟨108, 109, 110, 111, 112, 113, 117, 118, 119, 121, 101, 102, 103, 105, 106, 107⟩,
    ⟨166, 167, 168, 169, 170, 171, 175, 176, 177, 179, 159, 160, 161, 163, 164, 165⟩,
    ⟨224, 225, 226, 227, 228, 229, 233, 234, 235, 237, 217, 218, 219, 221, 222, 223⟩]

/-- The values of `gkr_layer__L{p}_L{o}`. -/
def glVars (p : ℕ) : GlVars := glVarsL.getD p default

/-- The atoms every layer member starts with: the slot `.n 14 = layers·(x_j²·start)^6`, its cursor `.n 16` and
position `.n 26`, the point row `.n 35 = pts·(x_j·g)^40`, the first record `.n 36 = rounds·.n 26`. -/
def glPre : List Atom :=
  [.mul (.n 9) (.n 4) (.n 4), .mul (.n 10) (.n 9) (.n 5), .mul (.n 11) (.n 10) (.n 10),
    .mul (.n 12) (.n 11) (.n 10), .mul (.n 13) (.n 12) (.n 12), .mul (.n 14) (.n 0) (.n 13),
    .load (.n 16) (.n 14) 1, .load (.n 26) (.n 14) 5, .const (.n 27) (word 2 0), .mul (.n 28) (.n 4) (.n 27),
    .mul (.n 29) (.n 28) (.n 28), .mul (.n 30) (.n 29) (.n 29), .mul (.n 31) (.n 30) (.n 28),
    .mul (.n 32) (.n 31) (.n 31), .mul (.n 33) (.n 32) (.n 32), .mul (.n 34) (.n 33) (.n 33),
    .mul (.n 35) (.n 2) (.n 34), .mul (.n 36) (.n 1) (.n 26)]

/-- The atoms of a layer member's values (`GlVars`). -/
def GlVars.atoms (p : ℕ) (w : GlVars) : List Atom :=
  [.mul (.n w.a) (.n 3) (.n 3), .mul (.n w.b) (.n w.a) (.n 3), .mul (.n w.lp) (.n 36) (.n w.b),
    .mul (.n w.c) (.n 3) (.n 3), .mul (.n w.d) (.n w.c) (.n w.c), .mul (.n w.e) (.n w.d) (.n w.d),
    .const (.n w.kv) (word (2 ^ (42 + 2 * p)) 0), .mul (.n w.f) (.n 35) (.n w.kv),
    .mul (.n w.tr) (.n w.f) (.n w.e), .load (.n w.tc) (.n w.lp) 1,
    .const (.n w.one) (word 1 0), .add (.n w.cond) (.n w.one) (.n 3), .const (.n w.a0) (word 1 0),
    .const (.n w.kn) (word (2 ^ (42 + 2 * p)) 0), .mul (.n w.nq) (.n 35) (.n w.kn)]

/-- A permutation for `getD`. -/
def psDflt : PermSpec := ⟨[], [], .n 0, .n 0, .n 0, .n 0⟩

/-- A body ends with `ret []`. -/
def endsRetNil (b : List Stmt) : Bool := stmtsEqb (b.drop (b.length - 1)) [.ret []]

theorem eq_of_endsRetNil {b : List Stmt} (h : endsRetNil b = true) : b = b.dropLast ++ [.ret []] := by
  have e := stmtsEqb_sound h
  have hne : b ≠ [] := by rintro rfl; simp at e
  rw [List.drop_length_sub_one hne, List.cons.injEq] at e
  rw [← e.1, List.dropLast_append_getLast hne]

/-- A chain's last token: its last permutation's `t'`. -/
def lastTok (ps : List PermSpec) : V := (ps.getLast?.map PermSpec.t').getD (.n 0)

/-- The tokens of a node's chains. -/
def chainsToks (cs : List (List PermSpec)) : List V :=
  (List.range cs.length).flatMap fun k => chainToks (cs.getD k [])

/-- Member `p + 4o`'s spine. -/
noncomputable def glSp (p o : ℕ) : List Atom := Bridge.spine (glMemFn (p + 4 * o)).body

/-- Member `p + 4o`'s first chain: the combiner, then the head's rounds. -/
noncomputable def glC0 (p o : ℕ) : List PermSpec := (glChains (p + 4 * o)).getD 0 []

/-- Member `p + 4o`'s second chain: the tail's rounds, the children's blocks, the second squeeze. -/
noncomputable def glC1 (p o : ℕ) : List PermSpec := (glChains (p + 4 * o)).getD 1 []

/-- Member `p + 4o`'s values re-chosen. -/
noncomputable def glU (p o : ℕ) : List V := outsOf (glMemFn (p + 4 * o)) (glChains (p + 4 * o))

/-- Loop `p + 4o`'s spine. -/
noncomputable def glLSp (p o : ℕ) : List Atom := Bridge.spine (glLoopMemFn (p + 4 * o)).body

/-- Loop `p + 4o`'s chain: eight rounds. -/
noncomputable def glLC (p o : ℕ) : List PermSpec := (glLoopChains (p + 4 * o)).getD 0 []

/-- Loop `p + 4o`'s values re-chosen. -/
noncomputable def glLU (p o : ℕ) : List V := outsOf (glLoopMemFn (p + 4 * o)) (glLoopChains (p + 4 * o))

/-- **The kernel's checks of `gkr_layer__L{p}_L{o}`.** -/
noncomputable def glKSChk (p o : ℕ) : Bool :=
  let w := glVars p
  let b := (glMemFn (p + 4 * o)).body
  let g := glLayerName p o
  (glPre ++ w.atoms p).all (glSp p o).contains && endsRetNil b && b.dropLast.all Stmt.flat &&
    b.dropLast.all noDispB &&
    decide (b.dropLast.filterMap Main.Stmt.callS =
      [(some (.n w.cond), glLoopName p o, [.n w.a0, .n 3, .n 36, .n w.qr, .n w.nq, .n 7], [])]) &&
    decide ((glMemFn (p + 4 * o)).params = (List.range 9).map V.n) &&
    (glChains (p + 4 * o)).length == 2 && (glC0 p o).length == 2 * p + 1 && (glC1 p o).length == 6 - o &&
    ((glC0 p o).getD 0 psDflt).cells.isEmpty && ((glC0 p o).getD 0 psDflt).c == .n 20 &&
    (List.range (2 * p)).all (fun r => cellsAt (glSp p o) (.n 16) (4 * r) ((glC0 p o).getD (r + 1) psDflt) &&
      loadOf (glSp p o) ((glC0 p o).getD (r + 1) psDflt).c == some (.n 35, 42 + r)) &&
    (List.range (5 - o)).all (fun r => cellsAt (glSp p o) (.n w.tc) (4 * r) ((glC1 p o).getD r psDflt)) &&
    (List.range (2 - o)).all (fun r => loadOf (glSp p o) ((glC1 p o).getD r psDflt).c == some (.n w.tr, r)) &&
    loadOf (glSp p o) ((glC1 p o).getD (4 - o) psDflt).c == some (.n 35, 40) &&
    ((glC1 p o).getD (5 - o) psDflt).cells.isEmpty &&
    loadOf (glSp p o) ((glC1 p o).getD (5 - o) psDflt).c == some (.n 35, 41) &&
    (glU p o).contains ((glC1 p o).getD (2 - o) psDflt).c && (glU p o).contains ((glC1 p o).getD (3 - o) psDflt).c &&
    (glChains (p + 4 * o)).flatten.all (fun q => (glU p o).contains q.d) &&
    (glMemFn (p + 4 * o)).params.all (fun v => !guestTk g v) && (tokCopies (guestTk g) b).isEmpty &&
    decide (tokLoads (guestTk g) b = [(((glC0 p o).getD 0 psDflt).tok, .n 14, 0), (lastTok (glC0 p o), .n 36, 0),
      (((glC1 p o).getD 0 psDflt).tok, .n w.lp, 0), (lastTok (glC1 p o), .n 14, 12)]) &&
    decide (chainsToks (glChains (p + 4 * o))).Nodup && !(glU p o).contains (.n 14) &&
    !(glU p o).contains (.n 36) && !(glU p o).contains (.n w.lp) && (glMem (p + 4 * o)).ext.isEmpty &&
    decide (g ≠ fn_idx% «verify_bus_gkr») && decide (glLoopName p o ≠ fn_idx% «verify_bus_gkr») &&
    decide (glIdx (glLoopName p o) = none)

/-- The atoms of a loop's iteration: its record `.n 8 = head·y^3`, `.n 11 = y^8`, the challenges' row
`.n 13 = nqrow·y^8`, its cursor `.n 15`, the next counter `.n 258 = y·g` and the guard `.n 256 = y·g + x_m`. -/
def glLoopAtoms : List Atom :=
  [.mul (.n 6) (.n 0) (.n 0), .mul (.n 7) (.n 6) (.n 0), .mul (.n 8) (.n 2) (.n 7), .mul (.n 9) (.n 0) (.n 0),
    .mul (.n 10) (.n 9) (.n 9), .mul (.n 11) (.n 10) (.n 10), .mul (.n 13) (.n 4) (.n 11),
    .load (.n 15) (.n 8) 1, .const (.n 254) (word 2 0), .mul (.n 255) (.n 0) (.n 254),
    .add (.n 256) (.n 255) (.n 1), .const (.n 257) (word 2 0), .mul (.n 258) (.n 0) (.n 257)]

/-- **The kernel's checks of `gkr_layer__L{p}_L{o}_loop0`.** -/
noncomputable def glKSLoopChk (p o : ℕ) : Bool :=
  let b := (glLoopMemFn (p + 4 * o)).body
  let g := glLoopName p o
  glLoopAtoms.all (glLSp p o).contains && endsRetNil b && b.dropLast.all Stmt.flat && b.dropLast.all noDispB &&
    decide (b.dropLast.filterMap Main.Stmt.callS =
      [(some (.n 256), g, [.n 258, .n 1, .n 2, .n 3, .n 4, .n 5], [])]) &&
    decide ((glLoopMemFn (p + 4 * o)).params = (List.range 6).map V.n) &&
    (glLoopChains (p + 4 * o)).length == 1 && (glLC p o).length == 8 &&
    (List.range 8).all (fun r => cellsAt (glLSp p o) (.n 15) (4 * r) ((glLC p o).getD r psDflt) &&
      loadOf (glLSp p o) ((glLC p o).getD r psDflt).c == some (.n 13, r)) &&
    (glLoopChains (p + 4 * o)).flatten.all (fun q => (glLU p o).contains q.d) &&
    (glLoopMemFn (p + 4 * o)).params.all (fun v => !guestTk g v) && (tokCopies (guestTk g) b).isEmpty &&
    decide (tokLoads (guestTk g) b = [(((glLC p o).getD 0 psDflt).tok, .n 8, 0), (lastTok (glLC p o), .n 8, 3)]) &&
    decide (chainsToks (glLoopChains (p + 4 * o))).Nodup && !(glLU p o).contains (.n 8) &&
    (glLoopMem (p + 4 * o)).ext.isEmpty

theorem glKS_chk : ∀ p < 4, ∀ o < 2, glKSChk p o = true ∧ glKSLoopChk p o = true := by decide +kernel

/-! ## What the checks give -/

/-- **What `glKSChk p o` gives.** -/
structure GlOk (p o : ℕ) : Prop where
  atoms : ∀ a ∈ glPre ++ (glVars p).atoms p, a ∈ glSp p o
  body : (glMemFn (p + 4 * o)).body = (glMemFn (p + 4 * o)).body.dropLast ++ [.ret []]
  flat : (glMemFn (p + 4 * o)).body.dropLast.all Stmt.flat = true
  noDisp : (glMemFn (p + 4 * o)).body.dropLast.all noDispB = true
  calls : (glMemFn (p + 4 * o)).body.dropLast.filterMap Main.Stmt.callS =
    [(some (.n (glVars p).cond), glLoopName p o,
      [.n (glVars p).a0, .n 3, .n 36, .n (glVars p).qr, .n (glVars p).nq, .n 7], [])]
  params : (glMemFn (p + 4 * o)).params = (List.range 9).map V.n
  len : (glChains (p + 4 * o)).length = 2
  len0 : (glC0 p o).length = 2 * p + 1
  len1 : (glC1 p o).length = 6 - o
  comb : ((glC0 p o).getD 0 psDflt).cells = []
  lam : ((glC0 p o).getD 0 psDflt).c = .n 20
  head : ∀ r < 2 * p, cellsAt (glSp p o) (.n 16) (4 * r) ((glC0 p o).getD (r + 1) psDflt) = true ∧
    loadOf (glSp p o) ((glC0 p o).getD (r + 1) psDflt).c = some (.n 35, 42 + r)
  cells1 : ∀ r < 5 - o, cellsAt (glSp p o) (.n (glVars p).tc) (4 * r) ((glC1 p o).getD r psDflt) = true
  tail : ∀ r < 2 - o, loadOf (glSp p o) ((glC1 p o).getD r psDflt).c = some (.n (glVars p).tr, r)
  y0 : loadOf (glSp p o) ((glC1 p o).getD (4 - o) psDflt).c = some (.n 35, 40)
  ysq : ((glC1 p o).getD (5 - o) psDflt).cells = []
  y1 : loadOf (glSp p o) ((glC1 p o).getD (5 - o) psDflt).c = some (.n 35, 41)
  re2 : ((glC1 p o).getD (2 - o) psDflt).c ∈ glU p o
  re3 : ((glC1 p o).getD (3 - o) psDflt).c ∈ glU p o
  ds : ∀ q ∈ (glChains (p + 4 * o)).flatten, q.d ∈ glU p o
  ptok : ∀ v ∈ (glMemFn (p + 4 * o)).params, guestTk (glLayerName p o) v = false
  copies : tokCopies (guestTk (glLayerName p o)) (glMemFn (p + 4 * o)).body = []
  loads : tokLoads (guestTk (glLayerName p o)) (glMemFn (p + 4 * o)).body =
    [(((glC0 p o).getD 0 psDflt).tok, .n 14, 0), (lastTok (glC0 p o), .n 36, 0),
      (((glC1 p o).getD 0 psDflt).tok, .n (glVars p).lp, 0), (lastTok (glC1 p o), .n 14, 12)]
  nodup : (chainsToks (glChains (p + 4 * o))).Nodup
  k14 : .n 14 ∉ glU p o
  k36 : .n 36 ∉ glU p o
  klp : .n (glVars p).lp ∉ glU p o
  ext : (glMem (p + 4 * o)).ext = []
  nvbg : glLayerName p o ≠ fn_idx% «verify_bus_gkr»
  nvbgL : glLoopName p o ≠ fn_idx% «verify_bus_gkr»
  idxL : glIdx (glLoopName p o) = none

/-- **What `glKSLoopChk p o` gives.** -/
structure GlLoopOk (p o : ℕ) : Prop where
  atoms : ∀ a ∈ glLoopAtoms, a ∈ glLSp p o
  body : (glLoopMemFn (p + 4 * o)).body = (glLoopMemFn (p + 4 * o)).body.dropLast ++ [.ret []]
  flat : (glLoopMemFn (p + 4 * o)).body.dropLast.all Stmt.flat = true
  noDisp : (glLoopMemFn (p + 4 * o)).body.dropLast.all noDispB = true
  calls : (glLoopMemFn (p + 4 * o)).body.dropLast.filterMap Main.Stmt.callS =
    [(some (.n 256), glLoopName p o, [.n 258, .n 1, .n 2, .n 3, .n 4, .n 5], [])]
  params : (glLoopMemFn (p + 4 * o)).params = (List.range 6).map V.n
  len : (glLoopChains (p + 4 * o)).length = 1
  len0 : (glLC p o).length = 8
  rounds : ∀ r < 8, cellsAt (glLSp p o) (.n 15) (4 * r) ((glLC p o).getD r psDflt) = true ∧
    loadOf (glLSp p o) ((glLC p o).getD r psDflt).c = some (.n 13, r)
  ds : ∀ q ∈ (glLoopChains (p + 4 * o)).flatten, q.d ∈ glLU p o
  ptok : ∀ v ∈ (glLoopMemFn (p + 4 * o)).params, guestTk (glLoopName p o) v = false
  copies : tokCopies (guestTk (glLoopName p o)) (glLoopMemFn (p + 4 * o)).body = []
  loads : tokLoads (guestTk (glLoopName p o)) (glLoopMemFn (p + 4 * o)).body =
    [(((glLC p o).getD 0 psDflt).tok, .n 8, 0), (lastTok (glLC p o), .n 8, 3)]
  nodup : (chainsToks (glLoopChains (p + 4 * o))).Nodup
  k8 : .n 8 ∉ glLU p o
  ext : (glLoopMem (p + 4 * o)).ext = []

theorem notMem_of_contains_false {l : List V} {x : V} (h : l.contains x = false) : x ∉ l := fun hm => by
  rw [List.contains_iff_mem.mpr hm] at h
  cases h

theorem glOk {p o : ℕ} (hp : p < 4) (ho : o < 2) : GlOk p o := by
  have h := (glKS_chk p hp o ho).1
  simp only [glKSChk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, beq_iff_eq, decide_eq_true_eq,
    List.isEmpty_iff, Bool.not_eq_true', List.mem_range, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22,
    h23, h24, h25, h26, h27, h28, h29, h30, h31⟩ := h
  exact ⟨h1, eq_of_endsRetNil h2, List.all_eq_true.mpr h3, List.all_eq_true.mpr h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, notMem_of_contains_false h25,
    notMem_of_contains_false h26, notMem_of_contains_false h27, h28, h29, h30, h31⟩

theorem glLoopOk {p o : ℕ} (hp : p < 4) (ho : o < 2) : GlLoopOk p o := by
  have h := (glKS_chk p hp o ho).2
  simp only [glKSLoopChk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, beq_iff_eq,
    decide_eq_true_eq, List.isEmpty_iff, Bool.not_eq_true', List.mem_range, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  exact ⟨h1, eq_of_endsRetNil h2, List.all_eq_true.mpr h3, List.all_eq_true.mpr h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, notMem_of_contains_false h15, h16⟩

end
end LeanVM.Guest.B1.Tables
