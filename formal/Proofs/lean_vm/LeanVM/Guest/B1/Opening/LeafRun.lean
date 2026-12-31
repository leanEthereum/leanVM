/-
  LeanVM.Guest.B1.Opening.LeafRun

  A straight-line leaf run in order: a valuation satisfying its atoms, the hints' words given.
-/

module

public import LeanVM.Guest.B1.Sig.Frame
public import LeanVM.Core.Memory.Straight
public import LeanVM.Guest.ListK
public import LeanVM.Core.Vc
import LeanVM.Core.Lemmas
import LeanVM.Core.Value.Tower
import Mathlib.Data.List.GetD

/-!
# A leaf run in order

`runOk spec sts ss k ks ts` checks a block of atoms ending in a return, numbered densely from `k`:
each atom reads values numbered below the next free number and defines the next ones (a constant,
a sum, a product, a copy, a load through a parameter at an offset `spec` lists, a `KECCAK` in a layout of
`16`-byte cells (`plainB`) whose words have a zero top limb (`ts`, the ranges of such values: constants, sums
and copies of them, `KECCAK` outputs, witness words, limbs and the high half of a cell split in two) and whose
half word a zero limb `1` too (`ks`, `LeafFact`), a witness hint into frame cells, a word's limbs hinted), or is
late (`isLate`): a check that values are in `K`, or a store, a load at a cell `sts` lists, whose word
is a value already defined.

`exists_run`: such a block has a valuation satisfying every atom but the late ones, equal to a given
one below `k`, to the witness hints' words `h` (each with a zero top limb, and a zero limb `1` where the block
checks it in `K`) on their cells and to the words' limbs on the limb hints' cells, when the memory holds a word at every load `spec` allows. The
late atoms hold there when their caller shows it from the others (`noLate`, `not_late_of_noLate`).
`runOk_atoms`, `atomOk_kind`: the block is atoms and a return, its loads `spec`'s or `sts`', placing
nothing.

`runOkK` is the check as the kernel evaluates it, equal to `runOk` (`runOkK_eq`): one dispatch a
statement, by the recursors, the next free number evaluated at each step
(`Guest/KernelLit.lean`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory
open LeanVM.Guest.B1.Sig
open LeanVM.Core.Value.Keccak (cellsOfState stateOfCells)

/-- `c && t` by the recursor, `t` evaluated only at `c`. -/
local macro "andK% " c:term:max t:term:max : term =>
  `(Bool.rec (motive := fun _ ↦ Bool) false $t $c)

@[expose] public section

/-! ## The check -/

/-- `v` is the value numbered `i`. -/
def isN (i : ℕ) : V → Bool
  | ⟨[], 0, j⟩ => Nat.beq j i
  | _ => false

/-- `v` is numbered below `k`. -/
def below (k : ℕ) : V → Bool
  | ⟨[], 0, j⟩ => Nat.blt j k
  | _ => false

/-- The values `vs` are numbered `k, k + 1, …`. -/
def consec : ℕ → List V → Bool
  | _, [] => true
  | k, v :: vs => isN k v && consec (k + 1) vs

/-- `v` has a zero top limb by the ranges `ts`: it is numbered in one of them. -/
def topOk (ts : List (ℕ × ℕ)) : V → Bool
  | ⟨[], 0, j⟩ => ts.any fun r ↦ Nat.ble r.1 j && Nat.blt j r.2
  | _ => false

/-- `ks` holds the fact of code `c` on `v` (`LeafFact`). -/
def hasF (ks : List (ℕ × ℕ)) (c : ℕ) : V → Bool
  | ⟨[], 0, j⟩ => ks.any fun r ↦ Nat.beq r.1 j && Nat.beq r.2 c
  | _ => false

/-- `ks` holds that `b` is the low limb of `a`. -/
def lowOf (ks : List (ℕ × ℕ)) (b : V) : V → Bool
  | ⟨[], 0, j⟩ => hasF ks (Nat.add j 4) b
  | _ => false

/-- A load `off` words past `p` is one of `spec`'s: through the parameter `q.1`, at an offset from
`q.2.1` up to `q.2.2`. -/
def loadOk (spec : List (ℕ × ℕ × ℕ)) (p : V) (off : ℕ) : Bool :=
  spec.any fun q ↦ isN q.1 p && Nat.ble q.2.1 off && Nat.blt off q.2.2

/-- The cell `off` words past `p` is one of `sts`': through the parameter `s.1`, at the offset
`s.2`. -/
def storeAt (sts : List (ℕ × ℕ)) (p : V) (off : ℕ) : Bool :=
  sts.any fun s ↦ isN s.1 p && Nat.beq s.2 off

/-- An atom a leaf run leaves to its caller: a store, a load at a cell of `sts`, or a check that values
are in `K`. -/
def isLate (sts : List (ℕ × ℕ)) : Atom → Bool
  | .load _ p off => storeAt sts p off
  | .assertInK _ _ => true
  | _ => false

/-- The values an atom of a leaf run defines, a late one none. -/
def _root_.LeanVM.Core.Atom.defs (sts : List (ℕ × ℕ)) : Atom → List V
  | .const d _ | .add d _ _ | .mul d _ _ | .copy d _ => [d]
  | .load d p off => bif storeAt sts p off then [] else [d]
  | .keccak _ outs _ => outs
  | .hint (.witness _ (.stack cells)) => cells
  | .hint (.limbs _ cells) => cells
  | _ => []

/-- A `KECCAK` that reads its words in the odd layout. -/
def inOdd (f : KeccakFlags) : Bool := match f.read with
  | .odd => true
  | _ => false

/-- A `KECCAK` that writes its state in the odd layout. -/
def outOdd (f : KeccakFlags) : Bool := match f.write with
  | .state .odd => true
  | _ => false

/-- A `KECCAK` that writes its state. -/
def stateOut (f : KeccakFlags) : Bool := match f.write with
  | .state _ => true
  | _ => false

/-- A `KECCAK` in layouts of `16`-byte cells, its output the state or the digest's two cells. -/
def plainB (f : KeccakFlags) : Bool :=
  (match f.read with
    | .even | .odd => true
    | _ => false) &&
  match f.write with
    | .two | .state .even | .state .odd => true
    | _ => false

/-- An atom of a leaf run, the next free number `k`, the facts `ks` (`LeafFact`) and the ranges `ts` of values
with a zero top limb. -/
def atomOk (spec : List (ℕ × ℕ × ℕ)) (sts : List (ℕ × ℕ)) (k : ℕ) (ks ts : List (ℕ × ℕ)) : Atom → Bool
  | .const d _ => isN k d
  | .add d a b | .mul d a b => isN k d && below k a && below k b
  | .copy d s => isN k d && below k s
  | .load d p off => bif storeAt sts p off then below k d else isN k d && loadOk spec p off
  | .assertInK a b => below k a && below k b
  | .keccak ins outs f => Nat.beq ins.length 13 && Nat.beq outs.length (keccakOutCount f) &&
      plainB f && ins.all (below k) && ins.all (topOk ts) &&
      hasF ks 0 (ins.getD (Value.Keccak.halfCell (inOdd f)).val (.n 0)) && consec k outs
  | .hint (.witness _ (.stack cells)) => consec k cells && Nat.blt k (k + cells.length)
  | .hint (.limbs v cells) => below k v && consec k cells && Nat.blt k (k + cells.length)
  | _ => false

/-- `x` added to `l` when `c` holds. -/
def consIf (c : Bool) (x : ℕ × ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) := bif c then x :: l else l

/-- The facts after an atom (`LeafFact`), what a `KECCAK` asks of its half word: a limb `1` is zero in a constant or a
sum of such values, in the half cell of a state written, in a hinted low limb and in a witness word checked in `K`; and
in the high half of a cell, the cell plus its low limb over `Y`. -/
def leafFactsOf (k : ℕ) (ks ts : List (ℕ × ℕ)) : Atom → List (ℕ × ℕ)
  | .const _ c => consIf (decide (c.limb 1 = 0)) (k, 0) (consIf (decide (c = word 1 0 1)) (k, 2) ks)
  | .add _ a b => consIf (hasF ks 0 a && hasF ks 0 b) (k, 0) (consIf (lowOf ks b a) (k, 1) ks)
  | .mul _ a b => consIf (hasF ks 1 a && hasF ks 2 b) (k, 0) ks
  | .assertInK a _ => consIf (hasF ks 3 a) (a.idx, 0) ks
  | .keccak _ _ f => consIf (stateOut f) (k + (Value.Keccak.halfCell (outOdd f)).val, 0) ks
  | .hint (.witness _ (.stack cells)) => (k + cells.length - 1, 3) :: ks
  | .hint (.limbs v _) => consIf (topOk ts v) (k, 0) (consIf (topOk ts v) (k, v.idx + 4) ks)
  | _ => ks

/-- The ranges of values with a zero top limb after an atom: a constant with one, a sum or copy of
such values, the high half of a cell, a `KECCAK`'s outputs, a witness hint's words, a word's limbs. -/
def leafTopsOf (k : ℕ) (ks ts : List (ℕ × ℕ)) : Atom → List (ℕ × ℕ)
  | .const _ c => consIf (decide (c.limb 2 = 0)) (k, k + 1) ts
  | .add _ a b => consIf (topOk ts a && topOk ts b) (k, k + 1) ts
  | .mul _ a b => consIf (hasF ks 1 a && hasF ks 2 b) (k, k + 1) ts
  | .copy _ a => consIf (topOk ts a) (k, k + 1) ts
  | .keccak _ outs _ => (k, k + outs.length) :: ts
  | .hint (.witness _ (.stack cells)) => (k, k + cells.length) :: ts
  | .hint (.limbs _ cells) => (k, k + cells.length) :: ts
  | _ => ts

/-- **A leaf run**: atoms in order from the next free number `k`, then a return. -/
def runOk (spec : List (ℕ × ℕ × ℕ)) (sts : List (ℕ × ℕ)) :
    List Stmt → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], _, _, _ => false
  | .atom a :: ss, k, ks, ts =>
    atomOk spec sts k ks ts a &&
      runOk spec sts ss (k + (a.defs sts).length) (leafFactsOf k ks ts a)
        (leafTopsOf k ks ts a)
  | .ret vs :: ss, k, _, _ => ss.isEmpty && vs.all (below k)
  | _ :: _, _, _, _ => false

/-! ## Numbers -/

theorem isN_eq {i : ℕ} : ∀ {v : V}, isN i v = true → v = .n i
  | ⟨[], 0, j⟩, h => by rw [Nat.eq_of_beq_eq_true h]
  | ⟨[], _ + 1, _⟩, h => by simp [isN] at h
  | ⟨_ :: _, _, _⟩, h => by simp [isN] at h

theorem below_eq {k : ℕ} : ∀ {v : V}, below k v = true → ∃ j < k, v = .n j
  | ⟨[], 0, j⟩, h => ⟨j, by simpa [below] using h, rfl⟩
  | ⟨[], _ + 1, _⟩, h => by simp [below] at h
  | ⟨_ :: _, _, _⟩, h => by simp [below] at h

theorem topOk_eq {ts : List (ℕ × ℕ)} : ∀ {v : V}, topOk ts v = true →
    ∃ j, v = .n j ∧ ∃ r ∈ ts, r.1 ≤ j ∧ j < r.2
  | ⟨[], 0, j⟩, h => by
    simp only [topOk, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    exact ⟨j, rfl, h⟩
  | ⟨[], _ + 1, _⟩, h => by simp [topOk] at h
  | ⟨_ :: _, _, _⟩, h => by simp [topOk] at h

theorem n_inj {i j : ℕ} (h : (V.n i) = .n j) : i = j := by
  simpa [V.n] using h

theorem consec_get : ∀ {k : ℕ} {vs : List V}, consec k vs = true →
    ∀ (c : ℕ) (hc : c < vs.length), vs[c] = .n (k + c)
  | _, [], _, _, hc => absurd hc (by simp)
  | k, v :: vs, h, c, hc => by
    simp only [consec, Bool.and_eq_true] at h
    cases c with
    | zero => exact isN_eq h.1
    | succ c =>
      rw [List.getElem_cons_succ, consec_get h.2 c (by simpa using hc),
        show k + 1 + c = k + (c + 1) by omega]

theorem consec_mem {k : ℕ} {vs : List V} (h : consec k vs = true) {v : V} (hv : v ∈ vs) :
    ∃ j, k ≤ j ∧ j < k + vs.length ∧ v = .n j := by
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hv
  exact ⟨k + c, by omega, by omega, consec_get h c hc⟩

theorem hasF_eq {ks : List (ℕ × ℕ)} {c : ℕ} : ∀ {v : V}, hasF ks c v = true → ∃ j, v = .n j ∧ (j, c) ∈ ks
  | ⟨[], 0, j⟩, h => by
    simp only [hasF, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨i, d⟩, hr, h1, h2⟩ := h
    obtain rfl : i = j := h1
    obtain rfl : d = c := h2
    exact ⟨i, rfl, hr⟩
  | ⟨[], _ + 1, _⟩, h => by simp [hasF] at h
  | ⟨_ :: _, _, _⟩, h => by simp [hasF] at h

theorem lowOf_eq {ks : List (ℕ × ℕ)} {b : V} : ∀ {a : V}, lowOf ks b a = true →
    ∃ i j, a = .n i ∧ b = .n j ∧ (j, i + 4) ∈ ks
  | ⟨[], 0, i⟩, h => by
    obtain ⟨j, rfl, hj⟩ := hasF_eq (show hasF ks (i + 4) b = true from h)
    exact ⟨i, j, rfl, rfl, hj⟩
  | ⟨[], _ + 1, _⟩, h => by simp [lowOf] at h
  | ⟨_ :: _, _, _⟩, h => by simp [lowOf] at h

/-- A load of `spec`: its pointer a parameter of `spec`, its offset in that parameter's range. -/
theorem loadOk_eq {spec : List (ℕ × ℕ × ℕ)} {p : V} {off : ℕ} (h : loadOk spec p off = true) :
    ∃ q ∈ spec, p = .n q.1 ∧ q.2.1 ≤ off ∧ off < q.2.2 := by
  simp only [loadOk, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨q, hq, ⟨hp, hlo⟩, hhi⟩ := h
  exact ⟨q, hq, isN_eq hp, hlo, hhi⟩

/-- A cell of `sts`: its pointer a parameter of `sts`, at that parameter's offset. -/
theorem storeAt_eq {sts : List (ℕ × ℕ)} {p : V} {off : ℕ} (h : storeAt sts p off = true) :
    ∃ s ∈ sts, p = .n s.1 ∧ off = s.2 := by
  simp only [storeAt, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨s, hs, hp, ho⟩ := h
  exact ⟨s, hs, isN_eq hp, (Nat.eq_of_beq_eq_true ho).symm⟩

/-! ## The run -/

theorem getD_lt {l : List E} {n : ℕ} (h : n < l.length) : l.getD n 0 = l[n] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem plainB_read {f : KeccakFlags} (h : plainB f = true) : f.read = Value.Keccak.cellLayout (inOdd f) := by
  obtain ⟨r, w⟩ := f
  cases r <;> first | rfl | simp [plainB] at h

theorem plainB_write {f : KeccakFlags} (h : plainB f = true) :
    f.write = .two ∧ outOdd f = false ∨ f.write = .state (Value.Keccak.cellOutLayout (outOdd f)) := by
  obtain ⟨r, w⟩ := f
  cases w with
  | two => exact Or.inl ⟨rfl, rfl⟩
  | state o => cases o <;> first | exact Or.inr rfl | simp [plainB] at h
  | _ => simp [plainB] at h

/-- Output word `c` of a `KECCAK` in layouts of cells (`plainB`) whose output is `O`: the state's cell `c` in the layout
it is written in, the even one for a digest. -/
def leafOutCell (f : KeccakFlags) (O : KeccakState) (c : ℕ) : E :=
  cellsOfState O (outOdd f) (Fin.ofNat 13 c)

/-- **A `KECCAK` in layouts of cells holds** when its output values are the honest output cells
(`leafOutCell`) of the state its read words hold. -/
theorem keccak_holds_plain {rd : Reader} {σ : Val} {ins outs : List V} {f : KeccakFlags}
    (hpl : plainB f = true) (hi : ins.length = 13)
    (ht : Value.Keccak.TopsZero (cellsOf (ins.map σ)))
    (hh : (cellsOf (ins.map σ) (Value.Keccak.halfCell (inOdd f))).limb 1 = 0)
    (hol : outs.length = keccakOutCount f)
    (hw : ∀ c (hc : c < outs.length), σ outs[c] =
      leafOutCell f (keccakF1600 (stateOfCells (cellsOf (ins.map σ)) (inOdd f))) c) :
    (Atom.keccak ins outs f).Holds rd σ := by
  refine ⟨hi, hol, (Value.Keccak.keccakHolds_cells (plainB_read hpl)).mpr ⟨⟨ht, hh⟩, ?_⟩⟩
  rcases plainB_write hpl with ⟨h2, ho⟩ | hs
  · rw [keccakOutCount, h2] at hol
    match outs, hol, hw with
    | [a, b], _, hw =>
      exact (Value.Keccak.keccakWrites_two h2).mpr
        ⟨(hw 0 (by simp)).trans (by rw [leafOutCell, ho]; rfl), (hw 1 (by simp)).trans (by rw [leafOutCell, ho]; rfl)⟩
  · refine (Value.Keccak.keccakWrites_state hs).mpr fun c ↦ ?_
    have hc : c.val < outs.length := by rw [hol, keccakOutCount, hs]; exact c.isLt
    rw [getD_lt (by rw [List.length_map]; exact hc), List.getElem_map, hw c hc, leafOutCell,
      show Fin.ofNat 13 c.val = c from Fin.ext (Nat.mod_eq_of_lt c.isLt), Value.Keccak.layout_cellOutLayout,
      Value.Keccak.stateWord_cells]

/-- Limb `j` of a word, as a hint of its limbs writes it. -/
def limbWord (x : E) (j : ℕ) : E := ofK ([x.limb 0, x.limb 1, x.limb 2].getD j 0)

/-- The word an atom's run gives a value it defines, a witness hint's `h`'s. -/
noncomputable def _root_.LeanVM.Core.Atom.outV (rd : Reader) (h σ : Val) : Atom → V → E
  | .const _ c, _ => c
  | .add _ a b, _ => σ a + σ b
  | .mul _ a b, _ => σ a * σ b
  | .copy _ s, _ => σ s
  | .load _ p off, _ => (rd ((σ p).limb 0 * addressOfIndex off)).getD 0
  | .keccak ins outs f, v =>
      leafOutCell f (keccakF1600 (stateOfCells (cellsOf (ins.map σ)) (inOdd f)))
        (v.idx - (outs.headD v).idx)
  | .hint (.limbs w cells), v => limbWord (σ w) (v.idx - (cells.headD v).idx)
  | _, v => h v

/-- An atom run on `σ`: the values it defines set. -/
noncomputable def _root_.LeanVM.Core.Atom.run (sts : List (ℕ × ℕ)) (rd : Reader)
    (h σ : Val) (a : Atom) : Val :=
  fun v ↦ if v ∈ a.defs sts then a.outV rd h σ v else σ v

variable {rd : Reader} {h σ : Val} {spec : List (ℕ × ℕ × ℕ)} {sts : List (ℕ × ℕ)}
  {ks ts : List (ℕ × ℕ)} {k : ℕ}

theorem _root_.LeanVM.Core.Atom.run_of_mem {a : Atom} {v : V} (hv : v ∈ a.defs sts) :
    a.run sts rd h σ v = a.outV rd h σ v :=
  ite_eq_left hv

/-- The values an atom defines are numbered from `k`. -/
theorem atomOk_defs {a : Atom} (hok : atomOk spec sts k ks ts a = true) {v : V}
    (hv : v ∈ a.defs sts) : ∃ j, k ≤ j ∧ j < k + (a.defs sts).length ∧ v = .n j := by
  have one : ∀ {d : V}, isN k d = true → v ∈ [d] → ∃ j, k ≤ j ∧ j < k + 1 ∧ v = .n j :=
    fun hd hv ↦ ⟨k, le_rfl, by omega, by rw [List.mem_singleton.mp hv, isN_eq hd]⟩
  cases a with
  | const d c => exact one hok hv
  | add d a b =>
    simp only [atomOk, Bool.and_eq_true] at hok
    exact one hok.1.1 hv
  | mul d a b =>
    simp only [atomOk, Bool.and_eq_true] at hok
    exact one hok.1.1 hv
  | copy d s =>
    simp only [atomOk, Bool.and_eq_true] at hok
    exact one hok.1 hv
  | load d p off =>
    cases hst : storeAt sts p off
    · simp only [atomOk, hst, Bool.cond_false, Bool.and_eq_true] at hok
      simp only [Atom.defs, hst, Bool.cond_false] at hv ⊢
      exact one hok.1 hv
    · simp [Atom.defs, hst] at hv
  | keccak ins outs f =>
    simp only [atomOk, Bool.and_eq_true] at hok
    exact consec_mem hok.2 hv
  | hint x =>
    cases x with
    | witness s d =>
      cases d with
      | stack cells =>
        simp only [atomOk, Bool.and_eq_true] at hok
        exact consec_mem hok.1 hv
      | heap => simp [atomOk] at hok
    | limbs w cells =>
      simp only [atomOk, Bool.and_eq_true] at hok
      exact consec_mem hok.1.2 hv
    | _ => simp [atomOk] at hok
  | assertInK a b => simp [Atom.defs] at hv
  | _ => simp [atomOk] at hok

/-- **A run keeps the values below `k`.** -/
theorem _root_.LeanVM.Core.Atom.run_below {a : Atom} (hok : atomOk spec sts k ks ts a = true)
    {j : ℕ} (hj : j < k) : a.run sts rd h σ (.n j) = σ (.n j) := by
  refine ite_eq_right fun hm ↦ ?_
  obtain ⟨i, hi, -, e⟩ := atomOk_defs hok hm
  have := n_inj e
  omega

/-- A run keeps a value numbered below `k`. -/
theorem _root_.LeanVM.Core.Atom.run_of_below {a : Atom}
    (hok : atomOk spec sts k ks ts a = true) {v : V} (hv : below k v = true) :
    a.run sts rd h σ v = σ v := by
  obtain ⟨j, hj, rfl⟩ := below_eq hv
  exact Atom.run_below hok hj

/-- **An atom's values are numbered below the next free number.** -/
theorem atomOk_vals {a : Atom} (hok : atomOk spec sts k ks ts a = true) (hsp : ∀ q ∈ spec, q.1 < k)
    (hst : ∀ s ∈ sts, s.1 < k) : NumBelow (k + (a.defs sts).length) a.vals := by
  have lo : ∀ {v : V}, below k v = true → ∃ j < k + (a.defs sts).length, v = .n j := fun hv ↦ by
    obtain ⟨j, hj, e⟩ := below_eq hv
    exact ⟨j, by omega, e⟩
  have df : ∀ {v : V}, v ∈ a.defs sts → ∃ j < k + (a.defs sts).length, v = .n j := fun hv ↦ by
    obtain ⟨j, -, hj, e⟩ := atomOk_defs hok hv
    exact ⟨j, hj, e⟩
  intro v hv
  cases a with
  | const d c =>
    simp only [Atom.vals, List.mem_singleton] at hv
    exact df (by simp [Atom.defs, hv])
  | add d a b =>
    simp only [atomOk, Bool.and_eq_true] at hok
    simp only [Atom.vals, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact df (by simp [Atom.defs])
    · exact lo hok.1.2
    · exact lo hok.2
  | mul d a b =>
    simp only [atomOk, Bool.and_eq_true] at hok
    simp only [Atom.vals, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact df (by simp [Atom.defs])
    · exact lo hok.1.2
    · exact lo hok.2
  | copy d s =>
    simp only [atomOk, Bool.and_eq_true] at hok
    simp only [Atom.vals, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact df (by simp [Atom.defs])
    · exact lo hok.2
  | load d p off =>
    simp only [Atom.vals, List.mem_cons, List.not_mem_nil, or_false] at hv
    cases hsa : storeAt sts p off
    · simp only [atomOk, hsa, Bool.cond_false, Bool.and_eq_true] at hok
      rcases hv with rfl | rfl
      · exact df (by simp [Atom.defs, hsa])
      · obtain ⟨q, hq, rfl, -⟩ := loadOk_eq hok.2
        have := hsp q hq
        exact ⟨q.1, by omega, rfl⟩
    · simp only [atomOk, hsa, Bool.cond_true] at hok
      rcases hv with rfl | rfl
      · exact lo hok
      · obtain ⟨s, hs, rfl, -⟩ := storeAt_eq hsa
        have := hst s hs
        exact ⟨s.1, by omega, rfl⟩
  | assertInK a b =>
    simp only [atomOk, Bool.and_eq_true] at hok
    simp only [Atom.vals, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact lo hok.1
    · exact lo hok.2
  | keccak ins outs f =>
    simp only [atomOk, Bool.and_eq_true, List.all_eq_true] at hok
    simp only [Atom.vals, List.mem_append] at hv
    rcases hv with hv | hv
    · exact lo (hok.1.1.1.2 v hv)
    · exact df hv
  | hint x =>
    cases x with
    | witness s d =>
      cases d with
      | stack cells => exact df hv
      | heap => simp [atomOk] at hok
    | limbs w cells =>
      simp only [atomOk, Bool.and_eq_true] at hok
      rcases List.mem_cons.mp hv with rfl | hv
      · exact lo hok.1.1
      · exact df hv
    | _ => simp [atomOk] at hok
  | _ => simp [atomOk] at hok

/-- A fact `r` of a run on `σ` and the witness words `h`, on the value numbered `r.1`, by its code `r.2`: `0`, its limb
`1` is zero; `1`, its limbs `0` and `2` are; `2`, it is `Y⁻¹`; `3`, it is a witness word; `v + 4`, it is the low limb of
value `v < k`, whose top limb is zero. -/
def LeafFact (h σ : Val) (k : ℕ) (r : ℕ × ℕ) : Prop :=
  match r.2 with
  | 0 => (σ (.n r.1)).limb 1 = 0
  | 1 => (σ (.n r.1)).limb 0 = 0 ∧ (σ (.n r.1)).limb 2 = 0
  | 2 => σ (.n r.1) = word 1 0 1
  | 3 => σ (.n r.1) = h (.n r.1)
  | v + 4 => v < k ∧ σ (.n r.1) = ofK ((σ (.n v)).limb 0) ∧ (σ (.n v)).limb 2 = 0

/-- A fact depends on the values below `k` alone. -/
theorem LeafFact.congr {σ' : Val} {k' : ℕ} {r : ℕ × ℕ} (hr : r.1 < k) (hk : k ≤ k')
    (he : ∀ j < k, σ' (.n j) = σ (.n j)) (hf : LeafFact h σ k r) : LeafFact h σ' k' r := by
  obtain ⟨j, c⟩ := r
  match c with
  | 0 | 1 | 2 | 3 => simpa only [LeafFact, he j hr] using hf
  | v + 4 =>
    obtain ⟨hv, h1, h2⟩ := hf
    exact ⟨by omega, by simp only [he j hr, he v hv]; exact ⟨h1, h2⟩⟩

/-- **What a run keeps**: the pointers `spec` loads through and `sts` stores through are
parameters, `spec`'s in `K` and readable; the facts of `ks` hold (`LeafFact`);
the values of `ts` have a zero top limb. -/
structure RunInv (rd : Reader) (h : Val) (spec : List (ℕ × ℕ × ℕ)) (sts : List (ℕ × ℕ)) (ks ts : List (ℕ × ℕ))
    (k : ℕ) (σ : Val) : Prop where
  lt : ∀ q ∈ spec, q.1 < k
  st : ∀ s ∈ sts, s.1 < k
  ptr : ∀ q ∈ spec, IsInK (σ (.n q.1)) ∧
    ∀ off, q.2.1 ≤ off → off < q.2.2 → (rd ((σ (.n q.1)).limb 0 * addressOfIndex off)).isSome
  fact : ∀ r ∈ ks, r.1 < k ∧ LeafFact h σ k r
  top : ∀ r ∈ ts, r.2 ≤ k ∧ ∀ j, r.1 ≤ j → j < r.2 → (σ (.n j)).limb 2 = 0

theorem mem_consIf {c : Bool} {x r : ℕ × ℕ} {l : List (ℕ × ℕ)} (hr : r ∈ consIf c x l) : r ∈ l ∨ (c = true ∧ r = x) := by
  cases c
  · exact Or.inl hr
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl hr

/-- **A value `topOk` names has a zero top limb.** -/
theorem topOk_limb2 (hI : RunInv rd h spec sts ks ts k σ) {v : V} (hv : topOk ts v = true) :
    (σ v).limb 2 = 0 := by
  obtain ⟨j, rfl, r, hr, h1, h2⟩ := topOk_eq hv
  exact (hI.top r hr).2 j h1 h2

/-- **A cell plus its low limb, over `Y`, is its high limb.** -/
theorem mul_yInv_of_limbs {x : E} (h0 : x.limb 0 = 0) (h2 : x.limb 2 = 0) : x * word 1 0 1 = ofK (x.limb 1) := by
  have hx : x = Value.y * ofK (x.limb 1) := E.ext_limb (by simp [h0]) (by simp) (by simp [h2])
  rw [word_y_inv]
  conv_lhs => rw [hx]
  rw [mul_comm Value.y, mul_assoc, mul_inv_cancel₀ y_ne_zero, mul_one]

/-- **What `leafFactsOf` names of a product**: the high half of a cell. -/
theorem high_mul (hI : RunInv rd h spec sts ks ts k σ) {a b : V} (hc : (hasF ks 1 a && hasF ks 2 b) = true) :
    σ a * σ b = ofK ((σ a).limb 1) := by
  rw [Bool.and_eq_true] at hc
  obtain ⟨i, rfl, hi⟩ := hasF_eq hc.1
  obtain ⟨j, rfl, hj⟩ := hasF_eq hc.2
  obtain ⟨h0, h2⟩ : (σ (.n i)).limb 0 = 0 ∧ (σ (.n i)).limb 2 = 0 := (hI.fact _ hi).2
  rw [show σ (.n j) = word 1 0 1 from (hI.fact _ hj).2, mul_yInv_of_limbs h0 h2]

/-- **A run keeps `RunInv`'s facts**: the values below `k` keep theirs, and an atom's new ones hold (`leafFactsOf`), a
witness word checked in `K` having a zero limb `1`. -/
theorem _root_.LeanVM.Core.Atom.run_facts {a : Atom} (hok : atomOk spec sts k ks ts a = true)
    (hL : ∀ x y, a = .assertInK x y → (h x).limb 1 = 0) (hI : RunInv rd h spec sts ks ts k σ) {r : ℕ × ℕ}
    (hr : r ∈ leafFactsOf k ks ts a) :
    r.1 < k + (a.defs sts).length ∧ LeafFact h (a.run sts rd h σ) (k + (a.defs sts).length) r := by
  have old : r ∈ ks → r.1 < k + (a.defs sts).length ∧
      LeafFact h (a.run sts rd h σ) (k + (a.defs sts).length) r := fun hr ↦ by
    obtain ⟨h1, h2⟩ := hI.fact r hr
    exact ⟨by omega, h2.congr h1 (by omega) fun j hj ↦ Atom.run_below hok hj⟩
  have limb1 : ∀ {v : V}, hasF ks 0 v = true → (σ v).limb 1 = 0 := fun hv ↦ by
    obtain ⟨j, rfl, hj⟩ := hasF_eq hv
    exact (hI.fact _ hj).2
  -- The word of the value `k`, when the atom defines it.
  have new : ∀ d : V, isN k d = true → d ∈ a.defs sts → a.run sts rd h σ (.n k) = a.outV rd h σ d := fun d hd hm ↦ by
    have e := isN_eq hd
    subst e
    exact Atom.run_of_mem hm
  cases a with
  | const d c =>
    have hv := new d hok (by simp [Atom.defs])
    rcases mem_consIf hr with hr | ⟨hc, rfl⟩
    · rcases mem_consIf hr with hr | ⟨hc, rfl⟩
      · exact old hr
      · exact ⟨by simp [Atom.defs], hv.trans (of_decide_eq_true hc)⟩
    · exact ⟨by simp [Atom.defs], (congrArg (E.limb · 1) hv).trans (of_decide_eq_true hc)⟩
  | add d a b =>
    simp only [atomOk, Bool.and_eq_true] at hok
    have hv := new d hok.1.1 (by simp [Atom.defs])
    rcases mem_consIf hr with hr | ⟨hc, rfl⟩
    · rcases mem_consIf hr with hr | ⟨hc, rfl⟩
      · exact old hr
      · obtain ⟨i, j, rfl, rfl, hj⟩ := lowOf_eq hc
        obtain ⟨-, h1, h2⟩ := (hI.fact _ hj).2
        refine ⟨by simp [Atom.defs], ?_⟩
        show (Atom.run sts rd h σ _ (.n k)).limb 0 = 0 ∧ (Atom.run sts rd h σ _ (.n k)).limb 2 = 0
        rw [hv]
        simp only at h1 h2
        simp only [Atom.outV, limb_add, h1, ofK_limb_zero, ofK_limb_two, h2, CharTwo.add_self_eq_zero, add_zero, and_self]
    · simp only [Bool.and_eq_true] at hc
      refine ⟨by simp [Atom.defs], (congrArg (E.limb · 1) hv).trans ?_⟩
      simp only [Atom.outV]
      rw [limb_add, limb1 hc.1, limb1 hc.2, add_zero]
  | mul d a b =>
    simp only [atomOk, Bool.and_eq_true] at hok
    have hv := new d hok.1.1 (by simp [Atom.defs])
    rcases mem_consIf hr with hr | ⟨hc, rfl⟩
    · exact old hr
    · exact ⟨by simp [Atom.defs], (congrArg (E.limb · 1) (hv.trans (high_mul hI hc))).trans (ofK_limb_one _)⟩
  | assertInK a b =>
    rcases mem_consIf hr with hr | ⟨hc, rfl⟩
    · exact old hr
    · obtain ⟨j, rfl, hj⟩ := hasF_eq hc
      obtain ⟨hjk, hw⟩ := hI.fact _ hj
      refine ⟨by simpa [Atom.defs] using hjk, ?_⟩
      show (Atom.run sts rd h σ _ (.n j)).limb 1 = 0
      rw [Atom.run_below hok hjk, show σ (.n j) = h (.n j) from hw]
      exact hL _ _ rfl
  | keccak ins outs f =>
    simp only [atomOk, Bool.and_eq_true] at hok
    rcases mem_consIf hr with hr | ⟨hc, rfl⟩
    · exact old hr
    · have hol : outs.length = keccakOutCount f := Nat.eq_of_beq_eq_true hok.1.1.1.1.1.2
      have h13 : outs.length = 13 := by
        rw [hol, keccakOutCount]
        unfold stateOut at hc
        split at hc
        · rename_i hw; rw [hw]; rfl
        · simp at hc
      have hlt : (Value.Keccak.halfCell (outOdd f)).val < outs.length := by
        rw [h13]; exact (Value.Keccak.halfCell (outOdd f)).isLt
      refine ⟨by simp only [Atom.defs]; omega, ?_⟩
      have hm := consec_get hok.2 _ hlt
      have e0 : outs.headD (.n (k + (Value.Keccak.halfCell (outOdd f)).val)) = .n k := by
        cases outs with
        | nil => simp at hlt
        | cons v vs => exact consec_get hok.2 0 (Nat.succ_pos _)
      show (Atom.run sts rd h σ _ (.n (k + (Value.Keccak.halfCell (outOdd f)).val))).limb 1 = 0
      rw [Atom.run_of_mem (show V.n _ ∈ (Atom.keccak ins outs f).defs sts from hm ▸ List.getElem_mem _)]
      simp only [Atom.outV, leafOutCell]
      rw [e0, show (V.n (k + (Value.Keccak.halfCell (outOdd f)).val)).idx - (V.n k).idx =
          (Value.Keccak.halfCell (outOdd f)).val by show k + _ - k = _; omega,
        show Fin.ofNat 13 (Value.Keccak.halfCell (outOdd f)).val = Value.Keccak.halfCell (outOdd f) from
          Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))]
      cases outOdd f <;> rfl
  | hint x =>
    cases x with
    | witness s d =>
      cases d with
      | stack cells =>
        simp only [atomOk, Bool.and_eq_true, Nat.blt_eq] at hok
        rcases List.mem_cons.mp hr with rfl | hr
        · have hlt : cells.length - 1 < cells.length := by omega
          have hm := consec_get hok.1 _ hlt
          rw [show k + (cells.length - 1) = k + cells.length - 1 by omega] at hm
          exact ⟨by simp only [Atom.defs]; omega, Atom.run_of_mem
            (show V.n _ ∈ (Atom.hint (.witness s (.stack cells))).defs sts from hm ▸ List.getElem_mem _)⟩
        · exact old hr
      | heap => exact old hr
    | limbs w cells =>
      have hok' := hok
      simp only [atomOk, Bool.and_eq_true, Nat.blt_eq] at hok'
      obtain ⟨⟨hw, hcs⟩, hlt⟩ := hok'
      have hm := consec_get hcs 0 (by omega)
      have hv : Atom.run sts rd h σ (.hint (.limbs w cells)) (.n k) = ofK ((σ w).limb 0) := by
        rw [Atom.run_of_mem (show V.n k ∈ (Atom.hint (.limbs w cells)).defs sts from hm ▸ List.getElem_mem _)]
        have e0 : cells.headD (.n k) = .n k := by
          cases cells with
          | nil => rfl
          | cons v vs => exact hm
        simp only [Atom.outV]
        rw [e0, Nat.sub_self]
        rfl
      rcases mem_consIf hr with hr | ⟨hc, rfl⟩
      · rcases mem_consIf hr with hr | ⟨hc, rfl⟩
        · exact old hr
        · obtain ⟨i, hi, rfl⟩ := below_eq hw
          obtain ⟨j, e, r, hr, h1, h2⟩ := topOk_eq hc
          obtain rfl := n_inj e
          refine ⟨by simp only [Atom.defs]; omega, show i < _ by omega, ?_⟩
          show Atom.run sts rd h σ _ (.n k) = ofK ((Atom.run sts rd h σ _ (.n i)).limb 0) ∧
            (Atom.run sts rd h σ _ (.n i)).limb 2 = 0
          rw [Atom.run_below hok hi]
          exact ⟨hv, (hI.top r hr).2 i h1 h2⟩
      · exact ⟨by simp only [Atom.defs]; omega, (congrArg (E.limb · 1) hv).trans (ofK_limb_one _)⟩
    | _ => exact old hr
  | _ => exact old hr

/-- **A run keeps `RunInv`'s top limbs**: the values below `k` keep theirs, and a new one has a
zero top limb when `leafTopsOf` adds it. -/
theorem _root_.LeanVM.Core.Atom.run_tops {a : Atom} (hok : atomOk spec sts k ks ts a = true)
    (hK : ∀ v, (h v).limb 2 = 0) (hI : RunInv rd h spec sts ks ts k σ) {r : ℕ × ℕ}
    (hr : r ∈ leafTopsOf k ks ts a) :
    r.2 ≤ k + (a.defs sts).length ∧
      ∀ j, r.1 ≤ j → j < r.2 → (a.run sts rd h σ (.n j)).limb 2 = 0 := by
  have old : r ∈ ts → r.2 ≤ k + (a.defs sts).length ∧
      ∀ j, r.1 ≤ j → j < r.2 → (a.run sts rd h σ (.n j)).limb 2 = 0 := fun hr ↦ by
    obtain ⟨h1, h2⟩ := hI.top r hr
    exact ⟨by omega, fun j hj1 hj2 ↦ by rw [Atom.run_below hok (by omega)]; exact h2 j hj1 hj2⟩
  -- a new value `k`, defined by the atom, whose word has a zero top limb
  have new : ∀ d : V, isN k d = true → d ∈ a.defs sts → (a.outV rd h σ d).limb 2 = 0 →
      r = (k, k + 1) → r.2 ≤ k + (a.defs sts).length ∧
        ∀ j, r.1 ≤ j → j < r.2 → (a.run sts rd h σ (.n j)).limb 2 = 0 := by
    rintro d hd hm hv rfl
    have e := isN_eq hd
    subst e
    refine ⟨by have := List.length_pos_of_mem hm; simp only; omega, fun j hj1 hj2 ↦ ?_⟩
    obtain rfl : j = k := by simp only at hj1 hj2; omega
    rw [Atom.run_of_mem hm]
    exact hv
  have top : ∀ {v : V}, below k v = true → topOk ts v = true → (σ v).limb 2 = 0 :=
    fun _ hv ↦ topOk_limb2 hI hv
  cases a with
  | const d c =>
    rcases mem_consIf hr with hr | ⟨hc, hr⟩
    · exact old hr
    · exact new d hok (by simp [Atom.defs]) (by simpa [Atom.outV] using hc) hr
  | add d a b =>
    simp only [atomOk, Bool.and_eq_true] at hok
    rcases mem_consIf hr with hr | ⟨hc, hr⟩
    · exact old hr
    · simp only [Bool.and_eq_true] at hc
      refine new d hok.1.1 (by simp [Atom.defs]) ?_ hr
      simp only [Atom.outV]
      rw [limb_add, top hok.1.2 hc.1, top hok.2 hc.2, add_zero]
  | mul d a b =>
    simp only [atomOk, Bool.and_eq_true] at hok
    rcases mem_consIf hr with hr | ⟨hc, hr⟩
    · exact old hr
    · refine new d hok.1.1 (by simp [Atom.defs]) ?_ hr
      simp only [Atom.outV]
      rw [high_mul hI hc, ofK_limb_two]
  | copy d s =>
    simp only [atomOk, Bool.and_eq_true] at hok
    rcases mem_consIf hr with hr | ⟨hc, hr⟩
    · exact old hr
    · exact new d hok.1 (by simp [Atom.defs]) (by simpa [Atom.outV] using top hok.2 hc) hr
  | keccak ins outs f =>
    simp only [atomOk, Bool.and_eq_true] at hok
    rcases List.mem_cons.mp hr with rfl | hr
    · refine ⟨by simp [Atom.defs], fun j hj1 hj2 ↦ ?_⟩
      have hm := consec_get hok.2 (j - k) (by simp only at hj1 hj2; omega)
      rw [show k + (j - k) = j by simp only at hj1; omega] at hm
      rw [Atom.run_of_mem (show V.n j ∈ (Atom.keccak ins outs f).defs sts from
        hm ▸ List.getElem_mem _)]
      rfl
    · exact old hr
  | hint x =>
    cases x with
    | witness s d =>
      cases d with
      | stack cells =>
        rcases List.mem_cons.mp hr with rfl | hr
        · refine ⟨by simp [Atom.defs], fun j hj1 hj2 ↦ ?_⟩
          simp only [atomOk, Bool.and_eq_true] at hok
          have hm := consec_get hok.1 (j - k) (by simp only at hj1 hj2; omega)
          rw [show k + (j - k) = j by simp only at hj1; omega] at hm
          rw [Atom.run_of_mem (show V.n j ∈ (Atom.hint (.witness s (.stack cells))).defs sts from
            hm ▸ List.getElem_mem _)]
          exact hK _
        · exact old hr
      | heap => exact old hr
    | limbs w cells =>
      rcases List.mem_cons.mp hr with rfl | hr
      · refine ⟨by simp [Atom.defs], fun j hj1 hj2 ↦ ?_⟩
        simp only [atomOk, Bool.and_eq_true] at hok
        have hm := consec_get hok.1.2 (j - k) (by simp only at hj1 hj2; omega)
        rw [show k + (j - k) = j by simp only at hj1; omega] at hm
        rw [Atom.run_of_mem (show V.n j ∈ (Atom.hint (.limbs w cells)).defs sts from hm ▸ List.getElem_mem _)]
        exact ofK_limb_two _
      · exact old hr
    | _ => exact old hr
  | _ => exact old hr

/-- **A run keeps `RunInv`**, the witness words' top limbs zero, and the limb `1` of those checked in `K`. -/
theorem _root_.LeanVM.Core.Atom.run_inv {a : Atom} (hok : atomOk spec sts k ks ts a = true)
    (hK : ∀ v, (h v).limb 2 = 0) (hL : ∀ x y, a = .assertInK x y → (h x).limb 1 = 0)
    (hI : RunInv rd h spec sts ks ts k σ) :
    RunInv rd h spec sts (leafFactsOf k ks ts a) (leafTopsOf k ks ts a) (k + (a.defs sts).length)
      (a.run sts rd h σ) := by
  refine ⟨fun q hq ↦ by have := hI.lt q hq; omega, fun s hs ↦ by have := hI.st s hs; omega,
    fun q hq ↦ ?_, fun r hr ↦ Atom.run_facts hok hL hI hr, fun r hr ↦ Atom.run_tops hok hK hI hr⟩
  rw [Atom.run_below hok (hI.lt q hq)]
  exact hI.ptr q hq

/-- **An atom that is not late holds after its run.** -/
theorem _root_.LeanVM.Core.Atom.run_holds {a : Atom} (hok : atomOk spec sts k ks ts a = true)
    (hI : RunInv rd h spec sts ks ts k σ) (hns : isLate sts a = false) :
    a.Holds rd (a.run sts rd h σ) := by
  have hok' := hok
  cases a with
  | const d c => exact Atom.run_of_mem (by simp [Atom.defs])
  | add d a b =>
    simp only [atomOk, Bool.and_eq_true] at hok'
    show _ = _ + _
    rw [Atom.run_of_mem (by simp [Atom.defs]), Atom.run_of_below hok hok'.1.2,
      Atom.run_of_below hok hok'.2]
    rfl
  | mul d a b =>
    simp only [atomOk, Bool.and_eq_true] at hok'
    show _ = _ * _
    rw [Atom.run_of_mem (by simp [Atom.defs]), Atom.run_of_below hok hok'.1.2,
      Atom.run_of_below hok hok'.2]
    rfl
  | copy d s =>
    simp only [atomOk, Bool.and_eq_true] at hok'
    show _ = _
    rw [Atom.run_of_mem (by simp [Atom.defs]), Atom.run_of_below hok hok'.2]
    rfl
  | load d p off =>
    have hsa : storeAt sts p off = false := hns
    simp only [atomOk, hsa, Bool.cond_false, Bool.and_eq_true] at hok'
    obtain ⟨q, hq, rfl, hlo, hhi⟩ := loadOk_eq hok'.2
    obtain ⟨hk, hmem⟩ := hI.ptr q hq
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hmem off hlo hhi)
    show IsInK _ ∧ _ = some _
    rw [Atom.run_below (j := q.1) hok (hI.lt q hq),
      Atom.run_of_mem (v := d) (by simp [Atom.defs, hsa])]
    exact ⟨hk, by simp only [Atom.outV, hw, Option.getD_some]⟩
  | assertInK a b => simp [isLate] at hns
  | keccak ins outs f =>
    simp only [atomOk, Bool.and_eq_true, List.all_eq_true] at hok'
    obtain ⟨⟨⟨⟨⟨⟨hin, hout⟩, hpl⟩, hins⟩, htop⟩, hhalf⟩, hc⟩ := hok'
    have hmap : ins.map (Atom.run sts rd h σ (.keccak ins outs f)) = ins.map σ :=
      List.map_congr_left fun v hv ↦ Atom.run_of_below hok (hins v hv)
    have hol : outs.length = keccakOutCount f := Nat.eq_of_beq_eq_true hout
    have hil : ins.length = 13 := Nat.eq_of_beq_eq_true hin
    have hcell : ∀ c : Fin 13, cellsOf (ins.map σ) c = σ (ins[c.val]'(by rw [hil]; exact c.isLt)) := fun c ↦ by
      rw [cellsOf, getD_lt (by rw [List.length_map, hil]; exact c.isLt), List.getElem_map]
    have ht : Value.Keccak.TopsZero
        (cellsOf (ins.map (Atom.run sts rd h σ (.keccak ins outs f)))) := fun c ↦ by
      rw [hmap, hcell]
      exact topOk_limb2 hI (htop _ (List.getElem_mem _))
    have hh : (cellsOf (ins.map (Atom.run sts rd h σ (.keccak ins outs f)))
        (Value.Keccak.halfCell (inOdd f))).limb 1 = 0 := by
      rw [hmap, hcell]
      rw [List.getD_eq_getElem _ _ (by rw [hil]; exact Fin.isLt _)] at hhalf
      obtain ⟨j, e, hj⟩ := hasF_eq hhalf
      rw [e]
      exact (hI.fact _ hj).2
    refine keccak_holds_plain hpl hil ht hh hol fun c hcl ↦ ?_
    have e1 := consec_get hc c hcl
    have e0 : outs.headD outs[c] = .n k := by
      cases outs with
      | nil => simp at hcl
      | cons v vs => exact consec_get hc 0 (Nat.succ_pos _)
    rw [hmap, Atom.run_of_mem (List.getElem_mem hcl)]
    simp only [Atom.outV]
    rw [e0, e1, show (V.n (k + c)).idx - (V.n k).idx = c by show k + c - k = c; omega]
  | hint x => trivial
  | _ => simp [atomOk] at hok

/-! ## A run's valuation -/

/-- **A leaf run has a valuation**: equal to `σ` below `k`, satisfying every atom that is not late, the
witness hints' cells holding `h`'s words, the limb hints' cells their words' limbs. -/
theorem exists_run (hK : ∀ v, (h v).limb 2 = 0) : ∀ (ss : List Stmt) (k : ℕ)
    (ks ts : List (ℕ × ℕ)) (σ : Val), runOk spec sts ss k ks ts = true →
    (∀ x y, Stmt.atom (.assertInK x y) ∈ ss → (h x).limb 1 = 0) → RunInv rd h spec sts ks ts k σ →
    ∃ σ' : Val, (∀ j < k, σ' (.n j) = σ (.n j)) ∧
      (∀ a, Stmt.atom a ∈ ss → isLate sts a = false → a.Holds rd σ') ∧
      (∀ s cells, Stmt.atom (.hint (.witness s (.stack cells))) ∈ ss → ∀ v ∈ cells, σ' v = h v) ∧
      ∀ w cells, Stmt.atom (.hint (.limbs w cells)) ∈ ss →
        ∀ c (hc : c < cells.length), σ' cells[c] = limbWord (σ' w) c
  | [], _, _, _, _, hok, _, _ => by simp [runOk] at hok
  | .atom a :: ss, k, ks, ts, σ, hok, hL, hI => by
    simp only [runOk, Bool.and_eq_true] at hok
    obtain ⟨ha, hss⟩ := hok
    obtain ⟨σ', h1, h2, h3, h4⟩ :=
      exists_run hK ss _ _ _ (a.run sts rd h σ) hss (fun x y hm ↦ hL x y (List.mem_cons_of_mem _ hm))
        (Atom.run_inv ha hK (fun x y e ↦ hL x y (by simp [e])) hI)
    have hag : ∀ v ∈ a.vals, σ' v = a.run sts rd h σ v := fun v hv ↦ by
      obtain ⟨j, hj, rfl⟩ := atomOk_vals ha hI.lt hI.st v hv
      exact h1 j hj
    refine ⟨σ', fun j hj ↦ (h1 j (by omega)).trans (Atom.run_below ha hj), fun b hb hns ↦ ?_,
      fun s cells hb v hv ↦ ?_, fun w cells hb c hc ↦ ?_⟩
    · rcases List.mem_cons.mp hb with e | hb
      · obtain rfl : b = a := by simpa using e
        exact (atom_congr b hag).mpr (Atom.run_holds ha hI hns)
      · exact h2 b hb hns
    · rcases List.mem_cons.mp hb with e | hb
      · obtain rfl : Atom.hint (.witness s (.stack cells)) = a := by simpa using e
        rw [hag v (by simpa [Atom.vals, Hint.vals, Dest.vals] using hv)]
        exact Atom.run_of_mem (by simpa [Atom.defs] using hv)
      · exact h3 s cells hb v hv
    · rcases List.mem_cons.mp hb with e | hb
      · obtain rfl : Atom.hint (.limbs w cells) = a := by simpa using e
        have ho := ha
        simp only [atomOk, Bool.and_eq_true] at ho
        have hm : cells[c] ∈ cells := List.getElem_mem hc
        have e0 : cells.headD cells[c] = .n k := by
          cases cells with
          | nil => simp at hc
          | cons v vs => exact consec_get ho.1.2 0 (Nat.succ_pos _)
        rw [hag cells[c] (by simp [Atom.vals, Hint.vals, hm]), hag w (by simp [Atom.vals, Hint.vals]),
          Atom.run_of_mem (show cells[c] ∈ (Atom.hint (.limbs w cells)).defs sts from hm),
          Atom.run_of_below ha ho.1.1]
        simp only [Atom.outV]
        rw [e0, consec_get ho.1.2 c hc, show (V.n (k + c)).idx - (V.n k).idx = c by
          show k + c - k = c; omega]
      · exact h4 w cells hb c hc
  | .ret vs :: ss, k, _, _, σ, hok, _, _ => by
    simp only [runOk, Bool.and_eq_true, List.isEmpty_iff] at hok
    obtain rfl := hok.1
    exact ⟨σ, fun _ _ ↦ rfl, fun a ha ↦ by simp at ha, fun s cells ha ↦ by simp at ha,
      fun w cells ha ↦ by simp at ha⟩
  | .ite .. :: _, _, _, _, _, hok, _, _ => by simp [runOk] at hok
  | .match_ .. :: _, _, _, _, _, hok, _, _ => by simp [runOk] at hok
  | .call .. :: _, _, _, _, _, hok, _, _ => by simp [runOk] at hok
  | .callIf .. :: _, _, _, _, _, hok, _, _ => by simp [runOk] at hok
  | .dispatch .. :: _, _, _, _, _, hok, _, _ => by simp [runOk] at hok

/-! ## The block's shape -/

/-- **A leaf run is atoms, each passing `atomOk` somewhere, then a return.** -/
theorem runOk_atoms : ∀ (ss : List Stmt) (k : ℕ) (ks ts : List (ℕ × ℕ)), runOk spec sts ss k ks ts = true →
    ∃ (A : List Atom) (vs : List V), ss = A.map Stmt.atom ++ [.ret vs] ∧
      ∀ a ∈ A, ∃ k' ks' ts', atomOk spec sts k' ks' ts' a = true
  | [], _, _, _, hok => by simp [runOk] at hok
  | .atom a :: ss, k, ks, ts, hok => by
    simp only [runOk, Bool.and_eq_true] at hok
    obtain ⟨A, vs, rfl, hA⟩ := runOk_atoms ss _ _ _ hok.2
    refine ⟨a :: A, vs, rfl, fun b hb ↦ ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, _, _, hok.1⟩
    · exact hA b hb
  | .ret vs :: ss, _, _, _, hok => by
    simp only [runOk, Bool.and_eq_true, List.isEmpty_iff] at hok
    obtain rfl := hok.1
    exact ⟨[], vs, rfl, fun _ h ↦ absurd h (by simp)⟩
  | .ite .. :: _, _, _, _, hok => by simp [runOk] at hok
  | .match_ .. :: _, _, _, _, hok => by simp [runOk] at hok
  | .call .. :: _, _, _, _, hok => by simp [runOk] at hok
  | .callIf .. :: _, _, _, _, hok => by simp [runOk] at hok
  | .dispatch .. :: _, _, _, _, hok => by simp [runOk] at hok

/-- **An atom of a leaf run places nothing and loads as `spec` says or stores as `sts` says.** -/
theorem atomOk_kind {a : Atom} (hok : atomOk spec sts k ks ts a = true) :
    atomAllocB a = false ∧ atomAddr? a = none ∧
      ∀ q, atomLoad? a = some q → (∃ r ∈ spec, q.1 = .n r.1 ∧ r.2.1 ≤ q.2 ∧ q.2 < r.2.2) ∨
        ∃ s ∈ sts, q.1 = .n s.1 ∧ q.2 = s.2 := by
  cases a with
  | load d p off =>
    refine ⟨rfl, rfl, fun q hq ↦ ?_⟩
    simp only [atomLoad?, Option.some.injEq] at hq
    subst hq
    cases hsa : storeAt sts p off
    · simp only [atomOk, hsa, Bool.cond_false, Bool.and_eq_true] at hok
      exact Or.inl (loadOk_eq hok.2)
    · exact Or.inr (storeAt_eq hsa)
  | hint x =>
    cases x with
    | witness s d => exact ⟨rfl, rfl, fun q hq ↦ by simp [atomLoad?] at hq⟩
    | limbs w d => exact ⟨rfl, rfl, fun q hq ↦ by simp [atomLoad?] at hq⟩
    | _ => simp [atomOk] at hok
  | frameAddr p run => simp [atomOk] at hok
  | _ => exact ⟨rfl, rfl, fun q hq ↦ by simp [atomLoad?] at hq⟩

/-! ## Blocks without late atoms -/

/-- No statement of `ss` is a load or a check that values are in `K`. -/
def noLate (ss : List Stmt) : Bool := ss.all fun s ↦ match s with
  | .atom (.load ..) => false
  | .atom (.assertInK ..) => false
  | _ => true

theorem noLate_append (xs ys : List Stmt) : noLate (xs ++ ys) = (noLate xs && noLate ys) :=
  List.all_append

theorem noLate_flatten_map {α : Type} {f : α → List Stmt} : ∀ {l : List α},
    (∀ a ∈ l, noLate (f a) = true) → noLate (l.map f).flatten = true
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, List.flatten_cons, noLate_append, h a (by simp),
      noLate_flatten_map fun b hb ↦ h b (by simp [hb])]
    rfl

/-- A mapped list of statements has no late atom when no image has one. -/
theorem noLate_map {α : Type} {l : List α} {f : α → Stmt} (h : ∀ a, noLate [f a] = true) :
    noLate (l.map f) = true :=
  List.all_eq_true.mpr fun s hs ↦ by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hs
    simpa [noLate] using h a

/-- **An atom of a block without late atoms is not late.** -/
theorem not_late_of_noLate {ss : List Stmt} (h : noLate ss = true) (sts : List (ℕ × ℕ))
    {a : Atom} (ha : Stmt.atom a ∈ ss) : isLate sts a = false := by
  have := List.all_eq_true.mp h _ ha
  cases a with
  | load d p off => exact absurd this (by simp)
  | assertInK a b => exact absurd this (by simp)
  | _ => rfl

/-! ## The check, as the kernel evaluates it

The kernel caches a closed term's value within a declaration. A value's number is such a term
(`numS`), read once however many atoms name the value, and so is a test on it. A test guards what
follows it by `Bool.rec` (`andK%`): an `&&` costs the kernel a step more. An atom's check ends in a
constant (`succK`, or `atomK` through the walk), where the kernel's head reduction stops, so a long
block nests no calls. -/

/-- One more than `v`'s number, `0` for a value that is no number. -/
noncomputable def numS (v : V) : ℕ :=
  V.rec (motive := fun _ ↦ ℕ) (fun p t j ↦ List.rec (motive := fun _ ↦ ℕ)
    (Nat.rec (motive := fun _ ↦ ℕ) (Nat.succ j) (fun _ _ ↦ 0) t) (fun _ _ _ ↦ 0) p) v

/-- `isN`. -/
noncomputable def isNK (i : ℕ) (v : V) : Bool := Nat.beq (numS v) (Nat.succ i)

/-- `below`. -/
noncomputable def belowK (k : ℕ) (v : V) : Bool := andK% (Nat.ble (numS v) k) (Nat.ble 1 (numS v))

/-- `topOk`. -/
noncomputable def topOkK (ts : List (ℕ × ℕ)) (v : V) : Bool :=
  andK% (Nat.ble 1 (numS v))
    (ListK.anyK ts fun r ↦ Nat.ble (Nat.succ r.1) (numS v) && Nat.ble (numS v) r.2)

/-- `hasF`. -/
noncomputable def hasFK (ks : List (ℕ × ℕ)) (c : ℕ) (v : V) : Bool :=
  andK% (Nat.ble 1 (numS v)) (ListK.anyK ks fun r ↦ Nat.beq (Nat.succ r.1) (numS v) && Nat.beq r.2 c)

/-- `lowOf`. -/
noncomputable def lowOfK (ks : List (ℕ × ℕ)) (b a : V) : Bool :=
  andK% (Nat.ble 1 (numS a)) (hasFK ks (Nat.add (numS a) 3) b)

/-- `loadOk`. -/
noncomputable def loadOkK (spec : List (ℕ × ℕ × ℕ)) (p : V) (off : ℕ) : Bool :=
  ListK.anyK spec fun q ↦ isNK q.1 p && Nat.ble q.2.1 off && Nat.blt off q.2.2

/-- `storeAt`. -/
noncomputable def storeAtK (sts : List (ℕ × ℕ)) (p : V) (off : ℕ) : Bool :=
  ListK.anyK sts fun s ↦ isNK s.1 p && Nat.beq s.2 off

/-- `nx` at the number after `k`, evaluated first: a number handed on as `Nat.succ k` is evaluated
by nothing, and grows by a step an atom. -/
noncomputable def succK (k : ℕ) (nx : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ ↦ Bool) (nx 0) (fun m _ ↦ nx (Nat.succ m)) (Nat.succ k)

/-- `consec k vs`, then `nx` at the number after them. -/
noncomputable def consecK (vs : List V) (k : ℕ) (nx : ℕ → Bool) : Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) nx (fun v _ ih k ↦ andK% (isNK k v) (succK k ih)) vs k

/-- The checker's sets: the facts, the ranges with a zero top limb. -/
abbrev LeafSets : Type := List (ℕ × ℕ) × List (ℕ × ℕ)

/-- A hint of a leaf run, then `nx` at the next free number and the sets. -/
noncomputable def hintK : Hint → ℕ → LeafSets → (ℕ → LeafSets → Bool) → Bool :=
  Hint.rec (motive := fun _ ↦ ℕ → LeafSets → (ℕ → LeafSets → Bool) → Bool)
    (fun _ d k S nx ↦ Dest.rec (motive := fun _ ↦ Bool)
      (fun cells ↦ consecK cells k fun k' ↦ andK% (Nat.blt k k') (nx k' ((k' - 1, 3) :: S.1, (k, k') :: S.2)))
      (fun _ _ _ ↦ false) d)
    (fun _ _ _ _ _ _ _ ↦ false) (fun _ _ _ _ _ _ ↦ false) (fun _ _ _ _ _ _ _ _ _ _ ↦ false)
    (fun _ _ _ _ _ _ _ _ ↦ false)
    (fun v cells k S nx ↦ andK% (belowK k v) (consecK cells k fun k' ↦ andK% (Nat.blt k k')
      (nx k' (consIf (topOkK S.2 v) (k, 0) (consIf (topOkK S.2 v) (k, v.idx + 4) S.1), (k, k') :: S.2))))
    (fun _ _ _ _ _ _ _ ↦ false) (fun _ _ _ _ _ ↦ false) (fun _ _ _ _ _ ↦ false)
    (fun _ _ _ _ _ ↦ false)

/-- An atom of a leaf run (`atomOk`), then `nx` at the next free number and the sets: one dispatch
on the atom, its cases closed terms. -/
noncomputable def atomK : Atom → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ) → ℕ → LeafSets →
    (ℕ → LeafSets → Bool) → Bool :=
  Atom.rec (motive := fun _ ↦ List (ℕ × ℕ × ℕ) → List (ℕ × ℕ) → ℕ → LeafSets →
      (ℕ → LeafSets → Bool) → Bool)
    (fun d c _ _ k S nx ↦ andK% (isNK k d) (succK k fun k' ↦
      nx k' (consIf (decide (c.limb 1 = 0)) (k, 0) (consIf (decide (c = word 1 0 1)) (k, 2) S.1),
        consIf (decide (c.limb 2 = 0)) (k, k + 1) S.2)))
    (fun d a b _ _ k S nx ↦ andK% (isNK k d) (andK% (belowK k a) (andK% (belowK k b)
      (succK k fun k' ↦ nx k' (consIf (hasFK S.1 0 a && hasFK S.1 0 b) (k, 0) (consIf (lowOfK S.1 b a) (k, 1) S.1),
        consIf (topOkK S.2 a && topOkK S.2 b) (k, k + 1) S.2)))))
    (fun d a b _ _ k S nx ↦ andK% (isNK k d) (andK% (belowK k a) (andK% (belowK k b)
      (succK k fun k' ↦ nx k' (consIf (hasFK S.1 1 a && hasFK S.1 2 b) (k, 0) S.1,
        consIf (hasFK S.1 1 a && hasFK S.1 2 b) (k, k + 1) S.2)))))
    (fun d a _ _ k S nx ↦ andK% (isNK k d) (andK% (belowK k a)
      (succK k fun k' ↦ nx k' (S.1, consIf (topOkK S.2 a) (k, k + 1) S.2))))
    (fun d p off spec sts k S nx ↦ Bool.rec (motive := fun _ ↦ Bool)
      (andK% (isNK k d) (andK% (loadOkK spec p off) (succK k fun k' ↦ nx k' S)))
      (andK% (belowK k d) (nx k S)) (storeAtK sts p off))
    (fun _ _ _ _ _ _ _ ↦ false) (fun _ _ _ _ _ _ _ _ ↦ false)
    (fun _ _ _ _ _ _ _ _ _ _ ↦ false)
    (fun a b _ _ k S nx ↦ andK% (belowK k a) (andK% (belowK k b)
      (nx k (consIf (hasFK S.1 3 a) (a.idx, 0) S.1, S.2))))
    (fun ins outs f _ _ k S nx ↦ Nat.beq ins.length 13 && Nat.beq outs.length (keccakOutCount f) &&
      plainB f && ListK.allK ins (belowK k) && ListK.allK ins (topOkK S.2) &&
      hasFK S.1 0 (ins.getD (Value.Keccak.halfCell (inOdd f)).val (.n 0)) && consecK outs k fun k' ↦
        nx k' (consIf (stateOut f) (k + (Value.Keccak.halfCell (outOdd f)).val, 0) S.1, (k, k') :: S.2))
    (fun _ _ _ _ _ _ _ ↦ false) (fun x _ _ k S nx ↦ hintK x k S nx)
    (fun _ _ _ _ _ _ _ ↦ false)

/-- **`runOk`, as the kernel evaluates it.** -/
noncomputable def runOkK (spec : List (ℕ × ℕ × ℕ)) (sts : List (ℕ × ℕ)) (ss : List Stmt) :
    ℕ → LeafSets → Bool :=
  List.rec (motive := fun _ ↦ ℕ → LeafSets → Bool) (fun _ _ ↦ false)
    (fun s ss ih k S ↦ Stmt.casesOn (motive_1 := fun _ ↦ Bool) s
      (fun a ↦ atomK a spec sts k S ih) (fun _ _ _ ↦ false) (fun _ _ ↦ false)
      (fun _ _ _ ↦ false) (fun _ _ _ ↦ false) (fun _ _ _ _ ↦ false)
      (fun vs ↦ List.rec (motive := fun _ ↦ Bool) (ListK.allK vs (belowK k))
        (fun _ _ _ ↦ false) ss)) ss

theorem andK_eq (c t : Bool) : andK% c t = (c && t) := by cases c <;> rfl

theorem isNK_eq (i : ℕ) (v : V) : isNK i v = isN i v := by
  obtain ⟨p, t, j⟩ := v
  cases p <;> cases t <;> rfl

theorem belowK_eq (k : ℕ) : belowK k = below k := by
  funext ⟨p, t, j⟩
  cases p with
  | cons => show andK% (Nat.ble 0 k) false = false; rw [andK_eq, Bool.and_false]
  | nil =>
    cases t with
    | succ => show andK% (Nat.ble 0 k) false = false; rw [andK_eq, Bool.and_false]
    | zero =>
      show andK% (Nat.blt j k) (Nat.ble 1 (j + 1)) = Nat.blt j k
      rw [andK_eq, Nat.ble_eq_true_of_le (Nat.succ_le_succ (Nat.zero_le j)), Bool.and_true]

theorem topOkK_eq (ts : List (ℕ × ℕ)) : topOkK ts = topOk ts := by
  funext ⟨p, t, j⟩
  cases p with
  | cons => rfl
  | nil =>
    cases t with
    | succ => rfl
    | zero =>
      show andK% (Nat.ble 1 (j + 1))
        (ListK.anyK ts fun r ↦ Nat.ble (Nat.succ r.1) (j + 1) && Nat.ble (j + 1) r.2) = _
      rw [andK_eq, Nat.ble_eq_true_of_le (Nat.succ_le_succ (Nat.zero_le j)), Bool.true_and,
        ListK.anyK_eq]
      rfl

theorem loadOkK_eq (spec : List (ℕ × ℕ × ℕ)) (p : V) (off : ℕ) :
    loadOkK spec p off = loadOk spec p off := by
  unfold loadOkK loadOk
  rw [ListK.anyK_eq]
  exact congrArg _ (funext fun q ↦ by rw [isNK_eq])

theorem hasFK_eq (ks : List (ℕ × ℕ)) (c : ℕ) : hasFK ks c = hasF ks c := by
  funext ⟨p, t, j⟩
  cases p with
  | cons => rfl
  | nil =>
    cases t with
    | succ => rfl
    | zero =>
      show andK% (Nat.ble 1 (j + 1))
        (ListK.anyK ks fun r ↦ Nat.beq (Nat.succ r.1) (j + 1) && Nat.beq r.2 c) = _
      rw [andK_eq, Nat.ble_eq_true_of_le (Nat.succ_le_succ (Nat.zero_le j)), Bool.true_and,
        ListK.anyK_eq]
      rfl

theorem lowOfK_eq (ks : List (ℕ × ℕ)) (b : V) : lowOfK ks b = lowOf ks b := by
  funext ⟨p, t, j⟩
  cases p with
  | cons => rfl
  | nil =>
    cases t with
    | succ => rfl
    | zero =>
      show andK% (Nat.ble 1 (j + 1)) (hasFK ks (Nat.add (j + 1) 3) b) = _
      rw [andK_eq, Nat.ble_eq_true_of_le (Nat.succ_le_succ (Nat.zero_le j)), Bool.true_and, hasFK_eq,
        show Nat.add (j + 1) 3 = Nat.add j 4 from Nat.succ_add j 3]
      rfl

theorem storeAtK_eq (sts : List (ℕ × ℕ)) (p : V) (off : ℕ) :
    storeAtK sts p off = storeAt sts p off := by
  unfold storeAtK storeAt
  rw [ListK.anyK_eq]
  exact congrArg _ (funext fun s ↦ by rw [isNK_eq])

theorem succK_eq (k : ℕ) (nx : ℕ → Bool) : succK k nx = nx (k + 1) := rfl

theorem consecK_eq : ∀ (vs : List V) (k : ℕ) (nx : ℕ → Bool),
    consecK vs k nx = (consec k vs && nx (k + vs.length))
  | [], _, _ => by simp [consecK, consec]
  | v :: vs, k, nx => by
    show andK% (isNK k v) (succK k fun k' ↦ consecK vs k' nx) = _
    rw [andK_eq, isNK_eq, succK_eq, consecK_eq vs, consec, List.length_cons, Bool.and_assoc,
      show k + 1 + vs.length = k + (vs.length + 1) by omega]

/-- **`atomK` is `atomOk`**, then the rest at the next free number and the sets. -/
theorem atomK_eq (a : Atom) (nx : ℕ → LeafSets → Bool) :
    atomK a spec sts k (ks, ts) nx =
      (atomOk spec sts k ks ts a &&
        nx (k + (a.defs sts).length) (leafFactsOf k ks ts a, leafTopsOf k ks ts a)) := by
  cases a with
  | const d c =>
    show andK% (isNK k d) (succK k fun k' ↦
        nx k' (consIf (decide (c.limb 1 = 0)) (k, 0) (consIf (decide (c = word 1 0 1)) (k, 2) ks),
          consIf (decide (c.limb 2 = 0)) (k, k + 1) ts)) = _
    rw [andK_eq, isNK_eq, succK_eq]
    rfl
  | add d a b =>
    show andK% (isNK k d) (andK% (belowK k a) (andK% (belowK k b) (succK k fun k' ↦
      nx k' (consIf (hasFK ks 0 a && hasFK ks 0 b) (k, 0) (consIf (lowOfK ks b a) (k, 1) ks),
        consIf (topOkK ts a && topOkK ts b) (k, k + 1) ts)))) = _
    simp [andK_eq, isNK_eq, belowK_eq, succK_eq, topOkK_eq, hasFK_eq, lowOfK_eq, atomOk, Atom.defs, leafFactsOf,
      leafTopsOf, Bool.and_assoc]
  | mul d a b =>
    show andK% (isNK k d) (andK% (belowK k a) (andK% (belowK k b) (succK k fun k' ↦
      nx k' (consIf (hasFK ks 1 a && hasFK ks 2 b) (k, 0) ks,
        consIf (hasFK ks 1 a && hasFK ks 2 b) (k, k + 1) ts)))) = _
    simp [andK_eq, isNK_eq, belowK_eq, succK_eq, hasFK_eq, atomOk, Atom.defs, leafFactsOf, leafTopsOf,
      Bool.and_assoc]
  | copy d a =>
    show andK% (isNK k d) (andK% (belowK k a)
      (succK k fun k' ↦ nx k' (ks, consIf (topOkK ts a) (k, k + 1) ts))) = _
    simp [andK_eq, isNK_eq, belowK_eq, succK_eq, topOkK_eq, atomOk, Atom.defs, leafFactsOf,
      leafTopsOf, Bool.and_assoc]
  | load d p off =>
    show Bool.rec (motive := fun _ ↦ Bool)
      (andK% (isNK k d) (andK% (loadOkK spec p off) (succK k fun k' ↦ nx k' (ks, ts))))
      (andK% (belowK k d) (nx k (ks, ts))) (storeAtK sts p off) = _
    simp only [andK_eq, isNK_eq, belowK_eq, loadOkK_eq, storeAtK_eq, succK_eq]
    cases hsa : storeAt sts p off <;>
      simp [atomOk, Atom.defs, leafFactsOf, leafTopsOf, hsa, Bool.and_assoc]
  | assertInK a b =>
    show andK% (belowK k a) (andK% (belowK k b) (nx k (consIf (hasFK ks 3 a) (a.idx, 0) ks, ts))) = _
    simp [andK_eq, belowK_eq, hasFK_eq, atomOk, Atom.defs, leafFactsOf, leafTopsOf, Bool.and_assoc]
  | keccak ins outs f =>
    show (Nat.beq ins.length 13 && Nat.beq outs.length (keccakOutCount f) && plainB f &&
      ListK.allK ins (belowK k) && ListK.allK ins (topOkK ts) &&
      hasFK ks 0 (ins.getD (Value.Keccak.halfCell (inOdd f)).val (.n 0)) &&
      consecK outs k fun k' ↦
        nx k' (consIf (stateOut f) (k + (Value.Keccak.halfCell (outOdd f)).val, 0) ks, (k, k') :: ts)) = _
    simp only [consecK_eq, belowK_eq, hasFK_eq, topOkK_eq, ListK.allK_eq, atomOk, Atom.defs,
      leafFactsOf, leafTopsOf, Bool.and_assoc]
  | hint x =>
    cases x with
    | witness s d =>
      cases d with
      | stack cells =>
        show consecK cells k (fun k' ↦ andK% (Nat.blt k k') (nx k' ((k' - 1, 3) :: ks, (k, k') :: ts))) = _
        rw [consecK_eq, andK_eq, ← Bool.and_assoc]; rfl
      | heap => rfl
    | limbs w cells =>
      show andK% (belowK k w) (consecK cells k fun k' ↦ andK% (Nat.blt k k')
        (nx k' (consIf (topOkK ts w) (k, 0) (consIf (topOkK ts w) (k, w.idx + 4) ks), (k, k') :: ts))) = _
      rw [andK_eq, belowK_eq, consecK_eq, andK_eq, topOkK_eq, ← Bool.and_assoc, ← Bool.and_assoc]
      rfl
    | _ => rfl
  | _ => rfl

/-- **The kernel's form is the check.** -/
theorem runOkK_eq : ∀ (ss : List Stmt) (k : ℕ) (ks ts : List (ℕ × ℕ)),
    runOkK spec sts ss k (ks, ts) = runOk spec sts ss k ks ts
  | [], _, _, _ => rfl
  | .atom a :: ss, k, ks, ts => by
    show atomK a spec sts k (ks, ts) (runOkK spec sts ss) = _
    rw [atomK_eq, runOkK_eq ss, runOk]
  | .ret vs :: ss, k, _, _ => by
    show List.rec (motive := fun _ ↦ Bool) (ListK.allK vs (belowK k)) (fun _ _ _ ↦ false) ss = _
    rw [belowK_eq, ListK.allK_eq]
    cases ss <;> simp [runOk]
  | .ite .. :: _, _, _, _ => rfl
  | .match_ .. :: _, _, _, _ => rfl
  | .call .. :: _, _, _, _ => rfl
  | .callIf .. :: _, _, _, _ => rfl
  | .dispatch .. :: _, _, _, _ => rfl

/-- The first of two checks decided together. -/
theorem band_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact h
  · rfl

/-- The second of two checks decided together. -/
theorem band_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact absurd h Bool.false_ne_true
  · exact h

/-- **A body equal to a template that passes the kernel's form is a leaf run.** -/
theorem runOk_of_body {body tmpl : List Stmt} (hb : body = tmpl)
    (h : runOkK spec sts body k (ks, ts) = true) : runOk spec sts tmpl k ks ts = true := by
  rw [← hb, ← runOkK_eq]
  exact h

end
end LeanVM.Guest.B1
