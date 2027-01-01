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
import LeanVM.Guest.LitRef
import Mathlib.Data.List.GetD

/-!
# A leaf run in order

`runOk spec sts ss k ks ts` checks a block of atoms ending in a return, numbered densely from `k`:
each atom reads values numbered below the next free number and defines the next ones (a constant,
a sum, a product, a copy, a load through a parameter at an offset `spec` lists, a `KECCAK` in a layout of
`16`-byte cells (`cellFlags`) whose words have a zero top limb (`ts`, the ranges of such values: constants, sums
and copies of them, `KECCAK` outputs, witness words and limbs) and whose half word a zero limb `1` too (`ks`,
`LeafFact`), a witness hint into frame cells, a word's limbs hinted), checks that a value is the sum of its two hinted
halves (`splitOk`), or is late (`isLate`): a check that values are in `K`, or a store, a load at a cell `sts` lists,
whose word is a value already defined.

`exists_run`: such a block has a valuation satisfying every atom but the late ones, equal to a given
one below `k`, to the witness hints' words `h` (each with a zero top limb, and a zero limb `1` where the block
checks it in `K`) on their cells and to the words' limbs on the limb hints' cells, when the memory holds a word at every
load `spec` allows. The late atoms hold there when their caller shows it from the others (`noLate`,
`not_late_of_noLate`). `runOk_atoms`, `atomOk_kind`: the block is atoms and a return, its loads `spec`'s or `sts`',
placing nothing.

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

/-- Fact on a value: its limb `1` is zero. The facts' codes are numbers, which the kernel compares natively; `LeafFact`
says what each means. -/
@[match_pattern] abbrev fLimb1 : ℕ := 0

/-- Fact on a value: it is a witness word. -/
@[match_pattern] abbrev fWit : ℕ := 1

/-- Fact on a value: it is `Y`. -/
@[match_pattern] abbrev fY : ℕ := 2

/-- Fact on a value: it is the low limb of the fact's parameter, a value with a zero top limb. -/
@[match_pattern] abbrev fLow : ℕ := 3

/-- Fact on a value: it is the high limb of the fact's parameter. -/
@[match_pattern] abbrev fHigh : ℕ := 4

/-- Fact on a value: it is `Y` times the fact's parameter. -/
@[match_pattern] abbrev fMulY : ℕ := 5

/-- `ks` holds the fact of code `c` and parameter `w` on `v` (`LeafFact`). -/
def hasF (ks : List (ℕ × ℕ × ℕ)) (c w : ℕ) : V → Bool
  | ⟨[], 0, j⟩ => ks.any fun r ↦ Nat.beq r.1 j && Nat.beq r.2.1 c && Nat.beq r.2.2 w
  | _ => false

/-- `ks` holds that `b` is `Y` times the high limb of the value numbered `d`. -/
def highOf (ks : List (ℕ × ℕ × ℕ)) (d : ℕ) : V → Bool
  | ⟨[], 0, j⟩ => ks.any fun r ↦ Nat.beq r.1 j && Nat.beq r.2.1 fMulY &&
      ks.any fun q ↦ Nat.beq q.1 r.2.2 && Nat.beq q.2.1 fHigh && Nat.beq q.2.2 d
  | _ => false

/-- `ks` holds that the value numbered `d` is `a + b`, its low limb and `Y` times its high one. -/
def splitOk (ks : List (ℕ × ℕ × ℕ)) (d : ℕ) (a b : V) : Bool := hasF ks fLow d a && highOf ks d b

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

/-- The values an atom of a leaf run defines, a late one and the check of two halves (a sum of later values) none. -/
def _root_.LeanVM.Core.Atom.defs (sts : List (ℕ × ℕ)) : Atom → List V
  | .const d _ | .mul d _ _ | .copy d _ => [d]
  | .add d a _ => bif Nat.blt d.idx a.idx then [] else [d]
  | .load d p off => bif storeAt sts p off then [] else [d]
  | .keccak _ outs _ => outs
  | .hint (.witness _ (.stack cells)) => cells
  | .hint (.limbs _ cells) => cells
  | _ => []

/-- A `KECCAK` that reads its words in layout `1`. -/
def inputIs1 (f : KeccakFlags) : Bool := match f.input with
  | 1 => true
  | _ => false

/-- A `KECCAK` that writes its state in layout `1`. -/
def outputIs1 (f : KeccakFlags) : Bool := match f.output with
  | 1 => true
  | _ => false

/-- A `KECCAK` that writes its state, in one of the output layouts `0` to `6`. -/
def stateOut (f : KeccakFlags) : Bool := Nat.blt f.output.val 7

/-- Whether each word of a layout holds `16` bytes, `8`, or, in a state's last words, `24`. -/
def cellSizes (sizes : List ℕ) : Bool := sizes.all fun n ↦ Nat.beq n 16 || Nat.beq n 8 || Nat.beq n 24

/-- A `KECCAK` in layouts of `16`-byte cells: it writes the state or the digest's two cells (`cellFlags_write`). -/
def cellFlags (f : KeccakFlags) : Bool := cellSizes f.input.sizes && cellSizes f.output.sizes

/-- An atom of a leaf run, the next free number `k`, the facts `ks` (`LeafFact`) and the ranges `ts` of values
with a zero top limb. -/
def atomOk (spec : List (ℕ × ℕ × ℕ)) (sts : List (ℕ × ℕ)) (k : ℕ) (ks : List (ℕ × ℕ × ℕ))
    (ts : List (ℕ × ℕ)) : Atom → Bool
  | .const d _ => isN k d
  | .add d a b => bif Nat.blt d.idx a.idx then below k d && splitOk ks d.idx a b else isN k d && below k a && below k b
  | .mul d a b => isN k d && below k a && below k b
  | .copy d s => isN k d && below k s
  | .load d p off => bif storeAt sts p off then below k d else isN k d && loadOk spec p off
  | .assertInK a b => below k a && below k b
  | .keccak ins outs f => Nat.beq ins.length 12 && Nat.beq outs.length (keccakOutCount f) &&
      cellFlags f && ins.all (below k) && (ins.take 9).all (topOk ts) && topOk ts (ins.getD 11 (.n 0)) &&
      hasF ks fLimb1 0 (ins.getD (Value.Keccak.halfCell (inputIs1 f)).val (.n 0)) && consec k outs
  | .hint (.witness _ (.stack cells)) => consec k cells && Nat.blt k (k + cells.length)
  | .hint (.limbs v cells) => below k v && consec k cells && Nat.blt k (k + cells.length)
  | _ => false

/-- `x` added to `l` when `c` holds. -/
def consIf {α : Type} (c : Bool) (x : α) (l : List α) : List α := bif c then x :: l else l

/-- The facts on the limbs of `v`, whose top limb is zero, hinted at `k` and `m`. -/
def limbFacts (k m v : ℕ) (ks : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  (k, fLimb1, 0) :: (m, fLimb1, 0) :: (k, fLow, v) :: (m, fHigh, v) :: ks

/-- The facts after an atom (`LeafFact`), what a `KECCAK` asks of its half word: a limb `1` is zero in a constant or a
sum of such values, in the half cell of a state written, in a word's hinted limbs and in a witness word checked in `K`.
The others say what a word's halves are, for the check of their sum. -/
def leafFactsOf (k : ℕ) (ks : List (ℕ × ℕ × ℕ)) (ts : List (ℕ × ℕ)) : Atom → List (ℕ × ℕ × ℕ)
  | .const _ c => consIf (decide (c.limb 1 = 0)) (k, fLimb1, 0) (consIf (decide (c = word 0 1)) (k, fY, 0) ks)
  | .add d a b => bif Nat.blt d.idx a.idx then ks
      else consIf (hasF ks fLimb1 0 a && hasF ks fLimb1 0 b) (k, fLimb1, 0) ks
  | .mul _ a b => consIf (hasF ks fY 0 a) (k, fMulY, b.idx) ks
  | .assertInK a _ => consIf (hasF ks fWit 0 a) (a.idx, fLimb1, 0) ks
  | .keccak _ _ f => consIf (stateOut f) (k + (Value.Keccak.halfCell (outputIs1 f)).val, fLimb1, 0) ks
  | .hint (.witness _ (.stack cells)) => (k + cells.length - 1, fWit, 0) :: ks
  | .hint (.limbs v cells) =>
      bif topOk ts v && Nat.beq (k + cells.length) (k + 2) then limbFacts k (k + 1) v.idx ks else ks
  | _ => ks

/-- The ranges of values with a zero top limb after a `KECCAK` whose outputs are numbered from `k` up to `k'`: all of a
digest's, and all but words `9` and `10` of a state's. -/
def outTops (f : KeccakFlags) (k k' : ℕ) (ts : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  bif stateOut f then (k, k + 9) :: (k + 11, k') :: ts else (k, k') :: ts

/-- The ranges of values with a zero top limb after an atom: a constant with one, a sum or copy of
such values, a `KECCAK`'s outputs (`outTops`), a witness hint's words, a word's limbs. -/
def leafTopsOf (k : ℕ) (ts : List (ℕ × ℕ)) : Atom → List (ℕ × ℕ)
  | .const _ c => consIf (decide (c.limb 2 = 0)) (k, k + 1) ts
  | .add d a b => bif Nat.blt d.idx a.idx then ts else consIf (topOk ts a && topOk ts b) (k, k + 1) ts
  | .copy _ a => consIf (topOk ts a) (k, k + 1) ts
  | .keccak _ outs f => outTops f k (k + outs.length) ts
  | .hint (.witness _ (.stack cells)) => (k, k + cells.length) :: ts
  | .hint (.limbs _ cells) => (k, k + cells.length) :: ts
  | _ => ts

/-- **A leaf run**: atoms in order from the next free number `k`, then a return. -/
def runOk (spec : List (ℕ × ℕ × ℕ)) (sts : List (ℕ × ℕ)) :
    List Stmt → ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], _, _, _ => false
  | .atom a :: ss, k, ks, ts =>
    atomOk spec sts k ks ts a &&
      runOk spec sts ss (k + (a.defs sts).length) (leafFactsOf k ks ts a)
        (leafTopsOf k ts a)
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

theorem hasF_eq {ks : List (ℕ × ℕ × ℕ)} {c w : ℕ} : ∀ {v : V}, hasF ks c w v = true → ∃ j, v = .n j ∧ (j, c, w) ∈ ks
  | ⟨[], 0, j⟩, h => by
    simp only [hasF, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨i, d, u⟩, hr, ⟨h1, h2⟩, h3⟩ := h
    obtain rfl : i = j := h1
    obtain rfl : d = c := h2
    obtain rfl : u = w := h3
    exact ⟨i, rfl, hr⟩
  | ⟨[], _ + 1, _⟩, h => by simp [hasF] at h
  | ⟨_ :: _, _, _⟩, h => by simp [hasF] at h

theorem highOf_eq {ks : List (ℕ × ℕ × ℕ)} {d : ℕ} : ∀ {b : V}, highOf ks d b = true →
    ∃ j i, b = .n j ∧ (j, fMulY, i) ∈ ks ∧ (i, fHigh, d) ∈ ks
  | ⟨[], 0, j⟩, h => by
    simp only [highOf, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨j', c, i⟩, hr, ⟨h1, h2⟩, ⟨i', c', d'⟩, hq, ⟨h3, h4⟩, h5⟩ := h
    obtain rfl : j' = j := h1
    obtain rfl : c = fMulY := h2
    obtain rfl : i' = i := h3
    obtain rfl : c' = fHigh := h4
    obtain rfl : d' = d := h5
    exact ⟨j', i', rfl, hr, hq⟩
  | ⟨[], _ + 1, _⟩, h => by simp [highOf] at h
  | ⟨_ :: _, _, _⟩, h => by simp [highOf] at h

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

theorem cellFlags_read {f : KeccakFlags} (h : cellFlags f = true) : f.input = Value.Keccak.cellLayout (inputIs1 f) := by
  have key : ∀ r w, cellFlags ⟨r, w⟩ = true → r = Value.Keccak.cellLayout (inputIs1 ⟨r, w⟩) := by decide
  exact key f.input f.output h

theorem cellFlags_write {f : KeccakFlags} (h : cellFlags f = true) :
    f.output = 7 ∧ outputIs1 f = false ∨ f.output = Value.Keccak.cellOutput (outputIs1 f) := by
  have key : ∀ r w, cellFlags ⟨r, w⟩ = true →
      w = 7 ∧ outputIs1 ⟨r, w⟩ = false ∨ w = Value.Keccak.cellOutput (outputIs1 ⟨r, w⟩) := by decide
  exact key f.input f.output h

/-- Output word `c` of a `KECCAK` in layouts of cells (`cellFlags`) whose output is `O`: the state's cell `c` in the
layout it is written in, layout `0` for a digest. -/
def leafOutCell (f : KeccakFlags) (O : KeccakState) (c : ℕ) : E :=
  cellsOfState O (outputIs1 f) (Fin.ofNat 12 c)

/-- **A `KECCAK` in layouts of cells holds** when its output values are the honest output cells
(`leafOutCell`) of the state its read words hold. -/
theorem keccak_holds_cells {rd : Reader} {σ : Val} {ins outs : List V} {f : KeccakFlags}
    (hpl : cellFlags f = true) (hi : ins.length = 12)
    (ht : Value.Keccak.TopsZero (cellsOf (ins.map σ)))
    (hh : (cellsOf (ins.map σ) (Value.Keccak.halfCell (inputIs1 f))).limb 1 = 0)
    (hol : outs.length = keccakOutCount f)
    (hw : ∀ c (hc : c < outs.length), σ outs[c] =
      leafOutCell f (keccakF1600 (stateOfCells (cellsOf (ins.map σ)) (inputIs1 f))) c) :
    (Atom.keccak ins outs f).Holds rd σ := by
  refine ⟨hi, hol, (keccakHolds_cells (cellFlags_read hpl)).mpr ⟨⟨ht, hh⟩, ?_⟩⟩
  rcases cellFlags_write hpl with ⟨h2, ho⟩ | hs
  · rw [keccakOutCount, h2] at hol
    match outs, hol, hw with
    | [a, b], _, hw =>
      exact (keccakWrites_7 h2).mpr
        ⟨(hw 0 (by simp)).trans (by rw [leafOutCell, ho]; rfl), (hw 1 (by simp)).trans (by rw [leafOutCell, ho]; rfl)⟩
  · refine (keccakWrites_cells hs).mpr fun c ↦ ?_
    have hc : c.val < outs.length := by rw [hol, keccakOutCount, hs, Value.Keccak.words_cellOutput]; exact c.isLt
    rw [getD_lt (by rw [List.length_map]; exact hc), List.getElem_map, hw c hc, leafOutCell,
      show Fin.ofNat 12 c.val = c from Fin.ext (Nat.mod_eq_of_lt c.isLt)]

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
      leafOutCell f (keccakF1600 (stateOfCells (cellsOf (ins.map σ)) (inputIs1 f)))
        (v.idx - (outs.headD v).idx)
  | .hint (.limbs w cells), v => limbWord (σ w) (v.idx - (cells.headD v).idx)
  | _, v => h v

/-- An atom run on `σ`: the values it defines set. -/
noncomputable def _root_.LeanVM.Core.Atom.run (sts : List (ℕ × ℕ)) (rd : Reader)
    (h σ : Val) (a : Atom) : Val :=
  fun v ↦ if v ∈ a.defs sts then a.outV rd h σ v else σ v

variable {rd : Reader} {h σ : Val} {spec : List (ℕ × ℕ × ℕ)} {sts : List (ℕ × ℕ)}
  {ks : List (ℕ × ℕ × ℕ)} {ts : List (ℕ × ℕ)} {k : ℕ}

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
    cases hl : Nat.blt d.idx a.idx
    · simp only [atomOk, hl, Bool.cond_false, Bool.and_eq_true] at hok
      simp only [Atom.defs, hl, Bool.cond_false] at hv ⊢
      exact one hok.1.1 hv
    · simp [Atom.defs, hl] at hv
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
    (hst : ∀ s ∈ sts, s.1 < k) (hks : ∀ r ∈ ks, r.1 < k) : NumBelow (k + (a.defs sts).length) a.vals := by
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
    simp only [Atom.vals, List.mem_cons, List.not_mem_nil, or_false] at hv
    cases hl : Nat.blt d.idx a.idx
    · simp only [atomOk, hl, Bool.cond_false, Bool.and_eq_true] at hok
      rcases hv with rfl | rfl | rfl
      · exact df (by simp [Atom.defs, hl])
      · exact lo hok.1.2
      · exact lo hok.2
    · simp only [atomOk, hl, Bool.cond_true, splitOk, Bool.and_eq_true] at hok
      rcases hv with rfl | rfl | rfl
      · exact lo hok.1
      · obtain ⟨j, rfl, hj⟩ := hasF_eq hok.2.1
        exact ⟨j, by have := hks _ hj; omega, rfl⟩
      · obtain ⟨j, i, rfl, hj, -⟩ := highOf_eq hok.2.2
        exact ⟨j, by have := hks _ hj; omega, rfl⟩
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
    · exact lo (hok.1.1.1.1.2 v hv)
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

/-- **What a fact `r` says** of a run on `σ` and the witness words `h`: about the value numbered `r.1`, by its code
`r.2.1` (`fLimb1` to `fMulY`), with its parameter `r.2.2`, a value below `k`. -/
def LeafFact (h σ : Val) (k : ℕ) (r : ℕ × ℕ × ℕ) : Prop :=
  match r.2.1 with
  | fLimb1 => (σ (.n r.1)).limb 1 = 0
  | fWit => σ (.n r.1) = h (.n r.1)
  | fY => σ (.n r.1) = word 0 1
  | fLow => r.2.2 < k ∧ σ (.n r.1) = ofK ((σ (.n r.2.2)).limb 0) ∧ (σ (.n r.2.2)).limb 2 = 0
  | fHigh => r.2.2 < k ∧ σ (.n r.1) = ofK ((σ (.n r.2.2)).limb 1)
  | _ => r.2.2 < k ∧ σ (.n r.1) = word 0 1 * σ (.n r.2.2)

/-- A fact depends on the values below `k` alone. -/
theorem LeafFact.congr {σ' : Val} {k' : ℕ} {r : ℕ × ℕ × ℕ} (hr : r.1 < k) (hk : k ≤ k')
    (he : ∀ j < k, σ' (.n j) = σ (.n j)) (hf : LeafFact h σ k r) : LeafFact h σ' k' r := by
  obtain ⟨j, c, v⟩ := r
  match c with
  | 0 | 1 | 2 => simpa only [LeafFact, he j hr] using hf
  | 3 | 4 | _ + 5 =>
    have hv : v < k := hf.1
    simp only [LeafFact, he j hr, he v hv] at hf ⊢
    exact ⟨by omega, hf.2⟩

/-- **What a run keeps**: the pointers `spec` loads through and `sts` stores through are
parameters, `spec`'s in `K` and readable; the facts of `ks` hold (`LeafFact`);
the values of `ts` have a zero top limb. -/
structure RunInv (rd : Reader) (h : Val) (spec : List (ℕ × ℕ × ℕ)) (sts : List (ℕ × ℕ))
    (ks : List (ℕ × ℕ × ℕ)) (ts : List (ℕ × ℕ)) (k : ℕ) (σ : Val) : Prop where
  lt : ∀ q ∈ spec, q.1 < k
  st : ∀ s ∈ sts, s.1 < k
  ptr : ∀ q ∈ spec, IsInK (σ (.n q.1)) ∧
    ∀ off, q.2.1 ≤ off → off < q.2.2 → (rd ((σ (.n q.1)).limb 0 * addressOfIndex off)).isSome
  fact : ∀ r ∈ ks, r.1 < k ∧ LeafFact h σ k r
  top : ∀ r ∈ ts, r.2 ≤ k ∧ ∀ j, r.1 ≤ j → j < r.2 → (σ (.n j)).limb 2 = 0

theorem mem_consIf {α : Type} {c : Bool} {x r : α} {l : List α} (hr : r ∈ consIf c x l) :
    r ∈ l ∨ (c = true ∧ r = x) := by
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

/-- **Every output of a `KECCAK` that `outTops` names has a zero top limb.** -/
theorem outTops_limb2 {f : KeccakFlags} (hpl : cellFlags f = true) {k' : ℕ} (hk : k' = k + keccakOutCount f)
    (O : KeccakState) {r : ℕ × ℕ} (hr : r ∈ outTops f k k' ts) :
    r ∈ ts ∨ r.2 ≤ k' ∧ ∀ j, r.1 ≤ j → j < r.2 → k ≤ j ∧ (leafOutCell f O (j - k)).limb 2 = 0 := by
  subst hk
  have top : ∀ c < 12, c ≠ 9 → c ≠ 10 → (leafOutCell f O c).limb 2 = 0 := fun c hc h9 h10 ↦
    Value.Keccak.topsZero_cellsOfState O (outputIs1 f) _ (by simpa [Nat.mod_eq_of_lt hc])
      (by simpa [Nat.mod_eq_of_lt hc])
  have hw : ∀ i w, cellFlags ⟨i, w⟩ = true → w.words = bif stateOut ⟨i, w⟩ then 12 else 2 := by decide
  have hn : keccakOutCount f = bif stateOut f then 12 else 2 := hw f.input f.output hpl
  unfold outTops at hr
  rw [hn] at hr ⊢
  cases h : stateOut f <;> simp only [h, Bool.cond_true, Bool.cond_false, List.mem_cons] at hr ⊢
  · rcases hr with rfl | hr
    · exact .inr ⟨le_rfl, fun j h1 h2 ↦ ⟨h1, top _ (by dsimp only at h2; omega) (by dsimp only at h2; omega)
        (by dsimp only at h2; omega)⟩⟩
    · exact .inl hr
  · rcases hr with rfl | rfl | hr
    · exact .inr ⟨by dsimp only; omega, fun j h1 h2 ↦ ⟨h1, top _ (by dsimp only at h2; omega)
        (by dsimp only at h2; omega) (by dsimp only at h2; omega)⟩⟩
    · exact .inr ⟨le_rfl, fun j h1 h2 ↦ by
        dsimp only at h1 h2
        exact ⟨by omega, top _ (by omega) (by omega) (by omega)⟩⟩
    · exact .inl hr

/-- **A value `splitOk` names is the sum of its halves.** -/
theorem split_sum (hI : RunInv rd h spec sts ks ts k σ) {d a b : V} (hd : below k d = true)
    (hs : splitOk ks d.idx a b = true) : σ d = σ a + σ b := by
  obtain ⟨v, -, rfl⟩ := below_eq hd
  rw [splitOk, Bool.and_eq_true] at hs
  obtain ⟨i, rfl, hi⟩ := hasF_eq hs.1
  obtain ⟨j, u, rfl, hj, hu⟩ := highOf_eq hs.2
  have h3 : v < k ∧ σ (.n i) = ofK ((σ (.n v)).limb 0) ∧ (σ (.n v)).limb 2 = 0 := (hI.fact _ hi).2
  have h4 : v < k ∧ σ (.n u) = ofK ((σ (.n v)).limb 1) := (hI.fact _ hu).2
  have h5 : u < k ∧ σ (.n j) = word 0 1 * σ (.n u) := (hI.fact _ hj).2
  rw [h3.2.1, h5.2, h4.2, show word 0 1 = y from rfl, Value.ofK_add_y_mul_ofK]
  exact Value.eq_ofLimbs_of_limb2 h3.2.2

/-- **A run keeps `RunInv`'s facts**: the values below `k` keep theirs, and an atom's new ones hold (`leafFactsOf`), a
witness word checked in `K` having a zero limb `1`. -/
theorem _root_.LeanVM.Core.Atom.run_facts {a : Atom} (hok : atomOk spec sts k ks ts a = true)
    (hL : ∀ x y, a = .assertInK x y → (h x).limb 1 = 0) (hI : RunInv rd h spec sts ks ts k σ) {r : ℕ × ℕ × ℕ}
    (hr : r ∈ leafFactsOf k ks ts a) :
    r.1 < k + (a.defs sts).length ∧ LeafFact h (a.run sts rd h σ) (k + (a.defs sts).length) r := by
  have old : r ∈ ks → r.1 < k + (a.defs sts).length ∧
      LeafFact h (a.run sts rd h σ) (k + (a.defs sts).length) r := fun hr ↦ by
    obtain ⟨h1, h2⟩ := hI.fact r hr
    exact ⟨by omega, h2.congr h1 (by omega) fun j hj ↦ Atom.run_below hok hj⟩
  have limb1 : ∀ {v : V}, hasF ks fLimb1 0 v = true → (σ v).limb 1 = 0 := fun hv ↦ by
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
    cases hl : Nat.blt d.idx a.idx
    · simp only [leafFactsOf, hl, Bool.cond_false] at hr
      simp only [atomOk, hl, Bool.cond_false, Bool.and_eq_true] at hok
      rcases mem_consIf hr with hr | ⟨hc, rfl⟩
      · exact old hr
      · have hv := new d hok.1.1 (by simp [Atom.defs, hl])
        simp only [Bool.and_eq_true] at hc
        refine ⟨by simp [Atom.defs, hl], (congrArg (E.limb · 1) hv).trans ?_⟩
        simp only [Atom.outV]
        rw [limb_add, limb1 hc.1, limb1 hc.2, add_zero]
    · simp only [leafFactsOf, hl, Bool.cond_true] at hr
      exact old hr
  | mul d a b =>
    have hok' := hok
    simp only [atomOk, Bool.and_eq_true] at hok'
    have hv := new d hok'.1.1 (by simp [Atom.defs])
    rcases mem_consIf hr with hr | ⟨hc, rfl⟩
    · exact old hr
    · obtain ⟨i, rfl, hi⟩ := hasF_eq hc
      obtain ⟨j, hj, rfl⟩ := below_eq hok'.2
      have hy : σ (.n i) = word 0 1 := (hI.fact _ hi).2
      refine ⟨by simp [Atom.defs], show j < _ by omega, ?_⟩
      show Atom.run sts rd h σ _ (.n k) = word 0 1 * Atom.run sts rd h σ _ (.n j)
      rw [hv, Atom.run_below hok hj, ← hy]
      rfl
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
    · have hol : outs.length = keccakOutCount f := Nat.eq_of_beq_eq_true hok.1.1.1.1.1.1.2
      have h12 : outs.length = 12 := by
        have key : ∀ w : KeccakOutputLayout, Nat.blt w.val 7 = true → w.words = 12 := by decide
        rw [hol, keccakOutCount]
        exact key _ hc
      have hlt : (Value.Keccak.halfCell (outputIs1 f)).val < outs.length := by
        rw [h12]; exact (Value.Keccak.halfCell (outputIs1 f)).isLt
      refine ⟨by simp only [Atom.defs]; omega, ?_⟩
      have hm := consec_get hok.2 _ hlt
      have e0 : outs.headD (.n (k + (Value.Keccak.halfCell (outputIs1 f)).val)) = .n k := by
        cases outs with
        | nil => simp at hlt
        | cons v vs => exact consec_get hok.2 0 (Nat.succ_pos _)
      show (Atom.run sts rd h σ _ (.n (k + (Value.Keccak.halfCell (outputIs1 f)).val))).limb 1 = 0
      rw [Atom.run_of_mem (show V.n _ ∈ (Atom.keccak ins outs f).defs sts from hm ▸ List.getElem_mem _)]
      simp only [Atom.outV, leafOutCell]
      rw [e0, show (V.n (k + (Value.Keccak.halfCell (outputIs1 f)).val)).idx - (V.n k).idx =
          (Value.Keccak.halfCell (outputIs1 f)).val by show k + _ - k = _; omega,
        show Fin.ofNat 12 (Value.Keccak.halfCell (outputIs1 f)).val = Value.Keccak.halfCell (outputIs1 f) from
          Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))]
      cases outputIs1 f <;> rfl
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
      simp only [leafFactsOf] at hr
      cases hc : topOk ts w && Nat.beq (k + cells.length) (k + 2)
      · rw [hc] at hr
        exact old hr
      rw [hc] at hr
      rw [Bool.and_eq_true] at hc
      have h2 : cells.length = 2 := by have : k + cells.length = k + 2 := Nat.eq_of_beq_eq_true hc.2; omega
      obtain ⟨i, hi, rfl⟩ := below_eq hw
      have htop : (σ (.n i)).limb 2 = 0 := topOk_limb2 hI hc.1
      match cells, h2, hcs with
      | [c0, c1], _, hcs =>
        have e0 : c0 = .n k := consec_get hcs 0 (by simp)
        have e1 : c1 = .n (k + 1) := consec_get hcs 1 (by simp)
        subst e0 e1
        have hv0 : Atom.run sts rd h σ (.hint (.limbs (.n i) [.n k, .n (k + 1)])) (.n k) = ofK ((σ (.n i)).limb 0) := by
          rw [Atom.run_of_mem (by simp [Atom.defs])]
          simp only [Atom.outV, List.headD_cons, Nat.sub_self]
          rfl
        have hv1 : Atom.run sts rd h σ (.hint (.limbs (.n i) [.n k, .n (k + 1)])) (.n (k + 1)) =
            ofK ((σ (.n i)).limb 1) := by
          rw [Atom.run_of_mem (by simp [Atom.defs])]
          simp only [Atom.outV, List.headD_cons]
          rw [show (V.n (k + 1)).idx - (V.n k).idx = 1 by show k + 1 - k = 1; omega]
          rfl
        have hvi := Atom.run_below (rd := rd) (h := h) (σ := σ) hok hi
        have hl : (Atom.defs sts (.hint (.limbs (.n i) [.n k, .n (k + 1)]))).length = 2 := rfl
        rw [hl]
        simp only [Bool.cond_true, limbFacts, List.mem_cons] at hr
        rcases hr with rfl | rfl | rfl | rfl | hr
        · exact ⟨by omega, (congrArg (E.limb · 1) hv0).trans rfl⟩
        · exact ⟨by omega, (congrArg (E.limb · 1) hv1).trans rfl⟩
        · refine ⟨by omega, show i < k + 2 by omega, ?_⟩
          show Atom.run sts rd h σ _ (.n k) = ofK ((Atom.run sts rd h σ _ (.n i)).limb 0) ∧
            (Atom.run sts rd h σ _ (.n i)).limb 2 = 0
          rw [hvi]
          exact ⟨hv0, htop⟩
        · refine ⟨by omega, show i < k + 2 by omega, ?_⟩
          show Atom.run sts rd h σ _ (.n (k + 1)) = ofK ((Atom.run sts rd h σ _ (.n i)).limb 1)
          rw [hvi]
          exact hv1
        · exact old hr
    | _ => exact old hr
  | _ => exact old hr

/-- **A run keeps `RunInv`'s top limbs**: the values below `k` keep theirs, and a new one has a
zero top limb when `leafTopsOf` adds it. -/
theorem _root_.LeanVM.Core.Atom.run_tops {a : Atom} (hok : atomOk spec sts k ks ts a = true)
    (hK : ∀ v, (h v).limb 2 = 0) (hI : RunInv rd h spec sts ks ts k σ) {r : ℕ × ℕ}
    (hr : r ∈ leafTopsOf k ts a) :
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
    cases hl : Nat.blt d.idx a.idx
    · simp only [leafTopsOf, hl, Bool.cond_false] at hr
      simp only [atomOk, hl, Bool.cond_false, Bool.and_eq_true] at hok
      rcases mem_consIf hr with hr | ⟨hc, hr⟩
      · exact old hr
      · simp only [Bool.and_eq_true] at hc
        refine new d hok.1.1 (by simp [Atom.defs, hl]) ?_ hr
        simp only [Atom.outV]
        rw [limb_add, top hok.1.2 hc.1, top hok.2 hc.2, add_zero]
    · simp only [leafTopsOf, hl, Bool.cond_true] at hr
      exact old hr
  | copy d s =>
    simp only [atomOk, Bool.and_eq_true] at hok
    rcases mem_consIf hr with hr | ⟨hc, hr⟩
    · exact old hr
    · exact new d hok.1 (by simp [Atom.defs]) (by simpa [Atom.outV] using top hok.2 hc) hr
  | keccak ins outs f =>
    simp only [atomOk, Bool.and_eq_true] at hok
    have hol : outs.length = keccakOutCount f := Nat.eq_of_beq_eq_true hok.1.1.1.1.1.1.2
    rcases outTops_limb2 hok.1.1.1.1.1.2 (by rw [hol]) (keccakF1600 (stateOfCells (cellsOf (ins.map σ)) (inputIs1 f)))
      hr with hr | ⟨hle, htop⟩
    · exact old hr
    · refine ⟨hle, fun j hj1 hj2 ↦ ?_⟩
      obtain ⟨hkj, hz⟩ := htop j hj1 hj2
      have hlt : j - k < outs.length := by omega
      have hm := consec_get hok.2 (j - k) hlt
      rw [show k + (j - k) = j by omega] at hm
      rw [Atom.run_of_mem (show V.n j ∈ (Atom.keccak ins outs f).defs sts from
        hm ▸ List.getElem_mem _)]
      have e0 : outs.headD (.n j) = .n k := by
        cases outs with
        | nil => simp at hlt
        | cons v vs => exact consec_get hok.2 0 (Nat.succ_pos _)
      simp only [Atom.outV]
      rw [e0]
      exact hz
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
        rfl
      · exact old hr
    | _ => exact old hr
  | _ => exact old hr

/-- **A run keeps `RunInv`**, the witness words' top limbs zero, and the limb `1` of those checked in `K`. -/
theorem _root_.LeanVM.Core.Atom.run_inv {a : Atom} (hok : atomOk spec sts k ks ts a = true)
    (hK : ∀ v, (h v).limb 2 = 0) (hL : ∀ x y, a = .assertInK x y → (h x).limb 1 = 0)
    (hI : RunInv rd h spec sts ks ts k σ) :
    RunInv rd h spec sts (leafFactsOf k ks ts a) (leafTopsOf k ts a) (k + (a.defs sts).length)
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
    show _ = _ + _
    cases hl : Nat.blt d.idx a.idx
    · simp only [atomOk, hl, Bool.cond_false, Bool.and_eq_true] at hok'
      rw [Atom.run_of_mem (by simp [Atom.defs, hl]), Atom.run_of_below hok hok'.1.2,
        Atom.run_of_below hok hok'.2]
      rfl
    · have hrun : ∀ v, Atom.run sts rd h σ (.add d a b) v = σ v := fun v ↦
        ite_eq_right (by simp [Atom.defs, hl])
      simp only [atomOk, hl, Bool.cond_true, Bool.and_eq_true] at hok'
      rw [hrun, hrun, hrun, split_sum hI hok'.1 hok'.2]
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
    obtain ⟨⟨⟨⟨⟨⟨⟨hin, hout⟩, hpl⟩, hins⟩, htop⟩, htop11⟩, hhalf⟩, hc⟩ := hok'
    have hmap : ins.map (Atom.run sts rd h σ (.keccak ins outs f)) = ins.map σ :=
      List.map_congr_left fun v hv ↦ Atom.run_of_below hok (hins v hv)
    have hol : outs.length = keccakOutCount f := Nat.eq_of_beq_eq_true hout
    have hil : ins.length = 12 := Nat.eq_of_beq_eq_true hin
    have hcell : ∀ c : Fin 12, cellsOf (ins.map σ) c = σ (ins[c.val]'(by rw [hil]; exact c.isLt)) := fun c ↦ by
      rw [cellsOf, getD_lt (by rw [List.length_map, hil]; exact c.isLt), List.getElem_map]
    have ht : Value.Keccak.TopsZero
        (cellsOf (ins.map (Atom.run sts rd h σ (.keccak ins outs f)))) := fun c h9 h10 ↦ by
      rw [hmap, hcell]
      refine topOk_limb2 hI ?_
      rcases Nat.lt_or_ge c.val 9 with h | h
      · exact htop _ (List.mem_take_iff_getElem.mpr ⟨c.val, by omega, rfl⟩)
      · rw [List.getD_eq_getElem _ _ (by omega)] at htop11
        simpa only [show c.val = 11 by omega] using htop11
    have hh : (cellsOf (ins.map (Atom.run sts rd h σ (.keccak ins outs f)))
        (Value.Keccak.halfCell (inputIs1 f))).limb 1 = 0 := by
      rw [hmap, hcell]
      rw [List.getD_eq_getElem _ _ (by rw [hil]; exact Fin.isLt _)] at hhalf
      obtain ⟨j, e, hj⟩ := hasF_eq hhalf
      rw [e]
      exact (hI.fact _ hj).2
    refine keccak_holds_cells hpl hil ht hh hol fun c hcl ↦ ?_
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
    (ks : List (ℕ × ℕ × ℕ)) (ts : List (ℕ × ℕ)) (σ : Val), runOk spec sts ss k ks ts = true →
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
      obtain ⟨j, hj, rfl⟩ := atomOk_vals ha hI.lt hI.st (fun r hr ↦ (hI.fact r hr).1) v hv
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
theorem runOk_atoms : ∀ (ss : List Stmt) (k : ℕ) (ks : List (ℕ × ℕ × ℕ)) (ts : List (ℕ × ℕ)),
    runOk spec sts ss k ks ts = true → ∃ (A : List Atom) (vs : List V), ss = A.map Stmt.atom ++ [.ret vs] ∧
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
noncomputable def hasFK (ks : List (ℕ × ℕ × ℕ)) (c w : ℕ) (v : V) : Bool :=
  andK% (Nat.ble 1 (numS v))
    (ListK.anyK ks fun r ↦ Nat.beq (Nat.succ r.1) (numS v) && Nat.beq r.2.1 c && Nat.beq r.2.2 w)

/-- `highOf`. -/
noncomputable def highOfK (ks : List (ℕ × ℕ × ℕ)) (d : ℕ) (v : V) : Bool :=
  andK% (Nat.ble 1 (numS v)) (ListK.anyK ks fun r ↦ Nat.beq (Nat.succ r.1) (numS v) && Nat.beq r.2.1 fMulY &&
    ListK.anyK ks fun q ↦ Nat.beq q.1 r.2.2 && Nat.beq q.2.1 fHigh && Nat.beq q.2.2 d)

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
abbrev LeafSets : Type := List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)

/-- A hint of a leaf run, then `nx` at the next free number and the sets. -/
noncomputable def hintK : Hint → ℕ → LeafSets → (ℕ → LeafSets → Bool) → Bool :=
  Hint.rec (motive := fun _ ↦ ℕ → LeafSets → (ℕ → LeafSets → Bool) → Bool)
    (fun _ d k S nx ↦ Dest.rec (motive := fun _ ↦ Bool)
      (fun cells ↦ consecK cells k fun k' ↦ andK% (Nat.blt k k') (nx k' ((k' - 1, fWit, 0) :: S.1, (k, k') :: S.2)))
      (fun _ _ _ ↦ false) d)
    (fun _ _ _ _ _ _ _ ↦ false) (fun _ _ _ _ _ _ ↦ false) (fun _ _ _ _ _ _ _ _ _ _ ↦ false)
    (fun _ _ _ _ _ _ _ _ ↦ false)
    (fun v cells k S nx ↦ andK% (belowK k v) (consecK cells k fun k' ↦ andK% (Nat.blt k k')
      (nx k' (bif topOkK S.2 v && Nat.beq k' (k + 2) then limbFacts k (k + 1) v.idx S.1 else S.1, (k, k') :: S.2))))
    (fun _ _ _ _ _ _ _ ↦ false) (fun _ _ _ _ _ ↦ false) (fun _ _ _ _ _ ↦ false)
    (fun _ _ _ _ _ ↦ false)

/-- An atom of a leaf run (`atomOk`), then `nx` at the next free number and the sets: one dispatch
on the atom, its cases closed terms. -/
noncomputable def atomK : Atom → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ) → ℕ → LeafSets →
    (ℕ → LeafSets → Bool) → Bool :=
  Atom.rec (motive := fun _ ↦ List (ℕ × ℕ × ℕ) → List (ℕ × ℕ) → ℕ → LeafSets →
      (ℕ → LeafSets → Bool) → Bool)
    (fun d c _ _ k S nx ↦ andK% (isNK k d) (succK k fun k' ↦
      nx k' (consIf (decide (c.limb 1 = 0)) (k, fLimb1, 0) (consIf (decide (c = word 0 1)) (k, fY, 0) S.1),
        consIf (decide (c.limb 2 = 0)) (k, k + 1) S.2)))
    (fun d a b _ _ k S nx ↦ Bool.rec (motive := fun _ ↦ Bool)
      (andK% (isNK k d) (andK% (belowK k a) (andK% (belowK k b)
        (succK k fun k' ↦ nx k' (consIf (hasFK S.1 fLimb1 0 a && hasFK S.1 fLimb1 0 b) (k, fLimb1, 0) S.1,
          consIf (topOkK S.2 a && topOkK S.2 b) (k, k + 1) S.2)))))
      (andK% (belowK k d) (andK% (hasFK S.1 fLow d.idx a) (andK% (highOfK S.1 d.idx b) (nx k S))))
      (Nat.blt d.idx a.idx))
    (fun d a b _ _ k S nx ↦ andK% (isNK k d) (andK% (belowK k a) (andK% (belowK k b)
      (succK k fun k' ↦ nx k' (consIf (hasFK S.1 fY 0 a) (k, fMulY, b.idx) S.1, S.2)))))
    (fun d a _ _ k S nx ↦ andK% (isNK k d) (andK% (belowK k a)
      (succK k fun k' ↦ nx k' (S.1, consIf (topOkK S.2 a) (k, k + 1) S.2))))
    (fun d p off spec sts k S nx ↦ Bool.rec (motive := fun _ ↦ Bool)
      (andK% (isNK k d) (andK% (loadOkK spec p off) (succK k fun k' ↦ nx k' S)))
      (andK% (belowK k d) (nx k S)) (storeAtK sts p off))
    (fun _ _ _ _ _ _ _ ↦ false) (fun _ _ _ _ _ _ _ _ ↦ false)
    (fun _ _ _ _ _ _ _ _ _ _ ↦ false)
    (fun a b _ _ k S nx ↦ andK% (belowK k a) (andK% (belowK k b)
      (nx k (consIf (hasFK S.1 fWit 0 a) (a.idx, fLimb1, 0) S.1, S.2))))
    (fun ins outs f _ _ k S nx ↦ Nat.beq ins.length 12 && Nat.beq outs.length (keccakOutCount f) &&
      cellFlags f && ListK.allK ins (belowK k) && ListK.allK (ins.take 9) (topOkK S.2) &&
      topOkK S.2 (ins.getD 11 (.n 0)) &&
      hasFK S.1 fLimb1 0 (ins.getD (Value.Keccak.halfCell (inputIs1 f)).val (.n 0)) && consecK outs k fun k' ↦
        nx k' (consIf (stateOut f) (k + (Value.Keccak.halfCell (outputIs1 f)).val, fLimb1, 0) S.1, outTops f k k' S.2))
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

theorem hasFK_eq (ks : List (ℕ × ℕ × ℕ)) (c w : ℕ) : hasFK ks c w = hasF ks c w := by
  funext ⟨p, t, j⟩
  cases p with
  | cons => rfl
  | nil =>
    cases t with
    | succ => rfl
    | zero =>
      show andK% (Nat.ble 1 (j + 1))
        (ListK.anyK ks fun r ↦ Nat.beq (Nat.succ r.1) (j + 1) && Nat.beq r.2.1 c && Nat.beq r.2.2 w) = _
      rw [andK_eq, Nat.ble_eq_true_of_le (Nat.succ_le_succ (Nat.zero_le j)), Bool.true_and,
        ListK.anyK_eq]
      rfl

theorem highOfK_eq (ks : List (ℕ × ℕ × ℕ)) (d : ℕ) : highOfK ks d = highOf ks d := by
  funext ⟨p, t, j⟩
  cases p with
  | cons => rfl
  | nil =>
    cases t with
    | succ => rfl
    | zero =>
      show andK% (Nat.ble 1 (j + 1))
        (ListK.anyK ks fun r ↦ Nat.beq (Nat.succ r.1) (j + 1) && Nat.beq r.2.1 fMulY &&
          ListK.anyK ks fun q ↦ Nat.beq q.1 r.2.2 && Nat.beq q.2.1 fHigh && Nat.beq q.2.2 d) = _
      rw [andK_eq, Nat.ble_eq_true_of_le (Nat.succ_le_succ (Nat.zero_le j)), Bool.true_and,
        ListK.anyK_eq]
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
        nx (k + (a.defs sts).length) (leafFactsOf k ks ts a, leafTopsOf k ts a)) := by
  cases a with
  | const d c =>
    show andK% (isNK k d) (succK k fun k' ↦
        nx k' (consIf (decide (c.limb 1 = 0)) (k, fLimb1, 0) (consIf (decide (c = word 0 1)) (k, fY, 0) ks),
          consIf (decide (c.limb 2 = 0)) (k, k + 1) ts)) = _
    rw [andK_eq, isNK_eq, succK_eq]
    rfl
  | add d a b =>
    show Bool.rec (motive := fun _ ↦ Bool)
      (andK% (isNK k d) (andK% (belowK k a) (andK% (belowK k b) (succK k fun k' ↦
        nx k' (consIf (hasFK ks fLimb1 0 a && hasFK ks fLimb1 0 b) (k, fLimb1, 0) ks,
          consIf (topOkK ts a && topOkK ts b) (k, k + 1) ts)))))
      (andK% (belowK k d) (andK% (hasFK ks fLow d.idx a) (andK% (highOfK ks d.idx b) (nx k (ks, ts)))))
      (Nat.blt d.idx a.idx) = _
    simp only [andK_eq, isNK_eq, belowK_eq, hasFK_eq, highOfK_eq, topOkK_eq, succK_eq]
    cases hl : Nat.blt d.idx a.idx <;>
      simp [atomOk, splitOk, Atom.defs, leafFactsOf, leafTopsOf, hl, Bool.and_assoc]
  | mul d a b =>
    show andK% (isNK k d) (andK% (belowK k a) (andK% (belowK k b) (succK k fun k' ↦
      nx k' (consIf (hasFK ks fY 0 a) (k, fMulY, b.idx) ks, ts)))) = _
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
    show andK% (belowK k a) (andK% (belowK k b) (nx k (consIf (hasFK ks fWit 0 a) (a.idx, fLimb1, 0) ks, ts))) = _
    simp [andK_eq, belowK_eq, hasFK_eq, atomOk, Atom.defs, leafFactsOf, leafTopsOf, Bool.and_assoc]
  | keccak ins outs f =>
    show (Nat.beq ins.length 12 && Nat.beq outs.length (keccakOutCount f) && cellFlags f &&
      ListK.allK ins (belowK k) && ListK.allK (ins.take 9) (topOkK ts) && topOkK ts (ins.getD 11 (.n 0)) &&
      hasFK ks fLimb1 0 (ins.getD (Value.Keccak.halfCell (inputIs1 f)).val (.n 0)) &&
      consecK outs k fun k' ↦
        nx k' (consIf (stateOut f) (k + (Value.Keccak.halfCell (outputIs1 f)).val, fLimb1, 0) ks, outTops f k k' ts)) = _
    simp only [consecK_eq, belowK_eq, hasFK_eq, topOkK_eq, ListK.allK_eq, atomOk, Atom.defs,
      leafFactsOf, leafTopsOf, Bool.and_assoc]
  | hint x =>
    cases x with
    | witness s d =>
      cases d with
      | stack cells =>
        show consecK cells k (fun k' ↦ andK% (Nat.blt k k') (nx k' ((k' - 1, fWit, 0) :: ks, (k, k') :: ts))) = _
        rw [consecK_eq, andK_eq, ← Bool.and_assoc]; rfl
      | heap => rfl
    | limbs w cells =>
      show andK% (belowK k w) (consecK cells k fun k' ↦ andK% (Nat.blt k k')
        (nx k' (bif topOkK ts w && Nat.beq k' (k + 2) then limbFacts k (k + 1) w.idx ks else ks, (k, k') :: ts))) = _
      rw [andK_eq, belowK_eq, consecK_eq, andK_eq, topOkK_eq, ← Bool.and_assoc, ← Bool.and_assoc]
      rfl
    | _ => rfl
  | _ => rfl

/-- **The kernel's form is the check.** -/
theorem runOkK_eq : ∀ (ss : List Stmt) (k : ℕ) (ks : List (ℕ × ℕ × ℕ)) (ts : List (ℕ × ℕ)),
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
