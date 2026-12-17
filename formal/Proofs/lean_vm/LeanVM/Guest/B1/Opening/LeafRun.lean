/-
  LeanVM.Guest.B1.Opening.LeafRun

  A straight-line leaf run in order: a valuation satisfying its atoms, the hints' words given.
-/

module

public import LeanVM.Guest.B1.Sig.Frame
public import LeanVM.Guest.Memory.Straight
public import LeanVM.Guest.ListK
public import LeanVM.Guest.Vc
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.Value.Tower
import Mathlib.Data.List.GetD

/-!
# A leaf run in order

`runOk spec sts ss k hs zs ts` checks a block of atoms ending in a return, numbered densely from `k`:
each atom reads values numbered below the next free number and defines the next ones (a constant,
a sum, a product, a copy, a load through a parameter at an offset `spec` lists, a plain `KECCAK`
(`plainB`) whose value slots are zero values (`zs`, the values a zero constant defined) and whose read
cells have a zero top limb (`ts`, the ranges of such values: constants, sums and copies of them,
products by a hinted word, `KECCAK` outputs; and the hinted words), a witness hint into frame cells),
asserts hinted cells in `K` (`hs`, the hinted ranges), or stores a value: a load at a cell `sts`
lists, whose word is a value already defined.

`exists_run`: such a block has a valuation satisfying every atom but its stores, equal to a given
one below `k` and to the hints' words `h` (all in `K`) on the hinted cells, when the memory holds
a word at every load `spec` allows. A store holds there when the memory holds its value's word,
which its caller shows from the atoms before it (`noLoad`, `not_store_of_noLoad`: the atoms of a
block without loads are no stores). `runOk_atoms`, `atomOk_kind`: the block is atoms and a return,
its loads `spec`'s or `sts`', placing nothing.

`runOkK` is the check as the kernel evaluates it, equal to `runOk` (`runOkK_eq`): one dispatch a
statement, by the recursors, the next free number evaluated at each step
(`Guest/KernelLit.lean`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1.Sig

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

/-- `v` is numbered in one of the ranges `hs`. -/
def hinted (hs : List (ℕ × ℕ)) : V → Bool
  | ⟨[], 0, j⟩ => hs.any fun r ↦ Nat.ble r.1 j && Nat.blt j r.2
  | _ => false

/-- `v` has a zero top limb by the ranges `ts`, or is hinted (in `K`). -/
def topOk (hs ts : List (ℕ × ℕ)) (v : V) : Bool := hinted hs v || hinted ts v

/-- `v` is numbered in `zs`. -/
def zeroAt (zs : List ℕ) : V → Bool
  | ⟨[], 0, j⟩ => zs.any fun i ↦ Nat.beq i j
  | _ => false

/-- A load `off` words past `p` is one of `spec`'s: through the parameter `q.1`, at an offset from
`q.2.1` up to `q.2.2`. -/
def loadOk (spec : List (ℕ × ℕ × ℕ)) (p : V) (off : ℕ) : Bool :=
  spec.any fun q ↦ isN q.1 p && Nat.ble q.2.1 off && Nat.blt off q.2.2

/-- The cell `off` words past `p` is one of `sts`': through the parameter `s.1`, at the offset
`s.2`. -/
def storeAt (sts : List (ℕ × ℕ)) (p : V) (off : ℕ) : Bool :=
  sts.any fun s ↦ isN s.1 p && Nat.beq s.2 off

/-- A store of a leaf run: a load at a cell of `sts`. -/
def isStore (sts : List (ℕ × ℕ)) : Atom → Bool
  | .load _ p off => storeAt sts p off
  | _ => false

/-- The values an atom of a leaf run defines, a store none. -/
def _root_.LeanVM.Guest.Core.Atom.defs (sts : List (ℕ × ℕ)) : Atom → List V
  | .const d _ | .add d _ _ | .mul d _ _ | .copy d _ => [d]
  | .load d p off => bif storeAt sts p off then [] else [d]
  | .keccak _ outs _ => outs
  | .hint (.witness _ (.stack cells)) => cells
  | _ => []

/-- A `KECCAK` without value slots or a placed write. -/
def plainB (f : KeccakFlags) : Bool := !f.val && f.place.isNone

/-- An atom of a leaf run, the next free number `k`, the hinted ranges `hs` and the zero values
`zs`. -/
def atomOk (spec : List (ℕ × ℕ × ℕ)) (sts : List (ℕ × ℕ)) (k : ℕ) (hs : List (ℕ × ℕ))
    (zs : List ℕ) (ts : List (ℕ × ℕ)) : Atom → Bool
  | .const d _ => isN k d
  | .add d a b | .mul d a b => isN k d && below k a && below k b
  | .copy d s => isN k d && below k s
  | .load d p off => bif storeAt sts p off then below k d else isN k d && loadOk spec p off
  | .assertInK a b => hinted hs a && hinted hs b && below k a && below k b
  | .keccak ins outs f => Nat.beq ins.length 17 && Nat.beq outs.length (keccakOutCount f) &&
      plainB f && ins.all (below k) && (ins.drop 13).all (zeroAt zs) && ins.all (topOk hs ts) &&
      consec k outs
  | .hint (.witness _ (.stack cells)) => consec k cells
  | _ => false

/-- The hinted ranges after an atom. -/
def hintsOf (k : ℕ) (hs : List (ℕ × ℕ)) : Atom → List (ℕ × ℕ)
  | .hint (.witness _ (.stack cells)) => (k, k + cells.length) :: hs
  | _ => hs

/-- The zero values after an atom: a zero constant adds its value. -/
def zerosOf (k : ℕ) (zs : List ℕ) : Atom → List ℕ
  | .const _ c => if c = 0 then k :: zs else zs
  | _ => zs

/-- The value `k` added to `ts` when `c` holds. -/
def topsIf (k : ℕ) (ts : List (ℕ × ℕ)) (c : Bool) : List (ℕ × ℕ) := bif c then (k, k + 1) :: ts else ts

/-- The ranges of values with a zero top limb after an atom: a constant with one, a sum or copy of
such values, a product of one by a hinted word, a `KECCAK`'s outputs. -/
def leafTopsOf (k : ℕ) (hs ts : List (ℕ × ℕ)) : Atom → List (ℕ × ℕ)
  | .const _ c => topsIf k ts (decide (c.limb 2 = 0))
  | .add _ a b => topsIf k ts (topOk hs ts a && topOk hs ts b)
  | .mul _ a b => topsIf k ts (hinted hs a && topOk hs ts b || topOk hs ts a && hinted hs b)
  | .copy _ a => topsIf k ts (topOk hs ts a)
  | .keccak _ outs _ => (k, k + outs.length) :: ts
  | _ => ts

/-- **A leaf run**: atoms in order from the next free number `k`, then a return. -/
def runOk (spec : List (ℕ × ℕ × ℕ)) (sts : List (ℕ × ℕ)) :
    List Stmt → ℕ → List (ℕ × ℕ) → List ℕ → List (ℕ × ℕ) → Bool
  | [], _, _, _, _ => false
  | .atom a :: ss, k, hs, zs, ts =>
    atomOk spec sts k hs zs ts a &&
      runOk spec sts ss (k + (a.defs sts).length) (hintsOf k hs a) (zerosOf k zs a)
        (leafTopsOf k hs ts a)
  | .ret vs :: ss, k, _, _, _ => ss.isEmpty && vs.all (below k)
  | _ :: _, _, _, _, _ => false

/-! ## Numbers -/

theorem isN_eq {i : ℕ} : ∀ {v : V}, isN i v = true → v = .n i
  | ⟨[], 0, j⟩, h => by rw [Nat.eq_of_beq_eq_true h]
  | ⟨[], _ + 1, _⟩, h => by simp [isN] at h
  | ⟨_ :: _, _, _⟩, h => by simp [isN] at h

theorem below_eq {k : ℕ} : ∀ {v : V}, below k v = true → ∃ j < k, v = .n j
  | ⟨[], 0, j⟩, h => ⟨j, by simpa [below] using h, rfl⟩
  | ⟨[], _ + 1, _⟩, h => by simp [below] at h
  | ⟨_ :: _, _, _⟩, h => by simp [below] at h

theorem hinted_eq {hs : List (ℕ × ℕ)} : ∀ {v : V}, hinted hs v = true →
    ∃ j, v = .n j ∧ ∃ r ∈ hs, r.1 ≤ j ∧ j < r.2
  | ⟨[], 0, j⟩, h => by
    simp only [hinted, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    exact ⟨j, rfl, h⟩
  | ⟨[], _ + 1, _⟩, h => by simp [hinted] at h
  | ⟨_ :: _, _, _⟩, h => by simp [hinted] at h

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

theorem zeroAt_eq {zs : List ℕ} : ∀ {v : V}, zeroAt zs v = true → ∃ j, v = .n j ∧ j ∈ zs
  | ⟨[], 0, j⟩, h => by
    simp only [zeroAt, List.any_eq_true, Nat.beq_eq] at h
    obtain ⟨i, hi, rfl⟩ := h
    exact ⟨i, rfl, hi⟩
  | ⟨[], _ + 1, _⟩, h => by simp [zeroAt] at h
  | ⟨_ :: _, _, _⟩, h => by simp [zeroAt] at h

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

/-- Output cell `c` of a plain `KECCAK` with the flags `f` whose output is `O`: the state's cell
`c` in the layout `outOdd`. -/
def leafOutCell (f : KeccakFlags) (O : KeccakState) (c : ℕ) : E :=
  cellsOfState O f.outOdd (Fin.ofNat 13 c)

/-- **A plain `KECCAK` holds** when its output values are the honest output cells
(`leafOutCell`) of the state its read cells hold. -/
theorem keccak_holds_plain {rd : Reader} {σ : Val} {ins outs : List V} {f : KeccakFlags}
    (hpl : plainB f = true) (hi : ins.length = 17)
    (ht : Value.Keccak.TopsZero (cellsOf (ins.map σ)))
    (hz : ∀ k : Fin 4, (ins.map σ).getD (13 + k) 0 = 0)
    (hol : outs.length = keccakOutCount f)
    (hw : ∀ c (hc : c < outs.length), σ outs[c] =
      leafOutCell f (keccakF1600 (stateOfCells (cells13 (ins.map σ)) f.odd)) c) :
    (Atom.keccak ins outs f).Holds rd σ := by
  obtain ⟨hv, hp⟩ : f.val = false ∧ f.place = none := by simpa [plainB] using hpl
  refine ⟨hi, hol, (keccakHolds_noVal hv).mpr ⟨ht, hz, ?_⟩⟩
  simp only [KeccakWrites, hp]
  intro c hc
  rw [getD_lt (by rw [List.length_map, hol]; exact hc), List.getElem_map,
    hw c (by rw [hol]; exact hc), leafOutCell,
    show Fin.ofNat 13 c.val = c from Fin.ext (Nat.mod_eq_of_lt c.isLt)]

/-- The word an atom's run gives a value it defines, a hinted one `h`'s. -/
noncomputable def _root_.LeanVM.Guest.Core.Atom.outV (rd : Reader) (h σ : Val) : Atom → V → E
  | .const _ c, _ => c
  | .add _ a b, _ => σ a + σ b
  | .mul _ a b, _ => σ a * σ b
  | .copy _ s, _ => σ s
  | .load _ p off, _ => (rd ((σ p).limb 0 * addressOfIndex off)).getD 0
  | .keccak ins outs f, v =>
      leafOutCell f (keccakF1600 (stateOfCells (cells13 (ins.map σ)) f.odd))
        (v.idx - (outs.headD v).idx)
  | _, v => h v

/-- An atom run on `σ`: the values it defines set. -/
noncomputable def _root_.LeanVM.Guest.Core.Atom.run (sts : List (ℕ × ℕ)) (rd : Reader)
    (h σ : Val) (a : Atom) : Val :=
  fun v ↦ if v ∈ a.defs sts then a.outV rd h σ v else σ v

variable {rd : Reader} {h σ : Val} {spec : List (ℕ × ℕ × ℕ)} {sts hs : List (ℕ × ℕ)}
  {zs : List ℕ} {ts : List (ℕ × ℕ)} {k : ℕ}

theorem _root_.LeanVM.Guest.Core.Atom.run_of_mem {a : Atom} {v : V} (hv : v ∈ a.defs sts) :
    a.run sts rd h σ v = a.outV rd h σ v :=
  ite_eq_left hv

/-- The values an atom defines are numbered from `k`. -/
theorem atomOk_defs {a : Atom} (hok : atomOk spec sts k hs zs ts a = true) {v : V}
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
      | stack cells => exact consec_mem hok hv
      | heap => simp [atomOk] at hok
    | _ => simp [atomOk] at hok
  | assertInK a b => simp [Atom.defs] at hv
  | _ => simp [atomOk] at hok

/-- **A run keeps the values below `k`.** -/
theorem _root_.LeanVM.Guest.Core.Atom.run_below {a : Atom} (hok : atomOk spec sts k hs zs ts a = true)
    {j : ℕ} (hj : j < k) : a.run sts rd h σ (.n j) = σ (.n j) := by
  refine ite_eq_right fun hm ↦ ?_
  obtain ⟨i, hi, -, e⟩ := atomOk_defs hok hm
  have := n_inj e
  omega

/-- A run keeps a value numbered below `k`. -/
theorem _root_.LeanVM.Guest.Core.Atom.run_of_below {a : Atom}
    (hok : atomOk spec sts k hs zs ts a = true) {v : V} (hv : below k v = true) :
    a.run sts rd h σ v = σ v := by
  obtain ⟨j, hj, rfl⟩ := below_eq hv
  exact Atom.run_below hok hj

/-- **An atom's values are numbered below the next free number.** -/
theorem atomOk_vals {a : Atom} (hok : atomOk spec sts k hs zs ts a = true) (hsp : ∀ q ∈ spec, q.1 < k)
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
    · exact lo hok.1.2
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
    | _ => simp [atomOk] at hok
  | _ => simp [atomOk] at hok

/-- **What a run keeps**: the pointers `spec` loads through and `sts` stores through are
parameters, `spec`'s in `K` and readable; the hinted cells are in `K`; the zero values are zero;
the values of `ts` have a zero top limb. -/
structure RunInv (rd : Reader) (spec : List (ℕ × ℕ × ℕ)) (sts hs : List (ℕ × ℕ)) (zs : List ℕ)
    (ts : List (ℕ × ℕ)) (k : ℕ) (σ : Val) : Prop where
  lt : ∀ q ∈ spec, q.1 < k
  st : ∀ s ∈ sts, s.1 < k
  ptr : ∀ q ∈ spec, IsInK (σ (.n q.1)) ∧
    ∀ off, q.2.1 ≤ off → off < q.2.2 → (rd ((σ (.n q.1)).limb 0 * addressOfIndex off)).isSome
  hint : ∀ r ∈ hs, r.2 ≤ k ∧ ∀ j, r.1 ≤ j → j < r.2 → IsInK (σ (.n j))
  zero : ∀ j ∈ zs, j < k ∧ σ (.n j) = 0
  top : ∀ r ∈ ts, r.2 ≤ k ∧ ∀ j, r.1 ≤ j → j < r.2 → (σ (.n j)).limb 2 = 0

theorem hintsOf_mem {a : Atom} {r : ℕ × ℕ} (hr : r ∈ hintsOf k hs a) :
    r ∈ hs ∨ ∃ s cells, a = .hint (.witness s (.stack cells)) ∧ r = (k, k + cells.length) := by
  unfold hintsOf at hr
  split at hr
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact Or.inr ⟨_, _, rfl, rfl⟩
    · exact Or.inl hr
  · exact Or.inl hr

theorem mem_topsIf {k : ℕ} {ts : List (ℕ × ℕ)} {c : Bool} {r : ℕ × ℕ} (hr : r ∈ topsIf k ts c) :
    r ∈ ts ∨ (c = true ∧ r = (k, k + 1)) := by
  cases c
  · exact Or.inl hr
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl hr

theorem limb2_of_isInK {x : E} (hx : IsInK x) : x.limb 2 = 0 := by
  obtain ⟨a, rfl⟩ := (isInK_iff x).mp hx
  simp

theorem limb2_mul_of_isInK {x z : E} (hx : IsInK x) (hz : z.limb 2 = 0) : (x * z).limb 2 = 0 := by
  obtain ⟨a, rfl⟩ := (isInK_iff x).mp hx
  rw [Value.eq_ofLimbs z, mul_comm, Value.ofLimbs_mul_ofK, hz]
  simp

/-- A hinted value is in `K`. -/
theorem hinted_isInK (hI : RunInv rd spec sts hs zs ts k σ) {v : V} (hv : hinted hs v = true) :
    IsInK (σ v) := by
  obtain ⟨j, rfl, r, hr, h1, h2⟩ := hinted_eq hv
  exact (hI.hint r hr).2 j h1 h2

/-- **A value `topOk` names has a zero top limb.** -/
theorem topOk_limb2 (hI : RunInv rd spec sts hs zs ts k σ) {v : V} (hv : topOk hs ts v = true) :
    (σ v).limb 2 = 0 := by
  rcases Bool.or_eq_true_iff.mp hv with hv | hv
  · exact limb2_of_isInK (hinted_isInK hI hv)
  · obtain ⟨j, rfl, r, hr, h1, h2⟩ := hinted_eq hv
    exact (hI.top r hr).2 j h1 h2

/-- **A run keeps `RunInv`'s top limbs**: the values below `k` keep theirs, and a new one has a
zero top limb when `leafTopsOf` adds it. -/
theorem _root_.LeanVM.Guest.Core.Atom.run_tops {a : Atom} (hok : atomOk spec sts k hs zs ts a = true)
    (hI : RunInv rd spec sts hs zs ts k σ) {r : ℕ × ℕ}
    (hr : r ∈ leafTopsOf k hs ts a) :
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
  have top : ∀ {v : V}, below k v = true → topOk hs ts v = true → (σ v).limb 2 = 0 :=
    fun _ hv ↦ topOk_limb2 hI hv
  cases a with
  | const d c =>
    rcases mem_topsIf hr with hr | ⟨hc, hr⟩
    · exact old hr
    · exact new d hok (by simp [Atom.defs]) (by simpa [Atom.outV] using hc) hr
  | add d a b =>
    simp only [atomOk, Bool.and_eq_true] at hok
    rcases mem_topsIf hr with hr | ⟨hc, hr⟩
    · exact old hr
    · simp only [Bool.and_eq_true] at hc
      refine new d hok.1.1 (by simp [Atom.defs]) ?_ hr
      simp only [Atom.outV]
      rw [limb_add, top hok.1.2 hc.1, top hok.2 hc.2, add_zero]
  | mul d a b =>
    simp only [atomOk, Bool.and_eq_true] at hok
    rcases mem_topsIf hr with hr | ⟨hc, hr⟩
    · exact old hr
    · refine new d hok.1.1 (by simp [Atom.defs]) ?_ hr
      simp only [Atom.outV]
      rcases Bool.or_eq_true_iff.mp hc with hc | hc <;> simp only [Bool.and_eq_true] at hc
      · exact limb2_mul_of_isInK (hinted_isInK hI hc.1) (top hok.2 hc.2)
      · rw [mul_comm]
        exact limb2_mul_of_isInK (hinted_isInK hI hc.2) (top hok.1.2 hc.1)
  | copy d s =>
    simp only [atomOk, Bool.and_eq_true] at hok
    rcases mem_topsIf hr with hr | ⟨hc, hr⟩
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
  | _ => exact old hr

/-- **A run keeps `RunInv`**, the hinted words in `K`. -/
theorem _root_.LeanVM.Guest.Core.Atom.run_inv {a : Atom} (hok : atomOk spec sts k hs zs ts a = true)
    (hK : ∀ v, IsInK (h v)) (hI : RunInv rd spec sts hs zs ts k σ) :
    RunInv rd spec sts (hintsOf k hs a) (zerosOf k zs a) (leafTopsOf k hs ts a) (k + (a.defs sts).length)
      (a.run sts rd h σ) := by
  refine ⟨fun q hq ↦ by have := hI.lt q hq; omega, fun s hs ↦ by have := hI.st s hs; omega,
    fun q hq ↦ ?_, fun r hr ↦ ?_, fun j hj ↦ ?_, fun r hr ↦ Atom.run_tops hok hI hr⟩
  · rw [Atom.run_below hok (hI.lt q hq)]
    exact hI.ptr q hq
  · rcases hintsOf_mem hr with hr | ⟨s, cells, rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := hI.hint r hr
      exact ⟨by omega, fun j hj1 hj2 ↦ by rw [Atom.run_below hok (by omega)]; exact h2 j hj1 hj2⟩
    · refine ⟨le_rfl, fun j hj1 hj2 ↦ ?_⟩
      have hc : consec k cells = true := hok
      have hm : V.n j ∈ cells := by
        have := consec_get hc (j - k) (by simp only at hj1 hj2; omega)
        rw [show k + (j - k) = j by simp only at hj1; omega] at this
        exact this ▸ List.getElem_mem _
      rw [Atom.run_of_mem (by exact hm)]
      exact hK _
  · have old : j ∈ zs → j < k + (a.defs sts).length ∧ a.run sts rd h σ (.n j) = 0 := fun hj ↦ by
      obtain ⟨h1, h2⟩ := hI.zero j hj
      exact ⟨by omega, by rw [Atom.run_below hok h1]; exact h2⟩
    cases a with
    | const d c =>
      by_cases hc : c = 0
      · simp only [zerosOf, hc, ↓reduceIte] at hj
        rcases List.mem_cons.mp hj with rfl | hj
        · have hd : d = .n j := isN_eq hok
          subst hd
          exact ⟨by simp [Atom.defs], by rw [Atom.run_of_mem (by simp [Atom.defs])]; exact hc⟩
        · exact old hj
      · simp only [zerosOf, hc, ↓reduceIte] at hj
        exact old hj
    | _ => exact old hj

/-- **An atom that is no store holds after its run.** -/
theorem _root_.LeanVM.Guest.Core.Atom.run_holds {a : Atom} (hok : atomOk spec sts k hs zs ts a = true)
    (hI : RunInv rd spec sts hs zs ts k σ) (hns : isStore sts a = false) :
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
  | assertInK a b =>
    simp only [atomOk, Bool.and_eq_true] at hok'
    have one : ∀ {v : V}, hinted hs v = true →
        IsInK (Atom.run sts rd h σ (.assertInK a b) v) := fun hv ↦ by
      obtain ⟨j, rfl, r, hr, h1, h2⟩ := hinted_eq hv
      obtain ⟨h3, h4⟩ := hI.hint r hr
      rw [Atom.run_below hok (by omega)]
      exact h4 j h1 h2
    exact ⟨one hok'.1.1.1, one hok'.1.1.2⟩
  | keccak ins outs f =>
    simp only [atomOk, Bool.and_eq_true, List.all_eq_true] at hok'
    obtain ⟨⟨⟨⟨⟨⟨hin, hout⟩, hpl⟩, hins⟩, hzs⟩, htop⟩, hc⟩ := hok'
    have hmap : ins.map (Atom.run sts rd h σ (.keccak ins outs f)) = ins.map σ :=
      List.map_congr_left fun v hv ↦ Atom.run_of_below hok (hins v hv)
    have hol : outs.length = keccakOutCount f := Nat.eq_of_beq_eq_true hout
    have hil : ins.length = 17 := Nat.eq_of_beq_eq_true hin
    have hz : ∀ k : Fin 4,
        (ins.map (Atom.run sts rd h σ (.keccak ins outs f))).getD (13 + k) 0 = 0 := fun k ↦ by
      rw [hmap, getD_lt (by rw [List.length_map, hil]; omega), List.getElem_map]
      have hm : ins[13 + k.val]'(by omega) ∈ ins.drop 13 := by
        rw [show ins[13 + k.val]'(by omega) = (ins.drop 13)[k.val]'(by rw [List.length_drop]; omega) by
          rw [List.getElem_drop]]
        exact List.getElem_mem _
      obtain ⟨j, e, hj⟩ := zeroAt_eq (hzs _ hm)
      rw [e]
      exact (hI.zero j hj).2
    have ht : Value.Keccak.TopsZero
        (cellsOf (ins.map (Atom.run sts rd h σ (.keccak ins outs f)))) := fun c ↦ by
      rw [hmap]
      show ((ins.map σ).getD c.val 0).limb 2 = 0
      rw [getD_lt (by rw [List.length_map, hil]; exact c.isLt), List.getElem_map]
      exact topOk_limb2 hI (htop _ (List.getElem_mem _))
    refine keccak_holds_plain hpl hil ht hz hol fun c hcl ↦ ?_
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

/-- **A leaf run has a valuation**: equal to `σ` below `k`, satisfying every atom that is no
store, the hinted cells holding `h`'s words. -/
theorem exists_run (hK : ∀ v, IsInK (h v)) : ∀ (ss : List Stmt) (k : ℕ) (hs : List (ℕ × ℕ))
    (zs : List ℕ) (ts : List (ℕ × ℕ)) (σ : Val), runOk spec sts ss k hs zs ts = true →
    RunInv rd spec sts hs zs ts k σ →
    ∃ σ' : Val, (∀ j < k, σ' (.n j) = σ (.n j)) ∧
      (∀ a, Stmt.atom a ∈ ss → isStore sts a = false → a.Holds rd σ') ∧
      ∀ s cells, Stmt.atom (.hint (.witness s (.stack cells))) ∈ ss → ∀ v ∈ cells, σ' v = h v
  | [], _, _, _, _, _, hok, _ => by simp [runOk] at hok
  | .atom a :: ss, k, hs, zs, ts, σ, hok, hI => by
    simp only [runOk, Bool.and_eq_true] at hok
    obtain ⟨ha, hss⟩ := hok
    obtain ⟨σ', h1, h2, h3⟩ :=
      exists_run hK ss _ _ _ _ (a.run sts rd h σ) hss (Atom.run_inv ha hK hI)
    have hag : ∀ v ∈ a.vals, σ' v = a.run sts rd h σ v := fun v hv ↦ by
      obtain ⟨j, hj, rfl⟩ := atomOk_vals ha hI.lt hI.st v hv
      exact h1 j hj
    refine ⟨σ', fun j hj ↦ (h1 j (by omega)).trans (Atom.run_below ha hj), fun b hb hns ↦ ?_,
      fun s cells hb v hv ↦ ?_⟩
    · rcases List.mem_cons.mp hb with e | hb
      · obtain rfl : b = a := by simpa using e
        exact (atom_congr b hag).mpr (Atom.run_holds ha hI hns)
      · exact h2 b hb hns
    · rcases List.mem_cons.mp hb with e | hb
      · obtain rfl : Atom.hint (.witness s (.stack cells)) = a := by simpa using e
        rw [hag v (by simpa [Atom.vals, Hint.vals, Dest.vals] using hv)]
        exact Atom.run_of_mem (by simpa [Atom.defs] using hv)
      · exact h3 s cells hb v hv
  | .ret vs :: ss, k, _, _, _, σ, hok, _ => by
    simp only [runOk, Bool.and_eq_true, List.isEmpty_iff] at hok
    obtain rfl := hok.1
    exact ⟨σ, fun _ _ ↦ rfl, fun a ha ↦ by simp at ha, fun s cells ha ↦ by simp at ha⟩
  | .ite .. :: _, _, _, _, _, _, hok, _ => by simp [runOk] at hok
  | .match_ .. :: _, _, _, _, _, _, hok, _ => by simp [runOk] at hok
  | .call .. :: _, _, _, _, _, _, hok, _ => by simp [runOk] at hok
  | .callIf .. :: _, _, _, _, _, _, hok, _ => by simp [runOk] at hok
  | .dispatch .. :: _, _, _, _, _, _, hok, _ => by simp [runOk] at hok

/-! ## The block's shape -/

/-- **A leaf run is atoms, each passing `atomOk` somewhere, then a return.** -/
theorem runOk_atoms : ∀ (ss : List Stmt) (k : ℕ) (hs : List (ℕ × ℕ)) (zs : List ℕ)
    (ts : List (ℕ × ℕ)), runOk spec sts ss k hs zs ts = true →
    ∃ (A : List Atom) (vs : List V), ss = A.map Stmt.atom ++ [.ret vs] ∧
      ∀ a ∈ A, ∃ k' hs' zs' ts', atomOk spec sts k' hs' zs' ts' a = true
  | [], _, _, _, _, hok => by simp [runOk] at hok
  | .atom a :: ss, k, hs, zs, ts, hok => by
    simp only [runOk, Bool.and_eq_true] at hok
    obtain ⟨A, vs, rfl, hA⟩ := runOk_atoms ss _ _ _ _ hok.2
    refine ⟨a :: A, vs, rfl, fun b hb ↦ ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, _, _, _, hok.1⟩
    · exact hA b hb
  | .ret vs :: ss, _, _, _, _, hok => by
    simp only [runOk, Bool.and_eq_true, List.isEmpty_iff] at hok
    obtain rfl := hok.1
    exact ⟨[], vs, rfl, fun _ h ↦ absurd h (by simp)⟩
  | .ite .. :: _, _, _, _, _, hok => by simp [runOk] at hok
  | .match_ .. :: _, _, _, _, _, hok => by simp [runOk] at hok
  | .call .. :: _, _, _, _, _, hok => by simp [runOk] at hok
  | .callIf .. :: _, _, _, _, _, hok => by simp [runOk] at hok
  | .dispatch .. :: _, _, _, _, _, hok => by simp [runOk] at hok

/-- **An atom of a leaf run places nothing and loads as `spec` says or stores as `sts` says.** -/
theorem atomOk_kind {a : Atom} (hok : atomOk spec sts k hs zs ts a = true) :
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
    | _ => simp [atomOk] at hok
  | frameAddr p run => simp [atomOk] at hok
  | _ => exact ⟨rfl, rfl, fun q hq ↦ by simp [atomLoad?] at hq⟩

/-! ## Blocks without loads -/

/-- No statement of `ss` is a load. -/
def noLoad (ss : List Stmt) : Bool := ss.all fun s ↦ match s with
  | .atom (.load ..) => false
  | _ => true

theorem noLoad_append (xs ys : List Stmt) : noLoad (xs ++ ys) = (noLoad xs && noLoad ys) :=
  List.all_append

theorem noLoad_flatten_map {α : Type} {f : α → List Stmt} : ∀ {l : List α},
    (∀ a ∈ l, noLoad (f a) = true) → noLoad (l.map f).flatten = true
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, List.flatten_cons, noLoad_append, h a (by simp),
      noLoad_flatten_map fun b hb ↦ h b (by simp [hb])]
    rfl

/-- **An atom of a block without loads is no store.** -/
theorem not_store_of_noLoad {ss : List Stmt} (h : noLoad ss = true) (sts : List (ℕ × ℕ))
    {a : Atom} (ha : Stmt.atom a ∈ ss) : isStore sts a = false := by
  have := List.all_eq_true.mp h _ ha
  cases a with
  | load d p off => exact absurd this (by simp)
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

/-- `hinted`. -/
noncomputable def hintedK (hs : List (ℕ × ℕ)) (v : V) : Bool :=
  andK% (Nat.ble 1 (numS v))
    (ListK.anyK hs fun r ↦ Nat.ble (Nat.succ r.1) (numS v) && Nat.ble (numS v) r.2)

/-- `zeroAt`. -/
noncomputable def zeroAtK (zs : List ℕ) (v : V) : Bool :=
  andK% (Nat.ble 1 (numS v)) (ListK.anyK zs fun i ↦ Nat.beq (Nat.succ i) (numS v))

/-- `zerosOf` of a constant `c` at `k`. -/
def zerosC (k : ℕ) (zs : List ℕ) (c : E) : List ℕ := if c = 0 then k :: zs else zs

/-- `topOk`. -/
noncomputable def topOkK (hs ts : List (ℕ × ℕ)) (v : V) : Bool := hintedK hs v || hintedK ts v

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

/-- The checker's sets: the hinted ranges, the zero values, the ranges with a zero top limb. -/
abbrev LeafSets : Type := List (ℕ × ℕ) × List ℕ × List (ℕ × ℕ)

/-- A hint of a leaf run, then `nx` at the next free number and the sets. -/
noncomputable def hintK : Hint → ℕ → LeafSets → (ℕ → LeafSets → Bool) → Bool :=
  Hint.rec (motive := fun _ ↦ ℕ → LeafSets → (ℕ → LeafSets → Bool) → Bool)
    (fun _ d k S nx ↦ Dest.rec (motive := fun _ ↦ Bool)
      (fun cells ↦ consecK cells k fun k' ↦ nx k' ((k, k') :: S.1, S.2)) (fun _ _ _ ↦ false) d)
    (fun _ _ _ _ _ _ _ ↦ false) (fun _ _ _ _ _ _ ↦ false) (fun _ _ _ _ _ _ _ _ _ _ ↦ false)
    (fun _ _ _ _ _ _ _ _ ↦ false) (fun _ _ _ _ _ ↦ false) (fun _ _ _ _ _ _ _ ↦ false)
    (fun _ _ _ _ _ ↦ false) (fun _ _ _ _ _ ↦ false) (fun _ _ _ _ _ ↦ false)

/-- An atom of a leaf run (`atomOk`), then `nx` at the next free number and the sets: one dispatch
on the atom, its cases closed terms. -/
noncomputable def atomK : Atom → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ) → ℕ → LeafSets →
    (ℕ → LeafSets → Bool) → Bool :=
  Atom.rec (motive := fun _ ↦ List (ℕ × ℕ × ℕ) → List (ℕ × ℕ) → ℕ → LeafSets →
      (ℕ → LeafSets → Bool) → Bool)
    (fun d c _ _ k S nx ↦ andK% (isNK k d) (succK k fun k' ↦
      nx k' (S.1, zerosC k S.2.1 c, topsIf k S.2.2 (decide (c.limb 2 = 0)))))
    (fun d a b _ _ k S nx ↦ andK% (isNK k d) (andK% (belowK k a) (andK% (belowK k b)
      (succK k fun k' ↦ nx k' (S.1, S.2.1,
        topsIf k S.2.2 (topOkK S.1 S.2.2 a && topOkK S.1 S.2.2 b))))))
    (fun d a b _ _ k S nx ↦ andK% (isNK k d) (andK% (belowK k a) (andK% (belowK k b)
      (succK k fun k' ↦ nx k' (S.1, S.2.1, topsIf k S.2.2
        (hintedK S.1 a && topOkK S.1 S.2.2 b || topOkK S.1 S.2.2 a && hintedK S.1 b))))))
    (fun d a _ _ k S nx ↦ andK% (isNK k d) (andK% (belowK k a)
      (succK k fun k' ↦ nx k' (S.1, S.2.1, topsIf k S.2.2 (topOkK S.1 S.2.2 a)))))
    (fun d p off spec sts k S nx ↦ Bool.rec (motive := fun _ ↦ Bool)
      (andK% (isNK k d) (andK% (loadOkK spec p off) (succK k fun k' ↦ nx k' S)))
      (andK% (belowK k d) (nx k S)) (storeAtK sts p off))
    (fun _ _ _ _ _ _ _ ↦ false) (fun _ _ _ _ _ _ _ _ ↦ false)
    (fun _ _ _ _ _ _ _ _ _ _ ↦ false)
    (fun a b _ _ k S nx ↦ andK% (hintedK S.1 a) (andK% (hintedK S.1 b) (andK% (belowK k a)
      (andK% (belowK k b) (nx k S)))))
    (fun ins outs f _ _ k S nx ↦ Nat.beq ins.length 17 && Nat.beq outs.length (keccakOutCount f) &&
      plainB f && ListK.allK ins (belowK k) && ListK.allK (ins.drop 13) (zeroAtK S.2.1) &&
      ListK.allK ins (topOkK S.1 S.2.2) &&
      consecK outs k fun k' ↦ nx k' (S.1, S.2.1, (k, k') :: S.2.2))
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

theorem hintedK_eq (hs : List (ℕ × ℕ)) (v : V) : hintedK hs v = hinted hs v := by
  obtain ⟨p, t, j⟩ := v
  cases p with
  | cons => rfl
  | nil =>
    cases t with
    | succ => rfl
    | zero =>
      show andK% (Nat.ble 1 (j + 1))
        (ListK.anyK hs fun r ↦ Nat.ble (Nat.succ r.1) (j + 1) && Nat.ble (j + 1) r.2) = _
      rw [andK_eq, Nat.ble_eq_true_of_le (Nat.succ_le_succ (Nat.zero_le j)), Bool.true_and,
        ListK.anyK_eq]
      rfl

theorem loadOkK_eq (spec : List (ℕ × ℕ × ℕ)) (p : V) (off : ℕ) :
    loadOkK spec p off = loadOk spec p off := by
  unfold loadOkK loadOk
  rw [ListK.anyK_eq]
  exact congrArg _ (funext fun q ↦ by rw [isNK_eq])

theorem zeroAtK_eq (zs : List ℕ) : zeroAtK zs = zeroAt zs := by
  funext ⟨p, t, j⟩
  cases p with
  | cons => rfl
  | nil =>
    cases t with
    | succ => rfl
    | zero =>
      show andK% (Nat.ble 1 (j + 1)) (ListK.anyK zs fun i ↦ Nat.beq (Nat.succ i) (j + 1)) = _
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

theorem topOkK_eq (hs ts : List (ℕ × ℕ)) : topOkK hs ts = topOk hs ts := by
  funext v
  unfold topOkK topOk
  rw [hintedK_eq, hintedK_eq]

/-- **`atomK` is `atomOk`**, then the rest at the next free number and the sets. -/
theorem atomK_eq (a : Atom) (nx : ℕ → LeafSets → Bool) :
    atomK a spec sts k (hs, zs, ts) nx =
      (atomOk spec sts k hs zs ts a &&
        nx (k + (a.defs sts).length) (hintsOf k hs a, zerosOf k zs a, leafTopsOf k hs ts a)) := by
  cases a with
  | const d c =>
    show andK% (isNK k d) (succK k fun k' ↦
        nx k' (hs, zerosC k zs c, topsIf k ts (decide (c.limb 2 = 0)))) = _
    rw [andK_eq, isNK_eq, succK_eq]
    rfl
  | add d a b =>
    show andK% (isNK k d) (andK% (belowK k a) (andK% (belowK k b)
      (succK k fun k' ↦ nx k' (hs, zs, topsIf k ts (topOkK hs ts a && topOkK hs ts b))))) = _
    simp [andK_eq, isNK_eq, belowK_eq, succK_eq, topOkK_eq, atomOk, Atom.defs, hintsOf, zerosOf,
      leafTopsOf, Bool.and_assoc]
  | mul d a b =>
    show andK% (isNK k d) (andK% (belowK k a) (andK% (belowK k b)
      (succK k fun k' ↦ nx k' (hs, zs, topsIf k ts
        (hintedK hs a && topOkK hs ts b || topOkK hs ts a && hintedK hs b))))) = _
    simp [andK_eq, isNK_eq, belowK_eq, succK_eq, topOkK_eq, hintedK_eq, atomOk, Atom.defs, hintsOf,
      zerosOf, leafTopsOf, Bool.and_assoc]
  | copy d a =>
    show andK% (isNK k d) (andK% (belowK k a)
      (succK k fun k' ↦ nx k' (hs, zs, topsIf k ts (topOkK hs ts a)))) = _
    simp [andK_eq, isNK_eq, belowK_eq, succK_eq, topOkK_eq, atomOk, Atom.defs, hintsOf, zerosOf,
      leafTopsOf, Bool.and_assoc]
  | load d p off =>
    show Bool.rec (motive := fun _ ↦ Bool)
      (andK% (isNK k d) (andK% (loadOkK spec p off) (succK k fun k' ↦ nx k' (hs, zs, ts))))
      (andK% (belowK k d) (nx k (hs, zs, ts))) (storeAtK sts p off) = _
    simp only [andK_eq, isNK_eq, belowK_eq, loadOkK_eq, storeAtK_eq, succK_eq]
    cases hsa : storeAt sts p off <;>
      simp [atomOk, Atom.defs, hintsOf, zerosOf, leafTopsOf, hsa, Bool.and_assoc]
  | assertInK a b =>
    show andK% (hintedK hs a) (andK% (hintedK hs b) (andK% (belowK k a)
      (andK% (belowK k b) (nx k (hs, zs, ts))))) = _
    simp [andK_eq, hintedK_eq, belowK_eq, atomOk, Atom.defs, hintsOf, zerosOf, leafTopsOf,
      Bool.and_assoc]
  | keccak ins outs f =>
    show (Nat.beq ins.length 17 && Nat.beq outs.length (keccakOutCount f) && plainB f &&
      ListK.allK ins (belowK k) && ListK.allK (ins.drop 13) (zeroAtK zs) &&
      ListK.allK ins (topOkK hs ts) &&
      consecK outs k fun k' ↦ nx k' (hs, zs, (k, k') :: ts)) = _
    simp [consecK_eq, belowK_eq, zeroAtK_eq, topOkK_eq, ListK.allK_eq, atomOk, Atom.defs, hintsOf,
      zerosOf, leafTopsOf, Bool.and_assoc]
  | hint x =>
    cases x with
    | witness s d =>
      cases d with
      | stack cells =>
        show consecK cells k (fun k' ↦ nx k' ((k, k') :: hs, zs, ts)) = _
        rw [consecK_eq]; rfl
      | heap => rfl
    | _ => rfl
  | _ => rfl

/-- **The kernel's form is the check.** -/
theorem runOkK_eq : ∀ (ss : List Stmt) (k : ℕ) (hs : List (ℕ × ℕ)) (zs : List ℕ)
    (ts : List (ℕ × ℕ)), runOkK spec sts ss k (hs, zs, ts) = runOk spec sts ss k hs zs ts
  | [], _, _, _, _ => rfl
  | .atom a :: ss, k, hs, zs, ts => by
    show atomK a spec sts k (hs, zs, ts) (runOkK spec sts ss) = _
    rw [atomK_eq, runOkK_eq ss, runOk]
  | .ret vs :: ss, k, _, _, _ => by
    show List.rec (motive := fun _ ↦ Bool) (ListK.allK vs (belowK k)) (fun _ _ _ ↦ false) ss = _
    rw [belowK_eq, ListK.allK_eq]
    cases ss <;> simp [runOk]
  | .ite .. :: _, _, _, _, _ => rfl
  | .match_ .. :: _, _, _, _, _ => rfl
  | .call .. :: _, _, _, _, _ => rfl
  | .callIf .. :: _, _, _, _, _ => rfl
  | .dispatch .. :: _, _, _, _, _ => rfl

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
    (h : runOkK spec sts body k (hs, zs, ts) = true) : runOk spec sts tmpl k hs zs ts = true := by
  rw [← hb, ← runOkK_eq]
  exact h

end
end LeanVM.Guest.B1
