/-
  LeanVM.Guest.B1.Opening.LeafRun

  A straight-line leaf run in order: a valuation satisfying its atoms, the hints' words given.
-/

module

public import LeanVM.Guest.B1.Sig.Frame
public import LeanVM.Guest.Memory.Straight
public import LeanVM.Guest.ListK
public import LeanVM.Guest.Value.KeccakLayout
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.Value.KeccakChain
import Mathlib.Data.List.GetD

/-!
# A leaf run in order

`runOk spec sts ss k hs` checks a block of atoms ending in a return, numbered densely from `k`:
each atom reads values numbered below the next free number and defines the next ones (a constant,
a sum, a product, a copy, a load through a parameter at an offset `spec` lists, a plain `KECCAK`
(`plainFlags`), a witness hint into frame cells), asserts hinted cells in `K` (`hs`, the hinted
ranges), or stores a value: a load at a cell `sts` lists, whose word is a value already defined.

`exists_run`: such a block has a valuation satisfying every atom but its stores, equal to a given
one below `k` and to the hints' words `h` (all in `K`) on the hinted cells, when the memory holds
a word at every load `spec` allows. A store holds there when the memory holds its value's word,
which its caller shows from the atoms before it (`noLoad`, `not_store_of_noLoad`: the atoms of a
block without loads are no stores). `runOk_atoms`, `atomOk_kind`: the block is atoms and a return,
its loads `spec`'s or `sts`', placing nothing.

`runOkK` is the check as the kernel evaluates it, equal to `runOk` (`runOkK_eq`): one dispatch a
statement, by the recursors, the next free number evaluated at each step
(`notes/kernel-cost.md`).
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
  | .keccak _ outs _ _ => outs
  | .hint (.witness _ (.stack cells)) => cells
  | _ => []

/-- An atom of a leaf run, the next free number `k` and the hinted ranges `hs`. -/
def atomOk (spec : List (ℕ × ℕ × ℕ)) (sts : List (ℕ × ℕ)) (k : ℕ) (hs : List (ℕ × ℕ)) :
    Atom → Bool
  | .const d _ => isN k d
  | .add d a b | .mul d a b => isN k d && below k a && below k b
  | .copy d s => isN k d && below k s
  | .load d p off => bif storeAt sts p off then below k d else isN k d && loadOk spec p off
  | .assertInK a b => hinted hs a && hinted hs b && below k a && below k b
  | .keccak ins outs _ f => Nat.beq ins.length 13 && Nat.beq outs.length (keccakOutCount f) &&
      Value.Keccak.plainFlags f && ins.all (below k) && consec k outs
  | .hint (.witness _ (.stack cells)) => consec k cells
  | _ => false

/-- The hinted ranges after an atom. -/
def hintsOf (k : ℕ) (hs : List (ℕ × ℕ)) : Atom → List (ℕ × ℕ)
  | .hint (.witness _ (.stack cells)) => (k, k + cells.length) :: hs
  | _ => hs

/-- **A leaf run**: atoms in order from the next free number `k`, then a return. -/
def runOk (spec : List (ℕ × ℕ × ℕ)) (sts : List (ℕ × ℕ)) : List Stmt → ℕ → List (ℕ × ℕ) → Bool
  | [], _, _ => false
  | .atom a :: ss, k, hs =>
    atomOk spec sts k hs a && runOk spec sts ss (k + (a.defs sts).length) (hintsOf k hs a)
  | .ret vs :: ss, k, _ => ss.isEmpty && vs.all (below k)
  | _ :: _, _, _ => false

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

/-- Output cell `c` of a plain `KECCAK` with the flags `f` whose output is `O`: under `st` the
state's cell `c` in the layout `outOdd`, else the digest's first cell, then its second. -/
def leafOutCell (f : KeccakFlags) (O : KeccakState) (c : ℕ) : E :=
  if f.st then cellsOfState O f.outOdd (Fin.ofNat 13 c)
  else if c = 0 then firstOutputCell O else secondOutputCell f.trunc O

/-- **A plain `KECCAK` holds** when its output values are the honest output cells
(`leafOutCell`) of the state its read cells hold. -/
theorem keccak_holds_plain {rd : Reader} {σ : Val} {ins outs : List V} {imm : ℕ} {f : KeccakFlags}
    (hpl : Value.Keccak.plainFlags f = true) (hi : ins.length = 13)
    (hol : outs.length = keccakOutCount f)
    (hw : ∀ c (hc : c < outs.length), σ outs[c] =
      leafOutCell f (keccakF1600 (stateOfCells (withImmediate (cells13 (ins.map σ)) (K.ofBits imm)) f.odd)) c) :
    (Atom.keccak ins outs imm f).Holds rd σ := by
  have hsw : f.sw = none := by
    simp only [Value.Keccak.plainFlags, Bool.and_eq_true, Option.isNone_iff_eq_none] at hpl
    exact hpl.2
  have hget : ∀ c (hc : c < outs.length), (outs.map σ).getD c 0 = leafOutCell f
      (keccakF1600 (stateOfCells (withImmediate (cells13 (ins.map σ)) (K.ofBits imm)) f.odd)) c :=
    fun c hc ↦ by rw [getD_lt (by simpa using hc), List.getElem_map, hw c hc]
  refine ⟨hi, hol, Vector.replicate 18 0, _,
    by rw [Value.Keccak.keccakInput_plain hpl, cellsOf_plain hpl], ?_⟩
  unfold KeccakWrites
  split
  · rename_i hst
    intro c
    rw [hget c (by rw [hol, keccakOutCount, ite_eq_left hst]; exact c.isLt), leafOutCell, ite_eq_left hst,
      show Fin.ofNat 13 c.val = c from Fin.ext (Nat.mod_eq_of_lt c.isLt)]
  · rename_i hst
    rw [hsw]
    refine ⟨fun _ ↦ ?_, fun hw1 ↦ ?_⟩
    · rw [hget 0 (by rw [hol]; unfold keccakOutCount; split <;> (try split) <;> omega), leafOutCell,
        ite_eq_right hst, ite_eq_left rfl]
    · rw [hget 1 (by rw [hol, keccakOutCount, ite_eq_right hst, ite_eq_left hw1]; omega), leafOutCell,
        ite_eq_right hst, ite_eq_right (by omega)]

/-- The word an atom's run gives a value it defines, a hinted one `h`'s. -/
noncomputable def _root_.LeanVM.Guest.Core.Atom.outV (rd : Reader) (h σ : Val) : Atom → V → E
  | .const _ c, _ => c
  | .add _ a b, _ => σ a + σ b
  | .mul _ a b, _ => σ a * σ b
  | .copy _ s, _ => σ s
  | .load _ p off, _ => (rd ((σ p).limb 0 * addressOfIndex off)).getD 0
  | .keccak ins outs imm f, v =>
      leafOutCell f (keccakF1600 (stateOfCells (withImmediate (cells13 (ins.map σ)) (K.ofBits imm)) f.odd))
        (v.idx - (outs.headD v).idx)
  | _, v => h v

/-- An atom run on `σ`: the values it defines set. -/
noncomputable def _root_.LeanVM.Guest.Core.Atom.run (sts : List (ℕ × ℕ)) (rd : Reader)
    (h σ : Val) (a : Atom) : Val :=
  fun v ↦ if v ∈ a.defs sts then a.outV rd h σ v else σ v

variable {rd : Reader} {h σ : Val} {spec : List (ℕ × ℕ × ℕ)} {sts hs : List (ℕ × ℕ)} {k : ℕ}

theorem _root_.LeanVM.Guest.Core.Atom.run_of_mem {a : Atom} {v : V} (hv : v ∈ a.defs sts) :
    a.run sts rd h σ v = a.outV rd h σ v :=
  ite_eq_left hv

/-- The values an atom defines are numbered from `k`. -/
theorem atomOk_defs {a : Atom} (hok : atomOk spec sts k hs a = true) {v : V}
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
  | keccak ins outs imm f =>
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
theorem _root_.LeanVM.Guest.Core.Atom.run_below {a : Atom} (hok : atomOk spec sts k hs a = true)
    {j : ℕ} (hj : j < k) : a.run sts rd h σ (.n j) = σ (.n j) := by
  refine ite_eq_right fun hm ↦ ?_
  obtain ⟨i, hi, -, e⟩ := atomOk_defs hok hm
  have := n_inj e
  omega

/-- A run keeps a value numbered below `k`. -/
theorem _root_.LeanVM.Guest.Core.Atom.run_of_below {a : Atom}
    (hok : atomOk spec sts k hs a = true) {v : V} (hv : below k v = true) :
    a.run sts rd h σ v = σ v := by
  obtain ⟨j, hj, rfl⟩ := below_eq hv
  exact Atom.run_below hok hj

/-- **An atom's values are numbered below the next free number.** -/
theorem atomOk_vals {a : Atom} (hok : atomOk spec sts k hs a = true) (hsp : ∀ q ∈ spec, q.1 < k)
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
  | keccak ins outs imm f =>
    simp only [atomOk, Bool.and_eq_true, List.all_eq_true] at hok
    simp only [Atom.vals, List.mem_append] at hv
    rcases hv with hv | hv
    · exact lo (hok.1.2 v hv)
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
parameters, `spec`'s in `K` and readable; the hinted cells are in `K`. -/
structure RunInv (rd : Reader) (spec : List (ℕ × ℕ × ℕ)) (sts hs : List (ℕ × ℕ)) (k : ℕ)
    (σ : Val) : Prop where
  lt : ∀ q ∈ spec, q.1 < k
  st : ∀ s ∈ sts, s.1 < k
  ptr : ∀ q ∈ spec, IsInK (σ (.n q.1)) ∧
    ∀ off, q.2.1 ≤ off → off < q.2.2 → (rd ((σ (.n q.1)).limb 0 * addressOfIndex off)).isSome
  hint : ∀ r ∈ hs, r.2 ≤ k ∧ ∀ j, r.1 ≤ j → j < r.2 → IsInK (σ (.n j))

theorem hintsOf_mem {a : Atom} {r : ℕ × ℕ} (hr : r ∈ hintsOf k hs a) :
    r ∈ hs ∨ ∃ s cells, a = .hint (.witness s (.stack cells)) ∧ r = (k, k + cells.length) := by
  unfold hintsOf at hr
  split at hr
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact Or.inr ⟨_, _, rfl, rfl⟩
    · exact Or.inl hr
  · exact Or.inl hr

/-- **A run keeps `RunInv`**, the hinted words in `K`. -/
theorem _root_.LeanVM.Guest.Core.Atom.run_inv {a : Atom} (hok : atomOk spec sts k hs a = true)
    (hK : ∀ v, IsInK (h v)) (hI : RunInv rd spec sts hs k σ) :
    RunInv rd spec sts (hintsOf k hs a) (k + (a.defs sts).length) (a.run sts rd h σ) := by
  refine ⟨fun q hq ↦ by have := hI.lt q hq; omega, fun s hs ↦ by have := hI.st s hs; omega,
    fun q hq ↦ ?_, fun r hr ↦ ?_⟩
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

/-- **An atom that is no store holds after its run.** -/
theorem _root_.LeanVM.Guest.Core.Atom.run_holds {a : Atom} (hok : atomOk spec sts k hs a = true)
    (hI : RunInv rd spec sts hs k σ) (hns : isStore sts a = false) :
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
  | keccak ins outs imm f =>
    simp only [atomOk, Bool.and_eq_true, List.all_eq_true] at hok'
    obtain ⟨⟨⟨⟨hin, hout⟩, hpl⟩, hins⟩, hc⟩ := hok'
    have hmap : ins.map (Atom.run sts rd h σ (.keccak ins outs imm f)) = ins.map σ :=
      List.map_congr_left fun v hv ↦ Atom.run_of_below hok (hins v hv)
    have hol : outs.length = keccakOutCount f := Nat.eq_of_beq_eq_true hout
    refine keccak_holds_plain hpl (Nat.eq_of_beq_eq_true hin) hol fun c hcl ↦ ?_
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
    (σ : Val), runOk spec sts ss k hs = true → RunInv rd spec sts hs k σ →
    ∃ σ' : Val, (∀ j < k, σ' (.n j) = σ (.n j)) ∧
      (∀ a, Stmt.atom a ∈ ss → isStore sts a = false → a.Holds rd σ') ∧
      ∀ s cells, Stmt.atom (.hint (.witness s (.stack cells))) ∈ ss → ∀ v ∈ cells, σ' v = h v
  | [], _, _, _, hok, _ => by simp [runOk] at hok
  | .atom a :: ss, k, hs, σ, hok, hI => by
    simp only [runOk, Bool.and_eq_true] at hok
    obtain ⟨ha, hss⟩ := hok
    obtain ⟨σ', h1, h2, h3⟩ := exists_run hK ss _ _ (a.run sts rd h σ) hss (Atom.run_inv ha hK hI)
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
  | .ret vs :: ss, k, _, σ, hok, _ => by
    simp only [runOk, Bool.and_eq_true, List.isEmpty_iff] at hok
    obtain rfl := hok.1
    exact ⟨σ, fun _ _ ↦ rfl, fun a ha ↦ by simp at ha, fun s cells ha ↦ by simp at ha⟩
  | .ite .. :: _, _, _, _, hok, _ => by simp [runOk] at hok
  | .match_ .. :: _, _, _, _, hok, _ => by simp [runOk] at hok
  | .call .. :: _, _, _, _, hok, _ => by simp [runOk] at hok
  | .callIf .. :: _, _, _, _, hok, _ => by simp [runOk] at hok
  | .dispatch .. :: _, _, _, _, hok, _ => by simp [runOk] at hok

/-! ## The block's shape -/

/-- **A leaf run is atoms, each passing `atomOk` somewhere, then a return.** -/
theorem runOk_atoms : ∀ (ss : List Stmt) (k : ℕ) (hs : List (ℕ × ℕ)),
    runOk spec sts ss k hs = true →
    ∃ (A : List Atom) (vs : List V), ss = A.map Stmt.atom ++ [.ret vs] ∧
      ∀ a ∈ A, ∃ k' hs', atomOk spec sts k' hs' a = true
  | [], _, _, hok => by simp [runOk] at hok
  | .atom a :: ss, k, hs, hok => by
    simp only [runOk, Bool.and_eq_true] at hok
    obtain ⟨A, vs, rfl, hA⟩ := runOk_atoms ss _ _ hok.2
    refine ⟨a :: A, vs, rfl, fun b hb ↦ ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, _, hok.1⟩
    · exact hA b hb
  | .ret vs :: ss, _, _, hok => by
    simp only [runOk, Bool.and_eq_true, List.isEmpty_iff] at hok
    obtain rfl := hok.1
    exact ⟨[], vs, rfl, fun _ h ↦ absurd h (by simp)⟩
  | .ite .. :: _, _, _, hok => by simp [runOk] at hok
  | .match_ .. :: _, _, _, hok => by simp [runOk] at hok
  | .call .. :: _, _, _, hok => by simp [runOk] at hok
  | .callIf .. :: _, _, _, hok => by simp [runOk] at hok
  | .dispatch .. :: _, _, _, hok => by simp [runOk] at hok

/-- **An atom of a leaf run places nothing and loads as `spec` says or stores as `sts` says.** -/
theorem atomOk_kind {a : Atom} (hok : atomOk spec sts k hs a = true) :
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

/-- A hint of a leaf run, then `nx` at the next free number and the hinted ranges. -/
noncomputable def hintK : Hint → ℕ → List (ℕ × ℕ) → (ℕ → List (ℕ × ℕ) → Bool) → Bool :=
  Hint.rec (motive := fun _ ↦ ℕ → List (ℕ × ℕ) → (ℕ → List (ℕ × ℕ) → Bool) → Bool)
    (fun _ d k hs nx ↦ Dest.rec (motive := fun _ ↦ Bool)
      (fun cells ↦ consecK cells k fun k' ↦ nx k' ((k, k') :: hs)) (fun _ _ _ ↦ false) d)
    (fun _ _ _ _ _ _ _ ↦ false) (fun _ _ _ _ _ _ ↦ false) (fun _ _ _ _ _ _ _ _ _ _ ↦ false)
    (fun _ _ _ _ _ _ _ _ ↦ false) (fun _ _ _ _ _ ↦ false) (fun _ _ _ _ _ _ _ ↦ false)
    (fun _ _ _ _ _ ↦ false) (fun _ _ _ _ _ ↦ false) (fun _ _ _ _ _ ↦ false) (fun _ _ _ _ ↦ false)

/-- An atom of a leaf run (`atomOk`), then `nx` at the next free number and the hinted ranges: one
dispatch on the atom, its cases closed terms. -/
noncomputable def atomK : Atom → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) →
    (ℕ → List (ℕ × ℕ) → Bool) → Bool :=
  Atom.rec (motive := fun _ ↦ List (ℕ × ℕ × ℕ) → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) →
      (ℕ → List (ℕ × ℕ) → Bool) → Bool)
    (fun d _ _ _ k hs nx ↦ andK% (isNK k d) (succK k fun k' ↦ nx k' hs))
    (fun d a b _ _ k hs nx ↦ andK% (isNK k d) (andK% (belowK k a) (andK% (belowK k b)
      (succK k fun k' ↦ nx k' hs))))
    (fun d a b _ _ k hs nx ↦ andK% (isNK k d) (andK% (belowK k a) (andK% (belowK k b)
      (succK k fun k' ↦ nx k' hs))))
    (fun d s _ _ k hs nx ↦ andK% (isNK k d) (andK% (belowK k s) (succK k fun k' ↦ nx k' hs)))
    (fun d p off spec sts k hs nx ↦ Bool.rec (motive := fun _ ↦ Bool)
      (andK% (isNK k d) (andK% (loadOkK spec p off) (succK k fun k' ↦ nx k' hs)))
      (andK% (belowK k d) (nx k hs)) (storeAtK sts p off))
    (fun _ _ _ _ _ _ _ ↦ false) (fun _ _ _ _ _ _ _ _ ↦ false) (fun _ _ _ _ _ _ _ _ _ _ ↦ false)
    (fun a b _ _ k hs nx ↦ andK% (hintedK hs a) (andK% (hintedK hs b) (andK% (belowK k a)
      (andK% (belowK k b) (nx k hs)))))
    (fun ins outs _ f _ _ k hs nx ↦ Nat.beq ins.length 13 && Nat.beq outs.length (keccakOutCount f) &&
      Value.Keccak.plainFlags f && ListK.allK ins (belowK k) && consecK outs k fun k' ↦ nx k' hs)
    (fun _ _ _ _ _ _ _ ↦ false) (fun x _ _ k hs nx ↦ hintK x k hs nx)
    (fun _ _ _ _ _ _ _ ↦ false)

/-- **`runOk`, as the kernel evaluates it.** -/
noncomputable def runOkK (spec : List (ℕ × ℕ × ℕ)) (sts : List (ℕ × ℕ)) (ss : List Stmt) :
    ℕ → List (ℕ × ℕ) → Bool :=
  List.rec (motive := fun _ ↦ ℕ → List (ℕ × ℕ) → Bool) (fun _ _ ↦ false)
    (fun s ss ih k hs ↦ Stmt.casesOn (motive_1 := fun _ ↦ Bool) s
      (fun a ↦ atomK a spec sts k hs ih) (fun _ _ _ ↦ false) (fun _ _ ↦ false)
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

/-- **`atomK` is `atomOk`**, then the rest at the next free number and the hinted ranges. -/
theorem atomK_eq (a : Atom) (nx : ℕ → List (ℕ × ℕ) → Bool) :
    atomK a spec sts k hs nx =
      (atomOk spec sts k hs a && nx (k + (a.defs sts).length) (hintsOf k hs a)) := by
  cases a with
  | const d c =>
    show andK% (isNK k d) (succK k fun k' ↦ nx k' hs) = (isN k d && nx (k + 1) hs)
    rw [andK_eq, isNK_eq, succK_eq]
  | add d a b =>
    show andK% (isNK k d) (andK% (belowK k a) (andK% (belowK k b)
      (succK k fun k' ↦ nx k' hs))) = (isN k d && below k a && below k b && nx (k + 1) hs)
    simp only [andK_eq, isNK_eq, belowK_eq, succK_eq, Bool.and_assoc]
  | mul d a b =>
    show andK% (isNK k d) (andK% (belowK k a) (andK% (belowK k b)
      (succK k fun k' ↦ nx k' hs))) = (isN k d && below k a && below k b && nx (k + 1) hs)
    simp only [andK_eq, isNK_eq, belowK_eq, succK_eq, Bool.and_assoc]
  | copy d s =>
    show andK% (isNK k d) (andK% (belowK k s) (succK k fun k' ↦ nx k' hs)) =
      (isN k d && below k s && nx (k + 1) hs)
    simp only [andK_eq, isNK_eq, belowK_eq, succK_eq, Bool.and_assoc]
  | load d p off =>
    show Bool.rec (motive := fun _ ↦ Bool)
      (andK% (isNK k d) (andK% (loadOkK spec p off) (succK k fun k' ↦ nx k' hs)))
      (andK% (belowK k d) (nx k hs)) (storeAtK sts p off) = _
    simp only [andK_eq, isNK_eq, belowK_eq, loadOkK_eq, storeAtK_eq, succK_eq]
    cases hsa : storeAt sts p off <;> simp [atomOk, Atom.defs, hintsOf, hsa, Bool.and_assoc]
  | assertInK a b =>
    show andK% (hintedK hs a) (andK% (hintedK hs b) (andK% (belowK k a)
      (andK% (belowK k b) (nx k hs)))) =
      (hinted hs a && hinted hs b && below k a && below k b && nx k hs)
    simp only [andK_eq, hintedK_eq, belowK_eq, Bool.and_assoc]
  | keccak ins outs imm f =>
    show (Nat.beq ins.length 13 && Nat.beq outs.length (keccakOutCount f) &&
      Value.Keccak.plainFlags f && ListK.allK ins (belowK k) && consecK outs k fun k' ↦ nx k' hs) = _
    rw [consecK_eq, belowK_eq, ListK.allK_eq, ← Bool.and_assoc]; rfl
  | hint x =>
    cases x with
    | witness s d =>
      cases d with
      | stack cells =>
        show consecK cells k (fun k' ↦ nx k' ((k, k') :: hs)) = _
        rw [consecK_eq]; rfl
      | heap => rfl
    | _ => rfl
  | _ => rfl

/-- **The kernel's form is the check.** -/
theorem runOkK_eq : ∀ (ss : List Stmt) (k : ℕ) (hs : List (ℕ × ℕ)),
    runOkK spec sts ss k hs = runOk spec sts ss k hs
  | [], _, _ => rfl
  | .atom a :: ss, k, hs => by
    show atomK a spec sts k hs (runOkK spec sts ss) = _
    rw [atomK_eq, runOkK_eq ss, runOk]
  | .ret vs :: ss, k, _ => by
    show List.rec (motive := fun _ ↦ Bool) (ListK.allK vs (belowK k)) (fun _ _ _ ↦ false) ss = _
    rw [belowK_eq, ListK.allK_eq]
    cases ss <;> simp [runOk]
  | .ite .. :: _, _, _ => rfl
  | .match_ .. :: _, _, _ => rfl
  | .call .. :: _, _, _ => rfl
  | .callIf .. :: _, _, _ => rfl
  | .dispatch .. :: _, _, _ => rfl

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
    (h : runOkK spec sts body k hs = true) : runOk spec sts tmpl k hs = true := by
  rw [← hb, ← runOkK_eq]
  exact h

end
end LeanVM.Guest.B1
