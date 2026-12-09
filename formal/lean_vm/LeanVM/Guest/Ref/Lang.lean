/-
  LeanVM.Guest.Ref.Lang

  The runtime stage of the zkDSL: constraints on named words and branches on a word, and the
  relation a function of them denotes.
-/

module

public import LeanVM.Guest.Core
public import LeanVM.Guest.B2C.KernelList
public import LeanVM.Guest.B1.Common.HashPair
public import LeanVM.Guest.Ref.Attr

/-!
# Reference functions

The zkDSL (`crates/zkdsl_compiler/zkDSL.md`) has two stages. Its compile-time stage (`Const`
parameters, `unroll`, `if const`, a folded `if`, integer arithmetic, the rebinding of names) is
evaluated by the compiler; its runtime stage is what is left: reads and stores of memory words,
write-once frame cells, the Keccak builtins and branches on a word.

A source function's *reference function* is the source read stage by stage: a Lean function of
its `Const` arguments (the compile-time stage is Lean's own evaluation: `unroll` is `unroll`
below, `if const` an `if`) that returns its runtime stage as a `Func`, a list of commands on
words named as in the source (`X`: a parameter, a `StackBuf` cell, the word a read binds).

**Semantics** (`Func.Sem`). A function relates the memory reader, its argument words and its
return words: some valuation of its names satisfies every command. A name is a logic variable:
nothing is assumed of a frame cell before the command that writes it, so a store into a cell and
a `keccak` whose output lands on it are assertions about one word.

* `x[GEN ** k]` read into `d`, and `x[GEN ** k] = d`: `Cmd.load d x k`, one relation.
* `keccak(l, r, out)` on two-cell runs: `Cmd.hash2`, the output cells are the digest of the 64
  bytes of the input cells (`HashesPair`).
* `if c != 0: N else: Z` on a word: `Cmd.ifNz c Z N`; `c` is in `K`, as the branch instruction
  asks.
* `assert a == b`, and a store into a cell written in every arm of a `match`: `Cmd.eq a b`.
* `assert log x < n`: `Cmd.range` against `k = g^(n-1)`, its complement and the two words it
  reads named.
* `match log c`: `Cmd.match_ c arms`, arm `j` at `c = g^j`.
* One `KECCAK` instruction on cells: `Cmd.keccak`, its own relation (`KeccakWords`); the builtins
  that lower to chains of them are Lean functions of these (`LeanVM.Guest.Ref.Keccak`).
* A hint is a name: it emits no command, and the commands that read it constrain it.

`LeanVM.Guest.Ref.Link` ties a compiled specialization to its reference function.
`simp only [ref_norm]` unfolds a block of commands (`Cmd.SatList`), `unroll` and compile-time
`if`s included, into the meanings of its commands. `LeanVM.Guest.Ref.Verified` bundles a reference
function with its meaning.
-/

namespace LeanVM.Guest.Ref

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.B1

@[expose] public section

variable {X : Type}

/-- A word: a named one, a constant, a sum or a product. -/
inductive Tm (X : Type) where
  | v (x : X)
  | const (w : E)
  | add (a b : Tm X)
  | mul (a b : Tm X)

/-- The word a term denotes under a valuation of the names. -/
def Tm.eval (ρ : X → E) : Tm X → E
  | .v x => ρ x
  | .const w => w
  | .add a b => a.eval ρ + b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ

/-- One `KECCAK` on words (`Atom.keccak`'s relation): thirteen read, one, two or thirteen
written. -/
def KeccakWords (ins outs : List E) (inOdd outOdd : Bool) : Prop :=
  ins.length = 13 ∧ ∃ oc : KeccakOutputCells, outs.length = oc.cellCount ∧
    KeccakCellsRelation (cells13 ins) (cells13 outs) (.cells inOdd outOdd oc)

/-- One `KECCAK` on words in the mode `mode` (`Atom.keccakMode`'s relation): thirteen read, the
mode's written. -/
def KeccakWordsM (ins outs : List E) (mode : KeccakMode) : Prop :=
  ins.length = 13 ∧ outs.length = mode.cellCount ∧
    KeccakCellsRelation (cells13 ins) (cells13 outs) mode

/-- A runtime command. -/
inductive Cmd (X : Type) where
  /-- The memory word at `p·g^off` is `d`: a read into `d`, or a store of `d`. -/
  | load (d p : Tm X) (off : Nat)
  /-- `keccak(l, r, out)` on two-cell runs. -/
  | hash2 (l0 l1 r0 r1 o0 o1 : Tm X)
  /-- A branch on the word `c`: `zero` at `c = 0`, else `nonzero`. -/
  | ifNz (c : Tm X) (zero nonzero : List (Cmd X))
  /-- `a == b`: an `assert`, or the store of `b` into the cell `a` names. -/
  | eq (a b : Tm X)
  /-- `assert log x < n`, `k = g^(n-1)`: `x` and its complement `y`, `k = x·y`, are pointers to the
  words `t1` and `t2`. -/
  | range (x y t1 t2 k : Tm X)
  /-- One `KECCAK` of thirteen read cells into one, two or thirteen written cells, in the given
  layouts. -/
  | keccak (ins outs : List (Tm X)) (inOdd outOdd : Bool)
  /-- One `KECCAK` of thirteen read cells in the mode `mode`: a window, or place mode. -/
  | keccakM (ins outs : List (Tm X)) (mode : KeccakMode)
  /-- `match log c`: arm `j` at `c = g^j`. -/
  | match_ (c : Tm X) (arms : List (List (Cmd X)))

mutual
/-- The relation of a command. -/
def Cmd.Sat (rd : Reader) (ρ : X → E) : Cmd X → Prop
  | .load d p off => LoadHolds rd (p.eval ρ) off (d.eval ρ)
  | .hash2 l0 l1 r0 r1 o0 o1 =>
      HashesPair (l0.eval ρ) (l1.eval ρ) (r0.eval ρ) (r1.eval ρ) (o0.eval ρ) (o1.eval ρ)
  | .ifNz c z n =>
      IsInK (c.eval ρ) ∧ (c.eval ρ = 0 → Cmd.SatList rd ρ z) ∧ (c.eval ρ ≠ 0 → Cmd.SatList rd ρ n)
  | .eq a b => a.eval ρ = b.eval ρ
  | .range x y t1 t2 k => LoadHolds rd (x.eval ρ) 0 (t1.eval ρ) ∧ k.eval ρ = x.eval ρ * y.eval ρ ∧
      LoadHolds rd (y.eval ρ) 0 (t2.eval ρ)
  | .keccak ins outs inOdd outOdd =>
      KeccakWords (ins.map (Tm.eval ρ)) (outs.map (Tm.eval ρ)) inOdd outOdd
  | .keccakM ins outs mode => KeccakWordsM (ins.map (Tm.eval ρ)) (outs.map (Tm.eval ρ)) mode
  | .match_ c arms => Cmd.SatArms rd ρ (c.eval ρ) 0 arms

/-- Every command of a block holds. -/
def Cmd.SatList (rd : Reader) (ρ : X → E) : List (Cmd X) → Prop
  | [] => True
  | c :: cs => Cmd.Sat rd ρ c ∧ Cmd.SatList rd ρ cs

/-- Arm `j + i` holds at `w = g^(j + i)`, for some arm `i` of the list. -/
def Cmd.SatArms (rd : Reader) (ρ : X → E) (w : E) : Nat → List (List (Cmd X)) → Prop
  | _, [] => False
  | j, a :: as => (w = ofK (addressOfIndex j) ∧ Cmd.SatList rd ρ a) ∨ Cmd.SatArms rd ρ w (j + 1) as
end

/-- A reference function's runtime stage: its parameters' names, its commands, the words it
returns. -/
structure Func (X : Type) where
  params : List X
  body : List (Cmd X)
  rets : List (Tm X)

/-- A reference function's relation: some valuation of the names takes the parameters to the
arguments, satisfies every command and takes the returned terms to the return words. -/
def Func.Sem (rd : Reader) (r : Func X) (args rets : List E) : Prop :=
  ∃ ρ : X → E, r.params.map ρ = args ∧ Cmd.SatList rd ρ r.body ∧ r.rets.map (Tm.eval ρ) = rets

/-- `for i in unroll(lo, hi)`: the commands of each iteration, in order, joined by the recursor
(`flatR`, `B2C.mapR`), which the kernel walks faster than `List.flatMap`; `unroll_def` is that form. -/
def unroll (lo hi : Nat) (body : Nat → List (Cmd X)) : List (Cmd X) :=
  flatR (B2C.mapR body (List.range' lo (hi - lo)))

theorem unroll_def (lo hi : Nat) (body : Nat → List (Cmd X)) :
    unroll lo hi body = (List.range' lo (hi - lo)).flatMap body := by
  rw [unroll, flatR_eq, B2C.mapR_eq, List.flatMap_def]

/-! ## Blocks -/

variable {rd : Reader} {ρ : X → E}

@[ref_norm] theorem Cmd.satList_nil : Cmd.SatList rd ρ [] := trivial

@[ref_norm] theorem Cmd.satList_cons {c : Cmd X} {cs : List (Cmd X)} :
    Cmd.SatList rd ρ (c :: cs) ↔ c.Sat rd ρ ∧ Cmd.SatList rd ρ cs := Iff.rfl

@[ref_norm] theorem Cmd.satList_append (as bs : List (Cmd X)) :
    Cmd.SatList rd ρ (as ++ bs) ↔ Cmd.SatList rd ρ as ∧ Cmd.SatList rd ρ bs := by
  induction as <;> simp [Cmd.SatList, *, and_assoc]

@[ref_norm] theorem Cmd.satList_unroll (lo hi : Nat) (body : Nat → List (Cmd X)) :
    Cmd.SatList rd ρ (unroll lo hi body) ↔ ∀ i, lo ≤ i → i < hi → Cmd.SatList rd ρ (body i) := by
  have h : ∀ l : List Nat, Cmd.SatList rd ρ (l.flatMap body) ↔
      ∀ i ∈ l, Cmd.SatList rd ρ (body i) := fun l ↦ by
    induction l <;> simp [Cmd.SatList, Cmd.satList_append, *]
  rw [unroll_def, h]
  exact ⟨fun H i h1 h2 ↦ H i (List.mem_range'_1.mpr ⟨h1, by omega⟩),
    fun H i hm ↦ by have := List.mem_range'_1.mp hm; exact H i this.1 (by omega)⟩

/-- A block chosen by a compile-time condition. -/
@[ref_norm] theorem Cmd.satList_ite {c : Prop} [Decidable c] (a b : List (Cmd X)) :
    Cmd.SatList rd ρ (if c then a else b) ↔ if c then Cmd.SatList rd ρ a else Cmd.SatList rd ρ b := by
  split <;> rfl

attribute [ref_norm] Cmd.Sat Tm.eval

/-- **A `match`**: some arm `i` is taken, at `w = g^(j + i)`. -/
theorem Cmd.satArms_iff {w : E} : ∀ (j : Nat) (arms : List (List (Cmd X))),
    Cmd.SatArms rd ρ w j arms ↔
      ∃ i, ∃ h : i < arms.length, w = ofK (addressOfIndex (j + i)) ∧ Cmd.SatList rd ρ arms[i]
  | j, [] => by simp [Cmd.SatArms]
  | j, a :: as => by
    rw [Cmd.SatArms, Cmd.satArms_iff (j + 1) as]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨0, by simp, by simpa using h⟩
      · exact ⟨i + 1, by simpa using hi, by simpa [Nat.add_assoc, Nat.add_comm 1] using h⟩
    · rintro ⟨_ | i, hi, h⟩
      · exact .inl (by simpa using h)
      · exact .inr ⟨i, by simpa using hi, by simpa [Nat.add_assoc, Nat.add_comm 1] using h⟩

end
end LeanVM.Guest.Ref
