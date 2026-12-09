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
public import LeanVM.Guest.Word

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
* `keccak(l, r, out)` on two-cell runs: `Cmd.hash2`, one fresh `KECCAK` of the 64 bytes and their
  padding, whose output cells are the digest of the input cells' bytes (`hash2_pair`,
  `LeanVM.Guest.Ref.Keccak`).
* `if c != 0: N else: Z` on a word: `Cmd.ifNz c Z N`; `c` is in `K`, as the branch instruction
  asks.
* `assert a == b`, and a store into a cell written in every arm of a `match`: `Cmd.eq a b`.
* `assert log x < n`: `Cmd.range` against `k = g^(n-1)`, its complement and the two words it
  reads named.
* `match log c`: `Cmd.match_ c arms`, arm `j` at `c = g^j`.
* A call `f(args)` of a function whose relation is `R` (its meaning, proved): `Cmd.call f R args
  rets`, `R` on the argument and return words. A loop's conditional call `if c != 0: f(args)` is
  `Cmd.ifNz c [] [Cmd.call f R args []]`, a `match` of calls a `Cmd.match_` of one call per arm.
  A reference function with calls means its core function when every call's `R` is its callee's
  relation (`Cmd.CallsOk`).
* One `KECCAK` instruction on cells: `Cmd.keccak`, its own relation (`KeccakWords`, at a row of
  the `KECCAK` table); the builtins that lower to chains of them are Lean functions of these
  (`LeanVM.Guest.Ref.Keccak`).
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

/-- `t ** k` within `f` halvings of `k`: `t ** (k / 2)` squared, times `t` at an odd `k`. -/
def Tm.powF (t : Tm X) : Nat → Nat → Tm X
  | 0, _ => t
  | f + 1, k => if k < 2 then t else
      let a := t.powF f (k / 2)
      if k % 2 = 1 then .mul (.mul a a) t else .mul a a

/-- **`t ** k`, `k ≥ 1`, as the compiler raises a runtime word**: square and multiply over `k`'s
bits from the top. -/
def Tm.powC (t : Tm X) (k : Nat) : Tm X := t.powF k k

/-- One `KECCAK` on words (`Atom.keccak`'s relation): nine message words, its token word, at most
three written, and, unless the reader is free, at some row of the `KECCAK` table (`KeccakAt`). -/
def KeccakWords (rd : Reader) (msgs : List E) (tok : E) (outs : List E) (imm : Nat)
    (flags : KeccakFlags) : Prop :=
  msgs.length = 9 ∧ outs.length ≤ 3 ∧
    (rd.free = true ∨ ∃ p, p < rd.rows ∧ KeccakAt rd p msgs tok outs imm flags)

/-- The message words of `keccak(l, r, out)` on two-cell runs, the 64 bytes then their padding:
the `0x01`, zeros, and the last rate byte's `0x80`. -/
def hash2Msgs (l0 l1 r0 r1 : E) : List E :=
  [l0, l1, r0, r1, LeanVM.Guest.word 1 0, 0, 0, 0, LeanVM.Guest.word 9223372036854775808 0]

/-- The flags of `keccak(l, r, out)`: a fresh block in the even layout, the digest's two cells
written. -/
def hash2Flags : KeccakFlags := { w0 := true, w1 := true }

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
  /-- One `KECCAK`: nine message cells, its token cell, at most three written cells, its
  immediate and flags. -/
  | keccak (msgs : List (Tm X)) (tok : Tm X) (outs : List (Tm X)) (imm : Nat) (flags : KeccakFlags)
  /-- `match log c`: arm `j` at `c = g^j`. -/
  | match_ (c : Tm X) (arms : List (List (Cmd X)))
  /-- A call of the function `f`, whose relation on the memory, the argument and the return words
  is `R`. -/
  | call (f : FnId) (R : Reader → List E → List E → Prop) (args rets : List (Tm X))
  /-- `assert_in_k(a, b)`: both words in `K`. -/
  | inK (a b : Tm X)

mutual
/-- The relation of a command. -/
def Cmd.Sat (rd : Reader) (ρ : X → E) : Cmd X → Prop
  | .load d p off => LoadHolds rd (p.eval ρ) off (d.eval ρ)
  | .hash2 l0 l1 r0 r1 o0 o1 => ∃ tok, KeccakWords rd
      (hash2Msgs (l0.eval ρ) (l1.eval ρ) (r0.eval ρ) (r1.eval ρ)) tok [o0.eval ρ, o1.eval ρ] 0
      hash2Flags
  | .ifNz c z n =>
      IsInK (c.eval ρ) ∧ (c.eval ρ = 0 → Cmd.SatList rd ρ z) ∧ (c.eval ρ ≠ 0 → Cmd.SatList rd ρ n)
  | .eq a b => a.eval ρ = b.eval ρ
  | .range x y t1 t2 k => LoadHolds rd (x.eval ρ) 0 (t1.eval ρ) ∧ k.eval ρ = x.eval ρ * y.eval ρ ∧
      LoadHolds rd (y.eval ρ) 0 (t2.eval ρ)
  | .keccak msgs tok outs imm flags =>
      KeccakWords rd (msgs.map (Tm.eval ρ)) (tok.eval ρ) (outs.map (Tm.eval ρ)) imm flags
  | .inK a b => IsInK (a.eval ρ) ∧ IsInK (b.eval ρ)
  | .match_ c arms => Cmd.SatArms rd ρ (c.eval ρ) 0 arms
  | .call _ R args rets => R rd (args.map (Tm.eval ρ)) (rets.map (Tm.eval ρ))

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

/-! ## Calls -/

mutual
/-- A command's calls name their callees' relations under the call relation `C`. -/
def Cmd.CallOk (C : CallRel) (rd : Reader) : Cmd X → Prop
  | .call f R _ _ => ∀ args rets, C f args rets ↔ R rd args rets
  | .ifNz _ z n => Cmd.CallsOk C rd z ∧ Cmd.CallsOk C rd n
  | .match_ _ arms => Cmd.CallsOkArms C rd arms
  | .load .. | .hash2 .. | .eq .. | .range .. | .keccak .. | .inK .. => True

/-- Every call of a block names its callee's relation under `C`. -/
def Cmd.CallsOk (C : CallRel) (rd : Reader) : List (Cmd X) → Prop
  | [] => True
  | c :: cs => Cmd.CallOk C rd c ∧ Cmd.CallsOk C rd cs

/-- Every call of a `match`'s arms names its callee's relation under `C`. -/
def Cmd.CallsOkArms (C : CallRel) (rd : Reader) : List (List (Cmd X)) → Prop
  | [] => True
  | a :: as => Cmd.CallsOk C rd a ∧ Cmd.CallsOkArms C rd as
end

mutual
/-- A command calls no function. -/
def Cmd.noCall : Cmd X → Bool
  | .call .. => false
  | .ifNz _ z n => Cmd.noCalls z && Cmd.noCalls n
  | .match_ _ arms => Cmd.noCallsArms arms
  | .load .. | .hash2 .. | .eq .. | .range .. | .keccak .. | .inK .. => true

/-- A block calls no function. -/
def Cmd.noCalls : List (Cmd X) → Bool
  | [] => true
  | c :: cs => Cmd.noCall c && Cmd.noCalls cs

/-- A `match`'s arms call no function. -/
def Cmd.noCallsArms : List (List (Cmd X)) → Bool
  | [] => true
  | a :: as => Cmd.noCalls a && Cmd.noCallsArms as
end

mutual
theorem Cmd.callOk_of_noCall {C : CallRel} {rd : Reader} :
    ∀ c : Cmd X, Cmd.noCall c = true → Cmd.CallOk C rd c
  | .call .., h => by simp [Cmd.noCall] at h
  | .ifNz _ z n, h => by
    rw [Cmd.noCall, Bool.and_eq_true] at h
    exact ⟨Cmd.callsOk_of_noCalls z h.1, Cmd.callsOk_of_noCalls n h.2⟩
  | .match_ _ arms, h => Cmd.callsOkArms_of_noCallsArms arms h
  | .load .., _ | .hash2 .., _ | .eq .., _ | .range .., _ | .keccak .., _
  | .inK .., _ => trivial

/-- **A block without calls names every callee's relation**, under any call relation. -/
theorem Cmd.callsOk_of_noCalls {C : CallRel} {rd : Reader} :
    ∀ cs : List (Cmd X), Cmd.noCalls cs = true → Cmd.CallsOk C rd cs
  | [], _ => trivial
  | c :: cs, h => by
    rw [Cmd.noCalls, Bool.and_eq_true] at h
    exact ⟨Cmd.callOk_of_noCall c h.1, Cmd.callsOk_of_noCalls cs h.2⟩

theorem Cmd.callsOkArms_of_noCallsArms {C : CallRel} {rd : Reader} :
    ∀ arms : List (List (Cmd X)), Cmd.noCallsArms arms = true → Cmd.CallsOkArms C rd arms
  | [], _ => trivial
  | a :: as, h => by
    rw [Cmd.noCallsArms, Bool.and_eq_true] at h
    exact ⟨Cmd.callsOk_of_noCalls a h.1, Cmd.callsOkArms_of_noCallsArms as h.2⟩
end

/-- `ref_no_calls` proves `Cmd.CallsOk C rd body` for a closed block without calls, by the
kernel's evaluation of `Cmd.noCalls`. -/
macro "ref_no_calls" : tactic =>
  `(tactic| exact Cmd.callsOk_of_noCalls _ (by decide +kernel))

theorem Cmd.callsOk_append {C : CallRel} {rd : Reader} (as bs : List (Cmd X)) :
    Cmd.CallsOk C rd (as ++ bs) ↔ Cmd.CallsOk C rd as ∧ Cmd.CallsOk C rd bs := by
  induction as <;> simp [Cmd.CallsOk, *, and_assoc]

theorem Cmd.callsOk_unroll {C : CallRel} {rd : Reader} (lo hi : Nat) (body : Nat → List (Cmd X)) :
    Cmd.CallsOk C rd (unroll lo hi body) ↔ ∀ i, lo ≤ i → i < hi → Cmd.CallsOk C rd (body i) := by
  have h : ∀ l : List Nat, Cmd.CallsOk C rd (l.flatMap body) ↔
      ∀ i ∈ l, Cmd.CallsOk C rd (body i) := fun l ↦ by
    induction l <;> simp [Cmd.CallsOk, Cmd.callsOk_append, *]
  rw [unroll_def, h]
  exact ⟨fun H i h1 h2 ↦ H i (List.mem_range'_1.mpr ⟨h1, by omega⟩),
    fun H i hm ↦ by have := List.mem_range'_1.mp hm; exact H i this.1 (by omega)⟩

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
