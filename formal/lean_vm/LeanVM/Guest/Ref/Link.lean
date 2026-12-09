/-
  LeanVM.Guest.Ref.Link

  A compiled function is its reference function: a check the kernel evaluates per specialization,
  and its soundness.
-/

module

public import LeanVM.Guest.Ref.Lang
public import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.Value.KeccakSponge
public import LeanVM.Guest.Renumber
import LeanVM.Guest.Value.FieldBits
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-!
# Linking a core function to a reference function

`Map.check m f r` compares a core function `f` (`LeanVM.Guest.Core`, renumbered: its values are
`V.n k`) with a reference function `r` (`LeanVM.Guest.Ref`) given a map `m`, and
`Map.check_sem_iff` is what a `true` gives: the two relations are equal. The check is evaluated by
the kernel, once per specialization (`decide +kernel`); `Linked f r` is the check against the
inferred map.

**The check** (`Map.check`) walks the core body and the commands of `r` together, given a `Map`:
the term over `r`'s names of every core value (`Map.h`), and which values are *owners*, each
standing for the name its term is. No two owners have one name (`distinct`).

* `SET`, `XOR`, `MUL` and copies into a value are its definition: its term must be the term of the
  atom's right side, and no command of `r` answers it. So the constants the lowering sets (the
  Keccak padding run, a stored zero), their sharing and the copies into return cells are invisible
  in `r`. Into a known value or an owner (a cell every arm of a `match` writes) they answer a
  `Cmd.eq` of its term and the right side's (`Map.assign`).
* A `DEREF` (a touch too) answers a `Cmd.load`, a `KECCAK` of four cells and the 64-byte padding into two cells a
  `Cmd.hash2` (`keccak_pair_iff`), any other `KECCAK` a `Cmd.keccak`, an `assert` a `Cmd.eq`, a
  range check a `Cmd.range`, a forward branch a `Cmd.ifNz` and a `match` a `Cmd.match_` whose
  arms answer its arms exactly, on equal terms. A hint answers nothing.
* A value is read only once *known*: defined on this path, or the owner of the name its term is
  (a hinted or loaded word, an output cell). A branch's or an arm's definitions are forgotten at
  its join.

The kernel is slow per step of a recursion, so the check spends a bounded number of steps per
value: the known values and the owned names' numbers (`Coded`) are bit sets, and a value's entry
is read from a list by `sfx`, in order of first occurrence.

**Soundness.** From a valuation `σ` of the core values, the names take their owners' words
(`Map.rho`, `Map.rho_owner`); every known value's word is then its term's (`Map.Known`), and each
core atom gives its command (`Map.stmts_fwd`). From a valuation `ρ` of the names, every core value
takes its term's word (`Map.sig`), and each command gives its atom, a definition holding by the
check on terms (`Map.stmts_bwd`). Both read a call command as its callee's relation under the
core's call relation `C` (`Cmd.SatC`), which is the command's own relation when the call names
it (`Cmd.CallsOk`, `Cmd.satListC_iff`).

* A call answers a `Cmd.call` of its callee, on equal terms, its return values owners; a
  `callIf` (a loop's conditional call) a `Cmd.ifNz` with no command at zero and that call else;
  a `dispatch` a `Cmd.match_` whose arm `j` is the call of its `j`-th callee.

A `ret` ends the body; a `ret` in a branch and the atoms not listed fail the check. `Map.check`
also requires a reference function without calls; `Map.checkC` accepts calls.

**The map is inferred** (`infer`) by the same walk, unverified: a wrong map fails the check. A
hinted value is named where a command first reads it, after later values (a value a `ret` reads
first is not named, and the inferred map fails). A function's module computes the map at
elaboration (`LeanVM.Guest.Ref.Elab`) and the kernel checks it (`Map.check_sem_iff`); `Linked`
infers it in the kernel too, which suits small functions only (naming a value late rewrites the
entries after it).

**In pieces.** A body too large for one evaluation is checked in pieces (`Map.Pieces`), each in a
declaration of its own: each piece answers its commands exactly and leaves a given set of values
known for the next (`Map.segOk`); `Map.pieces_fwd_at` and `Map.pieces_sem_iff` are what the pieces
give, `Map.pieces_fwd_at` with the values listed owning their names (`ownersAt`), for statements
that read a hinted value at its value.
-/

namespace LeanVM.Guest.Ref

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## What the kernel evaluates fast -/

/-- The rest of a list from element `k`: one `tail` of the rest from `k - 1`, which the kernel has
evaluated already when the elements are read in order; by the recursor, which the kernel steps more
cheaply than a structural recursion's encoding. -/
def sfx {α : Type} (l : List α) (k : Nat) : List α :=
  Nat.rec (motive := fun _ => List α) l (fun _ r => r.tail) k

theorem sfx_eq_drop {α : Type} (l : List α) (k : Nat) : sfx l k = l.drop k := by
  induction k with
  | zero => rfl
  | succ k ih => show (sfx l k).tail = _; rw [ih, List.tail_drop]

/-- Numbers for names, by which the link check tells the names of two owners apart. Two names of
one number never both pass the check, so the numbers of a function's names are distinct. -/
class Coded (X : Type) where
  code : X → Nat

variable {X : Type} [DecidableEq X]

/-! ## Powers -/

omit [DecidableEq X] in
theorem Tm.powF_eval (ρ : X → E) (t : Tm X) :
    ∀ f k, 1 ≤ k → k ≤ f + 1 → (t.powF f k).eval ρ = t.eval ρ ^ k
  | 0, k, h1, h2 => by rw [show k = 1 by omega, pow_one]; rfl
  | f + 1, k, h1, h2 => by
    simp only [Tm.powF]
    split
    · rw [show k = 1 by omega, pow_one]
    · have ih := Tm.powF_eval ρ t f (k / 2) (by omega) (by omega)
      split
      · simp only [Tm.eval, ih]
        rw [← sq, ← pow_mul', ← pow_succ]
        congr 1
        omega
      · simp only [Tm.eval, ih]
        rw [← sq, ← pow_mul']
        congr 1
        omega

omit [DecidableEq X] in
theorem Tm.powC_eval (ρ : X → E) (t : Tm X) {k : Nat} (hk : 1 ≤ k) :
    (t.powC k).eval ρ = t.eval ρ ^ k :=
  Tm.powF_eval ρ t k k hk (by omega)

/-! ## Comparing terms -/

/-- Terms compared structurally, words limb by limb. -/
def Tm.eqbS : Tm X → Tm X → Bool
  | .v x, .v y => decide (x = y)
  | .const a, .const b => eEqb a b
  | .add a b, .add a' b' => a.eqbS a' && b.eqbS b'
  | .mul a b, .mul a' b' => a.eqbS a' && b.eqbS b'
  | _, _ => false

/-- `Tm.eqbS` by the recursors, the kernel's form: the first term by `Tm.rec`, the second cased by it. -/
noncomputable def Tm.eqb (a : Tm X) : Tm X → Bool :=
  Tm.rec (motive := fun _ => Tm X → Bool)
    (fun x b => Tm.rec (motive := fun _ => Bool) (fun y => decide (x = y)) (fun _ => false)
      (fun _ _ _ _ => false) (fun _ _ _ _ => false) b)
    (fun w b => Tm.rec (motive := fun _ => Bool) (fun _ => false) (fun w' => eEqb w w')
      (fun _ _ _ _ => false) (fun _ _ _ _ => false) b)
    (fun _ _ ia ib b => Tm.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => false)
      (fun b1 b2 _ _ => ia b1 && ib b2) (fun _ _ _ _ => false) b)
    (fun _ _ ia ib b => Tm.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => false)
      (fun _ _ _ _ => false) (fun b1 b2 _ _ => ia b1 && ib b2) b)
    a

/-- Compiled code compares by `Tm.eqbS`. -/
@[csimp] theorem Tm.eqb_eq_eqbS : @Tm.eqb = @Tm.eqbS := by
  funext X _ a b
  induction a generalizing b with
  | v x => cases b <;> rfl
  | const w => cases b <;> rfl
  | add a1 a2 ih1 ih2 =>
    cases b with
    | add b1 b2 => exact congrArg₂ (· && ·) (ih1 b1) (ih2 b2)
    | _ => rfl
  | mul a1 a2 ih1 ih2 =>
    cases b with
    | mul b1 b2 => exact congrArg₂ (· && ·) (ih1 b1) (ih2 b2)
    | _ => rfl

theorem Tm.eqbS_sound : ∀ {a b : Tm X}, a.eqbS b = true → a = b
  | .v _, .v _, h => by simpa [Tm.eqbS] using h
  | .const a, .const b, h => by
    rw [eEqb_sound (a := a) (b := b) (by simpa [Tm.eqbS] using h)]
  | .add _ _, .add _ _, h | .mul _ _, .mul _ _, h => by
    simp only [Tm.eqbS, Bool.and_eq_true] at h
    rw [Tm.eqbS_sound h.1, Tm.eqbS_sound h.2]
  | .v _, .const _, h | .v _, .add .., h | .v _, .mul .., h | .const _, .v _, h
  | .const _, .add .., h | .const _, .mul .., h | .add .., .v _, h | .add .., .const _, h
  | .add .., .mul .., h | .mul .., .v _, h | .mul .., .const _, h | .mul .., .add .., h => by
    simp [Tm.eqbS] at h

theorem Tm.eqb_sound {a b : Tm X} (h : a.eqb b = true) : a = b := by
  rw [Tm.eqb_eq_eqbS] at h
  exact Tm.eqbS_sound h

/-- Term lists compared term by term. -/
def Tm.eqbs : List (Tm X) → List (Tm X) → Bool
  | [], [] => true
  | a :: as, b :: bs => a.eqb b && Tm.eqbs as bs
  | _, _ => false

theorem Tm.eqbs_sound : ∀ {as bs : List (Tm X)}, Tm.eqbs as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [Tm.eqbs, Bool.and_eq_true] at h
    rw [Tm.eqb_sound h.1, Tm.eqbs_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Tm.eqbs] at h

/-! ## The check -/

/-- A link's data: the term of each core value, by index, and whether the value is the owner of
the name its term is (the value that stands for the name). The entries are in chunks: value `k`'s
is at `k % 256` in chunk `k / 256`, so that reading it walks its chunk only. -/
structure Map (X : Type) where
  ch : List (List (Tm X × Bool))

/-- The entries, in order. -/
def Map.ent (m : Map X) : List (Tm X × Bool) := m.ch.flatten

/-- The map of the given entries, in chunks of `256`. -/
def Map.ofList (l : List (Tm X × Bool)) : Map X :=
  ⟨(List.range ((l.length + 255) / 256)).map fun j => (l.drop (256 * j)).take 256⟩

/-- Chunk `q` of the entries. -/
def Map.chunk (m : Map X) (q : Nat) : List (Tm X × Bool) := (sfx m.ch q).headD []

/-- The entry of a core value. The chunk's number is evaluated first, so that the reads in a chunk
walk one term, which the kernel evaluates once. -/
def Map.e (m : Map X) (k : Nat) : Tm X × Bool :=
  Nat.rec (motive := fun _ => Tm X × Bool)
    ((sfx (m.chunk 0) (Nat.mod k 256)).headD (.const 0, false))
    (fun q _ => (sfx (m.chunk (Nat.succ q)) (Nat.mod k 256)).headD (.const 0, false))
    (Nat.div k 256)

omit [DecidableEq X] in
theorem Map.e_eq (m : Map X) (k : Nat) :
    m.e k = ((m.ch.getD (k / 256) [])[k % 256]?).getD (.const 0, false) := by
  have : m.e k = (sfx (m.chunk (Nat.div k 256)) (Nat.mod k 256)).headD (.const 0, false) := by
    unfold Map.e; cases Nat.div k 256 <;> rfl
  simp only [this, Map.chunk, sfx_eq_drop, List.headD_eq_head?_getD, List.head?_drop,
    List.getD_eq_getElem?_getD]
  rfl

/-- The term of a core value. -/
def Map.h (m : Map X) (d : V) : Tm X := (m.e d.idx).1

/-- The number of the name an entry owns. -/
def ownerCode [Coded X] : Tm X × Bool → Option Nat
  | (.v x, true) => some (Coded.code x)
  | _ => none

/-- No two entries own names of one number, `U` the bit set of the numbers before. -/
def distinct [Coded X] : List (Tm X × Bool) → Nat → Bool
  | [], _ => true
  | e :: l, U =>
      match ownerCode e with
      | some c => !U.testBit c && distinct l (U ||| 1 <<< c)
      | none => distinct l U

/-- `d` is a plain value, `.n d.idx` (`vEqb`, by the recursor and `Nat.beq`). -/
def isN (d : V) : Bool := List.rec (Nat.beq d.tag 0) (fun _ _ _ => false) d.path

theorem isN_eq (d : V) : isN d = vEqb d (.n d.idx) := by
  obtain ⟨p, t, i⟩ := d
  cases p
  · rw [Bool.eq_iff_iff]; simp [isN, vEqb]
  · simp [isN, vEqb]

/-- Bit `i` of `K` (`Nat.testBit`, by the native operations). -/
def bitK (K i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight K i) 1) 1

theorem bitK_eq (K i : Nat) : bitK K i = K.testBit i := by
  rw [bitK, Nat.testBit]
  show Nat.beq (K >>> i &&& 1) 1 = (1 &&& K >>> i != 0)
  generalize K >>> i = x
  rw [Nat.land_comm 1 x, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · simp [h]; rfl
  · simp [h]

/-- `Bool.rec`, the kernel's cheapest branch, as an `if`. -/
theorem brec_if {α : Type} (b : Bool) (x : Option α) : Bool.rec none x b = if b then x else none := by
  cases b <;> rfl

theorem brec_and {α : Type} (b c : Bool) (x : Option α) :
    Bool.rec none (Bool.rec none x c) b = if b && c then x else none := by
  cases b <;> cases c <;> rfl

/-- Read `d`: it is known already (bit `d.idx` of `K`), or the owner of the name its term is. -/
def Map.use (m : Map X) (K : Nat) (d : V) : Option Nat :=
  Bool.rec none
    (Bool.rec
      (match m.e d.idx with
        | (.v _, true) => some (Nat.lor K (Nat.shiftLeft 1 d.idx))
        | _ => none)
      (some K) (bitK K d.idx))
    (isN d)

omit [DecidableEq X] in
theorem Map.use_def (m : Map X) (K : Nat) (d : V) : m.use K d =
    if vEqb d (.n d.idx) then
      if K.testBit d.idx then some K
      else match m.e d.idx with
        | (.v _, true) => some (K ||| 1 <<< d.idx)
        | _ => none
    else none := by
  rw [Map.use, isN_eq, bitK_eq]
  cases vEqb d (.n d.idx) <;> cases K.testBit d.idx <;> rfl

/-- Read each of `ds`. -/
def Map.uses (m : Map X) (K : Nat) : List V → Option Nat
  | [] => some K
  | d :: ds => (m.use K d).bind fun K => m.uses K ds

/-- Define `d` as `t`: its term is `t`. -/
def Map.define (m : Map X) (K : Nat) (d : V) (t : Tm X) : Option Nat :=
  Bool.rec none (Bool.rec none (some (Nat.lor K (Nat.shiftLeft 1 d.idx))) ((m.h d).eqb t)) (isN d)

theorem Map.define_def (m : Map X) (K : Nat) (d : V) (t : Tm X) : m.define K d t =
    if vEqb d (.n d.idx) && (m.h d).eqb t then some (K ||| 1 <<< d.idx) else none := by
  rw [Map.define, isN_eq]
  cases vEqb d (.n d.idx) <;> cases (m.h d).eqb t <;> rfl

/-- What a `keccak` of 64 bytes reads after its four message cells: the padding's `0x01`, zeros,
and the last rate byte's `0x80` (`hash2Msgs`). -/
def pad64 : List (Tm X) :=
  [.const (word 1 0), .const (word 0 0), .const (word 0 0), .const (word 0 0),
    .const (word 9223372036854775808 0)]

/-- Define `d` as `t`; or, `d` known or an owner, answer the command `a == t'` with `a` its term
and `t'` the term `t`. -/
def Map.assign (m : Map X) (K : Nat) (d : V) (t : Tm X) (rs : List (Cmd X)) :
    Option (Nat × List (Cmd X)) :=
  match m.define K d t, rs with
  | some K, rs => some (K, rs)
  | none, .eq a t' :: rs => (m.use K d).bind fun K =>
      Bool.rec none (Bool.rec none (some (K, rs)) (t.eqb t')) ((m.h d).eqb a)
  | none, _ => none

theorem Map.assign_def (m : Map X) (K : Nat) (d : V) (t : Tm X) (rs : List (Cmd X)) :
    m.assign K d t rs = match m.define K d t, rs with
      | some K, rs => some (K, rs)
      | none, .eq a t' :: rs => (m.use K d).bind fun K =>
          if (m.h d).eqb a && t.eqb t' then some (K, rs) else none
      | none, _ => none := by
  simp only [Map.assign, brec_and]

/-- Answer a command reading the values `ds` whose terms are `ts`: read each, compare its term. -/
def Map.answerS (m : Map X) (K : Nat) :
    List V → List (Tm X) → List (Cmd X) → Option (Nat × List (Cmd X))
  | [], [], rs => some (K, rs)
  | d :: ds, t :: ts, rs =>
      (m.use K d).bind fun K => Bool.rec none (m.answerS K ds ts rs) ((m.h d).eqb t)
  | _, _, _ => none

/-- `Map.answerS` by the recursors, the kernel's form: the values by `List.rec`, the terms cased by
it, each read by `Option.rec`. -/
noncomputable def Map.answer (m : Map X) (K : Nat) (ds : List V) (ts : List (Tm X))
    (rs : List (Cmd X)) : Option (Nat × List (Cmd X)) :=
  List.rec (motive := fun _ => Nat → List (Tm X) → Option (Nat × List (Cmd X)))
    (fun K ts => List.rec (motive := fun _ => Option (Nat × List (Cmd X))) (some (K, rs))
      (fun _ _ _ => none) ts)
    (fun d _ ih K ts => List.rec (motive := fun _ => Option (Nat × List (Cmd X))) none
      (fun t ts' _ => Option.rec (motive := fun _ => Option (Nat × List (Cmd X))) none
        (fun K => Bool.rec none (ih K ts') ((m.h d).eqb t)) (m.use K d)) ts)
    ds K ts

/-- Compiled code answers by `Map.answerS`. -/
@[csimp] theorem Map.answer_eq_answerS : @Map.answer = @Map.answerS := by
  funext X _ m K ds ts rs
  induction ds generalizing K ts with
  | nil => cases ts <;> rfl
  | cons d ds ih =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      show Option.rec (motive := fun _ => Option (Nat × List (Cmd X))) none
          (fun K => Bool.rec none (m.answer K ds ts rs) ((m.h d).eqb t)) (m.use K d) = _
      simp only [Map.answerS, ih]
      cases m.use K d <;> rfl

theorem Map.answer_nil (m : Map X) (K : Nat) (rs : List (Cmd X)) : m.answer K [] [] rs = some (K, rs) :=
  rfl

theorem Map.answer_cons (m : Map X) (K : Nat) (d : V) (ds : List V) (t : Tm X) (ts : List (Tm X))
    (rs : List (Cmd X)) : m.answer K (d :: ds) (t :: ts) rs =
      (m.use K d).bind fun K => if (m.h d).eqb t then m.answer K ds ts rs else none := by
  show Option.rec (motive := fun _ => Option (Nat × List (Cmd X))) none
      (fun K => Bool.rec none (m.answer K ds ts rs) ((m.h d).eqb t)) (m.use K d) = _
  cases m.use K d <;> simp only [Option.bind, brec_if]

theorem Map.answer_mismatch (m : Map X) (K : Nat) (rs : List (Cmd X)) :
    (∀ d ds, m.answer K (d :: ds) [] rs = none) ∧ ∀ t ts, m.answer K [] (t :: ts) rs = none :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- An atom against the commands left: the known values after it and the commands after it. -/
def Map.atom (m : Map X) (K : Nat) : Atom → List (Cmd X) → Option (Nat × List (Cmd X))
  | .const d c, rs => m.assign K d (.const c) rs
  | .copy d s, rs => (m.use K s).bind fun K => m.assign K d (m.h s) rs
  | .add d a b, rs => (m.use K a).bind fun K => (m.use K b).bind fun K =>
      m.assign K d (.add (m.h a) (m.h b)) rs
  | .mul d a b, rs => (m.use K a).bind fun K => (m.use K b).bind fun K =>
      m.assign K d (.mul (m.h a) (m.h b)) rs
  | .load d p off, .load td tp off' :: rs =>
      if off == off' then m.answer K [p, d] [tp, td] rs else none
  | .touch t p, .load td tp off :: rs => if off == 0 then m.answer K [p, t] [tp, td] rs else none
  | .keccak msgs _ [o0, o1] imm flags, .hash2 l0 l1 r0 r1 t0 t1 :: rs =>
      if imm == 0 && flags == hash2Flags then
        m.answer K (msgs ++ [o0, o1]) ([l0, l1, r0, r1] ++ pad64 ++ [t0, t1]) rs
      else none
  | .keccak msgs tok outs imm flags, .keccak tmsgs ttok touts imm' flags' :: rs =>
      if msgs.length == tmsgs.length && imm == imm' && flags == flags' then
        m.answer K (msgs ++ tok :: outs) (tmsgs ++ ttok :: touts) rs
      else none
  | .assertEq a b, .eq ta tb :: rs => m.answer K [a, b] [ta, tb] rs
  | .rangeCheck x y t1 t2 k, .range tx ty tt1 tt2 tk :: rs =>
      m.answer K [x, y, t1, t2, k] [tx, ty, tt1, tt2, tk] rs
  | .assertInK a b, .inK ta tb :: rs => m.answer K [a, b] [ta, tb] rs
  | .hint _, rs => some (K, rs)
  | _, _ => none

/-- `Map.atom` of a `KECCAK`, dispatched on its command. -/
def Map.keccakK (m : Map X) (K : Nat) (msgs : List V) (tok : V) (outs : List V) (imm : Nat)
    (flags : KeccakFlags) : List (Cmd X) → Option (Nat × List (Cmd X))
  | .hash2 l0 l1 r0 r1 t0 t1 :: rs => match outs with
    | [o0, o1] =>
        if imm == 0 && flags == hash2Flags then
          m.answer K (appR msgs [o0, o1]) (appR [l0, l1, r0, r1] (appR pad64 [t0, t1])) rs
        else none
    | _ => none
  | .keccak tmsgs ttok touts imm' flags' :: rs =>
      if Nat.beq msgs.length tmsgs.length && imm == imm' && flags == flags' then
        m.answer K (appR msgs (tok :: outs)) (appR tmsgs (ttok :: touts)) rs
      else none
  | _ => none

/-- `Map.atom`, dispatched on the atom once and then on the command: the kernel's form, which
`Map.stmt` evaluates (`Map.atomK_eq`). -/
def Map.atomK (m : Map X) (K : Nat) (a : Atom) (rs : List (Cmd X)) : Option (Nat × List (Cmd X)) :=
  match a with
  | .const d c => m.assign K d (.const c) rs
  | .copy d s => (m.use K s).bind fun K => m.assign K d (m.h s) rs
  | .add d a b => (m.use K a).bind fun K => (m.use K b).bind fun K =>
      m.assign K d (.add (m.h a) (m.h b)) rs
  | .mul d a b => (m.use K a).bind fun K => (m.use K b).bind fun K =>
      m.assign K d (.mul (m.h a) (m.h b)) rs
  | .load d p off => match rs with
    | .load td tp off' :: rs => if off == off' then m.answer K [p, d] [tp, td] rs else none
    | _ => none
  | .touch t p => match rs with
    | .load td tp off :: rs => if off == 0 then m.answer K [p, t] [tp, td] rs else none
    | _ => none
  | .keccak msgs tok outs imm flags => m.keccakK K msgs tok outs imm flags rs
  | .assertEq a b => match rs with
    | .eq ta tb :: rs => m.answer K [a, b] [ta, tb] rs
    | _ => none
  | .rangeCheck x y t1 t2 k => match rs with
    | .range tx ty tt1 tt2 tk :: rs => m.answer K [x, y, t1, t2, k] [tx, ty, tt1, tt2, tk] rs
    | _ => none
  | .assertInK a b => match rs with
    | .inK ta tb :: rs => m.answer K [a, b] [ta, tb] rs
    | _ => none
  | .hint _ => some (K, rs)
  | _ => none

theorem Map.atomK_eq (m : Map X) (K : Nat) (a : Atom) (rs : List (Cmd X)) :
    m.atomK K a rs = m.atom K a rs := by
  cases a with
  | keccak msgs tok outs imm flags =>
    rcases rs with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, rs⟩ <;>
      rcases outs with _ | ⟨o0, _ | ⟨o1, _ | _⟩⟩ <;>
      first
      | rfl
      | (simp only [Map.atomK, Map.keccakK, Map.atom, appR_eq, List.append_assoc]; rfl)
      | simp only [Map.atomK, Map.keccakK, Map.atom, appR_eq, List.append_assoc, List.cons_append]
  | _ => rcases rs with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, rs⟩ <;> rfl

/-- A branch on `c` against the commands left, given the check of each of its blocks: they answer
a `Cmd.ifNz`'s blocks, exactly. -/
def Map.branch (m : Map X) (K : Nat) (c : V) (rs : List (Cmd X))
    (zero nonzero : Nat → List (Cmd X) → Option (Nat × List (Cmd X))) :
    Option (Nat × List (Cmd X)) :=
  match rs with
  | .ifNz tc rz rn :: rs => (m.use K c).bind fun K =>
      if (m.h c).eqb tc then
        match zero K rz, nonzero K rn with
        | some (_, []), some (_, []) => some (K, rs)
        | _, _ => none
      else none
  | _ => none

/-- A call of `f` against the commands left: a `Cmd.call` of `f` on its terms. -/
def Map.callK (m : Map X) (K : Nat) (f : FnId) (args rets : List V) :
    List (Cmd X) → Option (Nat × List (Cmd X))
  | .call f' _ targs trets :: rs =>
      if Nat.beq f f' && Nat.beq args.length targs.length then
        m.answer K (appR args rets) (appR targs trets) rs
      else none
  | _ => none

/-- A call of `f` at `c ≠ 0` against the commands left: a `Cmd.ifNz` on `c`'s term, no command at
zero, the call of `f` else. -/
def Map.callIfK (m : Map X) (K : Nat) (c : V) (f : FnId) (args : List V) :
    List (Cmd X) → Option (Nat × List (Cmd X))
  | .ifNz tc [] [.call f' _ targs []] :: rs => (m.use K c).bind fun K =>
      if (m.h c).eqb tc && Nat.beq f f' then m.answer K args targs rs else none
  | _ => none

/-- A `dispatch`'s callees against a `match`'s arms: arm `j` is the call of the `j`-th callee,
answered from the values known before the `match`. -/
def Map.dispArms (m : Map X) (K : Nat) (args rets : List V) :
    List FnId → List (List (Cmd X)) → Bool
  | [], [] => true
  | f :: fs, [.call f' _ targs trets] :: as =>
      Nat.beq f f' && Nat.beq args.length targs.length &&
        (m.answer K (appR args rets) (appR targs trets) []).isSome && Map.dispArms m K args rets fs as
  | _, _ => false

mutual
/-- A statement against the commands left. -/
def Map.stmt (m : Map X) (K : Nat) : Stmt → List (Cmd X) → Option (Nat × List (Cmd X))
  | .atom a, rs => m.atomK K a rs
  | .ite c z n, rs =>
      m.branch K c rs (fun K rz => Map.stmts m K z rz) (fun K rn => Map.stmts m K n rn)
  | .match_ x arms, .match_ tc rarms :: rs => (m.use K x).bind fun K =>
      if (m.h x).eqb tc && Map.arms m K arms rarms then some (K, rs) else none
  | .call f args rets, rs => m.callK K f args rets rs
  | .callIf c f args, rs => m.callIfK K c f args rs
  | .dispatch x fs args rets, .match_ tc rarms :: rs => (m.use K x).bind fun K =>
      if (m.h x).eqb tc && m.dispArms K args rets fs rarms then some (K, rs) else none
  | .match_ .., _ | .dispatch .., _ | .ret _, _ => none

/-- A block against the commands left. -/
def Map.stmts (m : Map X) (K : Nat) : List Stmt → List (Cmd X) → Option (Nat × List (Cmd X))
  | [], rs => some (K, rs)
  | s :: ss, rs => (Map.stmt m K s rs).bind fun p => Map.stmts m p.1 ss p.2

/-- A `match`'s arms against the commands' arms: each block answers its commands exactly, from
the values known before the `match`. -/
def Map.arms (m : Map X) (K : Nat) : List (List Stmt) → List (List (Cmd X)) → Bool
  | [], [] => true
  | a :: as, r :: rs =>
      (match Map.stmts m K a r with
        | some (_, []) => true
        | _ => false) && Map.arms m K as rs
  | _, _ => false
end

/-- A `ret` of the returned terms, no command left. -/
def Map.last (m : Map X) (K : Nat) (s : Stmt) (rs : List (Cmd X)) (rets : List (Tm X)) : Bool :=
  match s, rs with
  | .ret vs, [] => (m.uses K vs).isSome && Tm.eqbs (vs.map m.h) rets
  | _, _ => false

/-- A body against all the commands and the returned terms: it ends in a `ret`. -/
def Map.body (m : Map X) (K : Nat) : List Stmt → List (Cmd X) → List (Tm X) → Bool
  | [], _, _ => false
  | s :: ss, rs, rets =>
      m.last K s rs rets ||
        match m.stmt K s rs with
        | some p => Map.body m p.1 ss p.2 rets
        | none => false

/-- The check of a core function against a reference function, calls included. -/
def Map.checkC [Coded X] (m : Map X) (f : Fn) (r : Func X) : Bool :=
  distinct m.ent 0 &&
  match m.uses 0 f.params with
  | some K => Tm.eqbs (f.params.map m.h) (r.params.map .v) && m.body K f.body r.body r.rets
  | none => false

/-- The check of a core function against a reference function without calls. -/
def Map.check [Coded X] (m : Map X) (f : Fn) (r : Func X) : Bool :=
  Cmd.noCalls r.body && m.checkC f r

/-! ## Inferring the map -/

/-- The map being inferred: the entries of the values below `n`, last first (`none` for a value
given none yet: a hint is named where it is first read, after later values), and the bit set of
the numbers of the names owned. The core values are numbered in order of first occurrence
(`Fn.renumber`), so an entry is mostly given to the next value, by a `cons`. The kernel evaluates
lazily: each step matches on the state, so that no chain of pending updates builds up. -/
structure Acc (X : Type) where
  rev : List (Option (Tm X × Bool))
  n : Nat
  used : Nat

/-- The entry of a core value so far. -/
def Acc.entry (a : Acc X) (k : Nat) : Option (Tm X × Bool) :=
  bif k.blt a.n then a.rev.getD (a.n - 1 - k) none else none

/-- The term of a core value so far. -/
def Acc.h (a : Acc X) (d : V) : Tm X := ((a.entry d.idx).map Prod.fst).getD (.const 0)

/-- Give `d` the entry `e` unless it has one, `used` the names owned after. -/
def Acc.give (a : Acc X) (d : V) (e : Tm X × Bool) (used : Nat) : Acc X :=
  match a with
  | ⟨rev, n, u⟩ =>
      bif d.idx.blt n then
        bif (rev.getD (n - 1 - d.idx) none).isSome then ⟨rev, n, u⟩
        else ⟨rev.set (n - 1 - d.idx) (some e), n, used⟩
      else ⟨some e :: (List.replicate (d.idx - n) none ++ rev), d.idx + 1, used⟩

/-- Give `d` the term `t`, unless it has one, as the owner of the name `t` is, unless it has
one. -/
def Acc.name [Coded X] (a : Acc X) (d : V) (t : Tm X) : Acc X :=
  match t with
  | .v x => bif a.used.testBit (Coded.code x) then a.give d (t, false) a.used
      else a.give d (t, true) (a.used ||| 1 <<< Coded.code x)
  | _ => a.give d (t, false) a.used

/-- Name each of `ds` by the term in its place. -/
def Acc.names [Coded X] (a : Acc X) : List V → List (Tm X) → Acc X
  | d :: ds, t :: ts =>
      match a.name d t with
      | ⟨rev, n, used⟩ => Acc.names ⟨rev, n, used⟩ ds ts
  | _, _ => a

/-- Define `d` as `t`, or, before the command `x == t` with `x` not owned yet, make it the owner of
`x`; `d` seen already, answer the command `_ == t'` unless `t` is its term. -/
def Acc.assign [Coded X] (a : Acc X) (d : V) (t : Tm X) (rs : List (Cmd X)) :
    Acc X × List (Cmd X) :=
  bif d.idx.blt a.n then
    match rs with
    | .eq _ _ :: rs' => bif (a.h d).eqb t then (a, rs) else (a, rs')
    | rs => (a, rs)
  else
    match rs with
    | .eq (.v x) t' :: rs' =>
        bif t'.eqb t && !a.used.testBit (Coded.code x) then
          (a.give d (.v x, true) (a.used ||| 1 <<< Coded.code x), rs')
        else (a.give d (t, false) a.used, rs)
    | rs => (a.give d (t, false) a.used, rs)

/-- The terms an atom gives. -/
def Acc.atom [Coded X] (a : Acc X) : Atom → List (Cmd X) → Acc X × List (Cmd X)
  | .const d c, rs => a.assign d (.const c) rs
  | .copy d s, rs => a.assign d (a.h s) rs
  | .add d x y, rs => a.assign d (.add (a.h x) (a.h y)) rs
  | .mul d x y, rs => a.assign d (.mul (a.h x) (a.h y)) rs
  | .load d _ _, .load td _ _ :: rs => (a.name d td, rs)
  | .touch t p, .load td tp _ :: rs => ((a.name t td).name p tp, rs)
  | .keccak _ _ [o0, o1] _ _, .hash2 _ _ _ _ t0 t1 :: rs => ((a.name o0 t0).name o1 t1, rs)
  | .keccak msgs tok outs _ _, .keccak tmsgs ttok touts _ _ :: rs =>
      (((a.names msgs tmsgs).name tok ttok).names outs touts, rs)
  | .assertEq x y, .eq tx ty :: rs => (a.names [x, y] [tx, ty], rs)
  | .rangeCheck x y t1 t2 k, .range tx ty tt1 tt2 tk :: rs =>
      (a.names [x, y, t1, t2, k] [tx, ty, tt1, tt2, tk], rs)
  | .assertInK x y, .inK tx ty :: rs => (a.names [x, y] [tx, ty], rs)
  | _, rs => (a, rs)

mutual
/-- The terms a statement gives. -/
def Acc.stmt [Coded X] (a : Acc X) : Stmt → List (Cmd X) → Acc X × List (Cmd X)
  | .atom x, rs => a.atom x rs
  | .ite _ z n, .ifNz _ rz rn :: rs => ((Acc.stmts (Acc.stmts a z rz).1 n rn).1, rs)
  | .match_ _ arms, .match_ _ rarms :: rs => (Acc.arms a arms rarms, rs)
  | .call _ args rets, .call _ _ targs trets :: rs => (a.names (args ++ rets) (targs ++ trets), rs)
  | .callIf _ _ args, .ifNz _ _ [.call _ _ targs _] :: rs => (a.names args targs, rs)
  | .dispatch _ _ args rets, .match_ _ ([.call _ _ targs trets] :: _) :: rs =>
      (a.names (args ++ rets) (targs ++ trets), rs)
  | _, rs => (a, rs)

/-- The terms a block gives. -/
def Acc.stmts [Coded X] (a : Acc X) : List Stmt → List (Cmd X) → Acc X × List (Cmd X)
  | [], rs => (a, rs)
  | s :: ss, rs =>
      match Acc.stmt a s rs with
      | (⟨rev, n, used⟩, rs) => Acc.stmts ⟨rev, n, used⟩ ss rs

/-- The terms a `match`'s arms give, in order. -/
def Acc.arms [Coded X] (a : Acc X) : List (List Stmt) → List (List (Cmd X)) → Acc X
  | b :: bs, r :: rs =>
      match (Acc.stmts a b r).1 with
      | ⟨rev, n, used⟩ => Acc.arms ⟨rev, n, used⟩ bs rs
  | _, _ => a
end

/-- The map of a core function and a reference function that agree, inferred by the walk of the
check. -/
def infer [Coded X] (f : Fn) (r : Func X) : Map X :=
  match ((⟨[], 0, 0⟩ : Acc X).names f.params (r.params.map .v)).stmts f.body r.body with
  | (⟨rev, _, _⟩, _) => Map.ofList (rev.reverse.map (·.getD (.const 0, false)))

/-- The core function `f` is the reference function `r`, as the kernel evaluates it. -/
def Linked [Coded X] (f : Fn) (r : Func X) : Bool := (infer f r).check f r

/-- The core function `f` is the reference function `r`, calls included, as the kernel evaluates
it. -/
def LinkedC [Coded X] (f : Fn) (r : Func X) : Bool := (infer f r).checkC f r

/-! ## One `KECCAK` of 64 bytes -/

/-- **A `KECCAK` of four cells and the 64-byte padding, into two cells**, is `Cmd.hash2`'s
relation. -/
theorem keccak_pair_iff {rd : Reader} {σ : Val} {msgs : List V} {tok o0 o1 : V} {a0 a1 b0 b1 : E}
    (hmsgs : msgs.map σ = hash2Msgs a0 a1 b0 b1) :
    (Atom.keccak msgs tok [o0, o1] 0 hash2Flags).Holds rd σ ↔
      ∃ t, KeccakWords rd (hash2Msgs a0 a1 b0 b1) t [σ o0, σ o1] 0 hash2Flags := by
  constructor
  · rintro ⟨-, -, hf | ⟨p, hp, hK⟩⟩
    · exact ⟨σ tok, by simp [hash2Msgs], by simp, Or.inl hf⟩
    refine ⟨σ tok, by simp [hash2Msgs], by simp, Or.inr ⟨p, hp, ?_⟩⟩
    rw [← hmsgs]
    exact hK
  · have hl := congrArg List.length hmsgs
    simp only [List.length_map, hash2Msgs, List.length_cons, List.length_nil] at hl
    rintro ⟨t, -, -, hf | ⟨p, hp, h1, -, h3⟩⟩
    · exact ⟨hl, by simp, Or.inl hf⟩
    refine ⟨hl, by simp, Or.inr ⟨p, hp, ?_⟩⟩
    rw [hmsgs]
    exact ⟨h1, fun h ↦ by simp [hash2Flags, KeccakFlagBits.linked] at h, h3⟩

/-! ## Soundness -/

variable {C : CallRel} {rd : Reader}

omit [DecidableEq X] in
mutual
/-- A command's relation, a call's under the call relation `C`: `Cmd.Sat` but a call of `f` holds
when `C f` does. -/
def Cmd.SatC (C : CallRel) (rd : Reader) (ρ : X → E) : Cmd X → Prop
  | .load d p off => LoadHolds rd (p.eval ρ) off (d.eval ρ)
  | .hash2 l0 l1 r0 r1 o0 o1 => ∃ tok, KeccakWords rd
      (hash2Msgs (l0.eval ρ) (l1.eval ρ) (r0.eval ρ) (r1.eval ρ)) tok [o0.eval ρ, o1.eval ρ] 0
      hash2Flags
  | .ifNz c z n =>
      IsInK (c.eval ρ) ∧ (c.eval ρ = 0 → Cmd.SatListC C rd ρ z) ∧
        (c.eval ρ ≠ 0 → Cmd.SatListC C rd ρ n)
  | .eq a b => a.eval ρ = b.eval ρ
  | .range x y t1 t2 k => LoadHolds rd (x.eval ρ) 0 (t1.eval ρ) ∧ k.eval ρ = x.eval ρ * y.eval ρ ∧
      LoadHolds rd (y.eval ρ) 0 (t2.eval ρ)
  | .keccak msgs tok outs imm flags =>
      KeccakWords rd (msgs.map (Tm.eval ρ)) (tok.eval ρ) (outs.map (Tm.eval ρ)) imm flags
  | .inK a b => IsInK (a.eval ρ) ∧ IsInK (b.eval ρ)
  | .match_ c arms => Cmd.SatArmsC C rd ρ (c.eval ρ) 0 arms
  | .call f _ args rets => C f (args.map (Tm.eval ρ)) (rets.map (Tm.eval ρ))

/-- Every command of a block holds, calls under `C`. -/
def Cmd.SatListC (C : CallRel) (rd : Reader) (ρ : X → E) : List (Cmd X) → Prop
  | [] => True
  | c :: cs => Cmd.SatC C rd ρ c ∧ Cmd.SatListC C rd ρ cs

/-- Arm `j + i` holds at `w = g^(j + i)`, calls under `C`, for some arm `i` of the list. -/
def Cmd.SatArmsC (C : CallRel) (rd : Reader) (ρ : X → E) (w : E) :
    Nat → List (List (Cmd X)) → Prop
  | _, [] => False
  | j, a :: as => (w = ofK (addressOfIndex j) ∧ Cmd.SatListC C rd ρ a) ∨ Cmd.SatArmsC C rd ρ w (j + 1) as
end

omit [DecidableEq X] in
theorem Cmd.satListC_nil {ρ : X → E} : Cmd.SatListC C rd ρ [] := trivial

omit [DecidableEq X] in
theorem Cmd.satListC_cons {ρ : X → E} {c : Cmd X} {cs : List (Cmd X)} :
    Cmd.SatListC C rd ρ (c :: cs) ↔ c.SatC C rd ρ ∧ Cmd.SatListC C rd ρ cs := Iff.rfl

omit [DecidableEq X] in
theorem Cmd.satListC_append {ρ : X → E} (as bs : List (Cmd X)) :
    Cmd.SatListC C rd ρ (as ++ bs) ↔ Cmd.SatListC C rd ρ as ∧ Cmd.SatListC C rd ρ bs := by
  induction as <;> simp [Cmd.SatListC, *, and_assoc]

omit [DecidableEq X] in
/-- **A `match`, calls under `C`**: some arm `i` is taken, at `w = g^(j + i)`. -/
theorem Cmd.satArmsC_iff_exists {ρ : X → E} {w : E} : ∀ (j : Nat) (arms : List (List (Cmd X))),
    Cmd.SatArmsC C rd ρ w j arms ↔
      ∃ i, ∃ h : i < arms.length, w = ofK (addressOfIndex (j + i)) ∧ Cmd.SatListC C rd ρ arms[i]
  | j, [] => by simp [Cmd.SatArmsC]
  | j, a :: as => by
    rw [Cmd.SatArmsC, Cmd.satArmsC_iff_exists (j + 1) as]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨0, by simp, by simpa using h⟩
      · exact ⟨i + 1, by simpa using hi, by simpa [Nat.add_assoc, Nat.add_comm 1] using h⟩
    · rintro ⟨_ | i, hi, h⟩
      · exact .inl (by simpa using h)
      · exact .inr ⟨i, by simpa using hi, by simpa [Nat.add_assoc, Nat.add_comm 1] using h⟩

omit [DecidableEq X] in
mutual
theorem Cmd.satC_iff {ρ : X → E} : ∀ c : Cmd X, c.CallOk C rd → (c.SatC C rd ρ ↔ c.Sat rd ρ)
  | .call _ _ _ _, h => h _ _
  | .ifNz _ z n, h => by
    rw [Cmd.SatC, Cmd.Sat, Cmd.satListC_iff z h.1, Cmd.satListC_iff n h.2]
  | .match_ _ arms, h => by
    rw [Cmd.SatC, Cmd.Sat]
    exact Cmd.satArmsC_iff arms _ _ h
  | .load .., _ | .hash2 .., _ | .eq .., _ | .range .., _ | .keccak .., _
  | .inK .., _ => by
    rw [Cmd.SatC, Cmd.Sat]

/-- **A block's relation, calls under `C`, is its own** when its calls name their callees'
relations under `C`. -/
theorem Cmd.satListC_iff {ρ : X → E} :
    ∀ cs : List (Cmd X), Cmd.CallsOk C rd cs → (Cmd.SatListC C rd ρ cs ↔ Cmd.SatList rd ρ cs)
  | [], _ => Iff.rfl
  | c :: cs, h => by
    rw [Cmd.SatListC, Cmd.SatList, Cmd.satC_iff c h.1, Cmd.satListC_iff cs h.2]

theorem Cmd.satArmsC_iff {ρ : X → E} : ∀ (arms : List (List (Cmd X))) (j : Nat) (w : E),
    Cmd.CallsOkArms C rd arms → (Cmd.SatArmsC C rd ρ w j arms ↔ Cmd.SatArms rd ρ w j arms)
  | [], _, _, _ => Iff.rfl
  | a :: as, j, w, h => by
    rw [Cmd.SatArmsC, Cmd.SatArms, Cmd.satListC_iff a h.1, Cmd.satArmsC_iff as (j + 1) w h.2]
end

variable (m : Map X)

/-- Whether an entry owns the name `x`. -/
def ownsName (x : X) : Tm X × Bool → Bool
  | (.v y, true) => decide (y = x)
  | _ => false

theorem ownsName_iff {x : X} {e : Tm X × Bool} : ownsName x e = true ↔ e = (.v x, true) := by
  obtain ⟨t, b⟩ := e
  cases t <;> cases b <;> simp [ownsName]

/-- The first core value that owns the name `x`, among those `Map.e` reads. -/
def Map.owner (x : X) : Option Nat :=
  (List.range (256 * m.ch.length)).find? fun k => ownsName x (m.e k)

/-- The names' words, from the core values': a name takes its owner's. -/
def Map.rho (σ : Val) (x : X) : E :=
  match m.owner x with
  | some k => σ (.n k)
  | none => 0

/-- The core values' words, from the names': a value takes its term's. -/
def Map.sig (ρ : X → E) : Val := fun d => (m.h d).eval ρ

/-- Every known value's word is its term's, and every name's word its owner's. -/
def Map.Known (σ : Val) (K : Nat) : Prop :=
  (∀ k x, m.e k = (.v x, true) → m.rho σ x = σ (.n k)) ∧
    ∀ k, K.testBit k = true → σ (.n k) = (m.h (.n k)).eval (m.rho σ)

theorem testBit_set {K i k : Nat} (h : (K ||| 1 <<< i).testBit k = true) :
    K.testBit k = true ∨ k = i := by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow] at h
  exact h.imp id fun h => (of_decide_eq_true h).symm

variable {m}

omit [DecidableEq X] in
/-- Entries that own names of distinct numbers own distinct names. -/
theorem distinct_spec [Coded X] : ∀ (l : List (Tm X × Bool)) (U : Nat), distinct l U = true →
    (∀ (i c : Nat), l[i]?.bind ownerCode = some c → U.testBit c = false) ∧
      ∀ (i j c : Nat), l[i]?.bind ownerCode = some c → l[j]?.bind ownerCode = some c → i = j
  | [], _, _ => by simp
  | e :: l, U, h => by
    unfold distinct at h
    split at h
    · rename_i c0 hc
      rw [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨ha, hb⟩ := distinct_spec l _ h.2
      have hU : ∀ c, (U ||| 1 <<< c0).testBit c = false → U.testBit c = false ∧ c ≠ c0 := by
        intro c hc'
        rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.one_shiftLeft, Nat.testBit_two_pow] at hc'
        exact ⟨hc'.1, fun e => by simp [e] at hc'⟩
      refine ⟨fun i c hi => ?_, fun i j c hi hj => ?_⟩ <;>
        rcases i with _ | i <;> try rcases j with _ | j
      · simp only [List.getElem?_cons_zero, Option.bind_some, hc, Option.some.injEq] at hi
        exact hi ▸ h.1
      · exact (hU c (ha i c hi)).1
      · rfl
      · simp only [List.getElem?_cons_zero, Option.bind_some, hc, Option.some.injEq] at hi
        exact absurd hi.symm (hU _ (ha _ _ hj)).2
      · simp only [List.getElem?_cons_zero, Option.bind_some, hc, Option.some.injEq] at hj
        exact absurd hj.symm (hU _ (ha _ _ hi)).2
      · rw [hb _ _ c hi hj]
    · rename_i hc
      obtain ⟨ha, hb⟩ := distinct_spec l U h
      refine ⟨fun i c hi => ?_, fun i j c hi hj => ?_⟩
      · rcases i with _ | i
        exacts [by simp [hc] at hi, ha i c hi]
      · rcases i with _ | i <;> rcases j with _ | j
        exacts [rfl, absurd hi (by simp [hc]), absurd hj (by simp [hc]), by rw [hb _ _ c hi hj]]

/-- The lengths of the first `a` chunks. -/
private def chunkStart {α : Type} (ch : List (List α)) (a : Nat) : Nat :=
  ((ch.take a).map List.length).sum

private theorem chunkStart_succ {α : Type} (ch : List (List α)) (a : Nat) :
    chunkStart ch (a + 1) = chunkStart ch a + (ch.getD a []).length := by
  rw [chunkStart, chunkStart, List.take_add_one, List.map_append, List.sum_append,
    List.getD_eq_getElem?_getD]
  cases ch[a]? <;> simp

private theorem chunkStart_mono {α : Type} (ch : List (List α)) {a a' : Nat} (h : a ≤ a') :
    chunkStart ch a ≤ chunkStart ch a' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [chunkStart_succ]; omega

private theorem getElem?_flatten_at {α : Type} : ∀ (ch : List (List α)) (a b : Nat),
    b < (ch.getD a []).length → ch.flatten[chunkStart ch a + b]? = (ch.getD a [])[b]?
  | [], _, _, h => by simp at h
  | c :: cs, 0, b, h => by
    simp only [List.getD_cons_zero] at h
    simp [chunkStart, List.getElem?_append_left h]
  | c :: cs, a + 1, b, h => by
    simp only [List.getD_cons_succ] at h
    simp only [chunkStart, List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons,
      List.getD_cons_succ, Nat.add_assoc]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact getElem?_flatten_at cs a b h

private theorem chunk_pos_inj {α : Type} (ch : List (List α)) {a b a' b' : Nat}
    (hb : b < (ch.getD a []).length) (hb' : b' < (ch.getD a' []).length)
    (h : chunkStart ch a + b = chunkStart ch a' + b') : a = a' := by
  rcases Nat.lt_trichotomy a a' with h1 | h1 | h1
  · have := chunkStart_mono ch (Nat.succ_le_of_lt h1)
    rw [chunkStart_succ] at this
    omega
  · exact h1
  · have := chunkStart_mono ch (Nat.succ_le_of_lt h1)
    rw [chunkStart_succ] at this
    omega

/-- Under the check, a name's word is its owner's. -/
theorem Map.rho_owner [Coded X] (hd : distinct m.ent 0 = true) (σ : Val) {k : Nat} {x : X}
    (hk : m.e k = (.v x, true)) : m.rho σ x = σ (.n k) := by
  have at_ : ∀ j, m.e j = (.v x, true) → (m.ch.getD (j / 256) [])[j % 256]? = some (.v x, true) :=
    fun j hj => by
      rw [Map.e_eq] at hj
      cases he : (m.ch.getD (j / 256) [])[j % 256]? <;> simp_all
  have key : ∀ j, m.e j = (.v x, true) →
      m.ent[chunkStart m.ch (j / 256) + j % 256]?.bind ownerCode = some (Coded.code x) :=
    fun j hj => by
      rw [Map.ent, getElem?_flatten_at _ _ _ (List.getElem?_eq_some_iff.mp (at_ j hj)).1,
        at_ j hj]
      rfl
  have hlt : k < 256 * m.ch.length := by
    have hb := (List.getElem?_eq_some_iff.mp (at_ k hk)).1
    by_contra hn
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hb
    exact Nat.not_lt_zero _ hb
  obtain ⟨j, hj⟩ : ∃ j, m.owner x = some j := Option.ne_none_iff_exists'.mp fun hn => by
    rw [Map.owner, List.find?_eq_none] at hn
    exact hn k (List.mem_range.mpr hlt) (ownsName_iff.mpr hk)
  have hc : m.e j = (.v x, true) := by
    have hf := hj
    rw [Map.owner] at hf
    have hp := List.find?_some hf
    exact ownsName_iff.mp hp
  have e := (distinct_spec _ _ hd).2 _ _ _ (key _ hc) (key _ hk)
  have ea := chunk_pos_inj m.ch (List.getElem?_eq_some_iff.mp (at_ _ hc)).1
    (List.getElem?_eq_some_iff.mp (at_ _ hk)).1 e
  rw [ea, Nat.add_left_cancel_iff] at e
  rw [Map.rho, hj, ← Nat.div_add_mod j 256, ea, e, Nat.div_add_mod]

theorem Map.use_fwd {σ : Val} {K K' : Nat} {d : V} (h : m.use K d = some K')
    (hK : m.Known σ K) : m.Known σ K' ∧ σ d = (m.h d).eval (m.rho σ) := by
  rw [Map.use_def] at h
  split at h <;> [skip; cases h]
  have hd : σ d = σ (.n d.idx) := congrArg σ (vEqb_iff.mp ‹_›)
  split at h
  · cases h
    exact ⟨hK, hd.trans (hK.2 _ ‹_›)⟩
  split at h <;> cases h
  rename_i x hx
  have key : σ (.n d.idx) = (m.h (.n d.idx)).eval (m.rho σ) := by
    rw [Map.h, hx]
    exact (hK.1 _ _ hx).symm
  exact ⟨⟨hK.1, fun k hk => (testBit_set hk).elim (hK.2 k) fun e => e ▸ key⟩, hd.trans key⟩

theorem Map.uses_fwd {σ : Val} : ∀ {ds : List V} {K K' : Nat}, m.uses K ds = some K' →
    m.Known σ K → m.Known σ K' ∧ ds.map σ = (ds.map m.h).map (Tm.eval (m.rho σ))
  | [], K, K', h, hK => by cases h; exact ⟨hK, rfl⟩
  | d :: ds, K, K', h, hK => by
    obtain ⟨K1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hK1, e⟩ := Map.use_fwd h1 hK
    obtain ⟨hK2, es⟩ := Map.uses_fwd h2 hK1
    exact ⟨hK2, by simp only [List.map_cons, e, es]⟩

theorem Map.define_eq {K K' : Nat} {d : V} {t : Tm X} (h : m.define K d t = some K') :
    m.h d = t ∧ d = .n d.idx ∧ K' = K ||| 1 <<< d.idx := by
  simp only [Map.define_def, Option.ite_none_right_eq_some, Bool.and_eq_true, Option.some.injEq] at h
  exact ⟨Tm.eqb_sound h.1.2, vEqb_iff.mp h.1.1, h.2.symm⟩

theorem Map.define_fwd {σ : Val} {K K' : Nat} {d : V} {t : Tm X} (h : m.define K d t = some K')
    (hK : m.Known σ K) (hd : σ d = t.eval (m.rho σ)) : m.Known σ K' := by
  obtain ⟨et, ed, rfl⟩ := Map.define_eq h
  refine ⟨hK.1, fun k hk => ?_⟩
  rcases testBit_set hk with hk | rfl
  · exact hK.2 k hk
  · rw [← ed, et, hd]

private theorem Map.assign_fwd {σ : Val} {K K' : Nat} {d : V} {t : Tm X} {rs rs' : List (Cmd X)}
    (h : m.assign K d t rs = some (K', rs')) (hK : m.Known σ K) (hd : σ d = t.eval (m.rho σ)) :
    m.Known σ K' ∧ (Cmd.SatListC C rd (m.rho σ) rs' → Cmd.SatListC C rd (m.rho σ) rs) := by
  rw [Map.assign_def] at h
  split at h
  · cases h
    exact ⟨Map.define_fwd (by assumption) hK hd, id⟩
  · simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨K1, h1, ⟨ea, et⟩, rfl, rfl⟩ := h
    obtain ⟨hK1, e⟩ := Map.use_fwd h1 hK
    refine ⟨hK1, fun hr => Cmd.satListC_cons.mpr ⟨?_, hr⟩⟩
    rw [Cmd.SatC, ← Tm.eqb_sound ea, ← Tm.eqb_sound et, ← e, hd]
  · cases h

private theorem Map.assign_bwd {ρ : X → E} {K K' : Nat} {d : V} {t : Tm X} {rs rs' : List (Cmd X)}
    (h : m.assign K d t rs = some (K', rs')) (hs : Cmd.SatListC C rd ρ rs) :
    m.sig ρ d = t.eval ρ ∧ Cmd.SatListC C rd ρ rs' := by
  rw [Map.assign_def] at h
  split at h
  · cases h
    exact ⟨congrArg (Tm.eval ρ) (Map.define_eq (by assumption)).1, hs⟩
  · simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨K1, -, ⟨ea, et⟩, rfl, rfl⟩ := h
    obtain ⟨hl, hr⟩ := Cmd.satListC_cons.mp hs
    rw [Cmd.SatC, ← Tm.eqb_sound ea, ← Tm.eqb_sound et] at hl
    exact ⟨hl, hr⟩
  · cases h

omit [DecidableEq X] in
private theorem keccakWords_map {σ : Val} {msgs outs : List V} {tok : V} {imm : Nat}
    {flags : KeccakFlags} :
    KeccakWords rd (msgs.map σ) (σ tok) (outs.map σ) imm flags ↔
      (Atom.keccak msgs tok outs imm flags).Holds rd σ := by
  simp only [KeccakWords, Atom.Holds, List.length_map]

/-- An answered command `c` holds of the names' words when the values read are their terms'. -/
private theorem Map.answer_fwd {σ : Val} {c : Cmd X} {rs : List (Cmd X)} :
    ∀ {K K' : Nat} {ds : List V} {ts : List (Tm X)} {rs' : List (Cmd X)},
      m.answer K ds ts rs = some (K', rs') → m.Known σ K →
      (ds.map σ = ts.map (Tm.eval (m.rho σ)) → c.SatC C rd (m.rho σ)) →
      m.Known σ K' ∧ (Cmd.SatListC C rd (m.rho σ) rs' → Cmd.SatListC C rd (m.rho σ) (c :: rs))
  | _, _, [], [], _, h, hK, hc => by
    simp only [Map.answer_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hK, fun hr => Cmd.satListC_cons.mpr ⟨hc rfl, hr⟩⟩
  | _, _, d :: ds, t :: ts, _, h, hK, hc => by
    simp only [Map.answer_cons, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h
    obtain ⟨K1, h1, he, h2⟩ := h
    obtain ⟨hK1, e⟩ := Map.use_fwd h1 hK
    exact Map.answer_fwd h2 hK1 fun es =>
      hc (by rw [List.map_cons, List.map_cons, e, Tm.eqb_sound he, es])
  | _, _, [], _ :: _, _, h, _, _ | _, _, _ :: _, [], _, h, _, _ => by
    simp [(Map.answer_mismatch _ _ _).1, (Map.answer_mismatch _ _ _).2] at h

/-- An answered command `c` that holds of the names' words gives `P` when the values read are their
terms. -/
private theorem Map.answer_bwd {ρ : X → E} {c : Cmd X} {rs : List (Cmd X)} {P : Prop} :
    ∀ {K K' : Nat} {ds : List V} {ts : List (Tm X)} {rs' : List (Cmd X)},
      m.answer K ds ts rs = some (K', rs') → Cmd.SatListC C rd ρ (c :: rs) →
      (ds.map (m.sig ρ) = ts.map (Tm.eval ρ) → c.SatC C rd ρ → P) → P ∧ Cmd.SatListC C rd ρ rs'
  | _, _, [], [], _, h, hs, hc => by
    simp only [Map.answer_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨hc rfl (Cmd.satListC_cons.mp hs).1, (Cmd.satListC_cons.mp hs).2⟩
  | _, _, d :: ds, t :: ts, _, h, hs, hc => by
    simp only [Map.answer_cons, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h
    obtain ⟨K1, -, he, h2⟩ := h
    exact Map.answer_bwd h2 hs fun es =>
      hc (by rw [List.map_cons, List.map_cons, es, ← Tm.eqb_sound he]; rfl)
  | _, _, [], _ :: _, _, h, _, _ | _, _, _ :: _, [], _, h, _, _ => by
    simp [(Map.answer_mismatch _ _ _).1, (Map.answer_mismatch _ _ _).2] at h

/-- An answer leaves the commands after its own. -/
private theorem Map.answer_rest {rs : List (Cmd X)} :
    ∀ {K K' : Nat} {ds : List V} {ts : List (Tm X)} {rs' : List (Cmd X)},
      m.answer K ds ts rs = some (K', rs') → rs' = rs
  | _, _, [], [], _, h => by
    simp only [Map.answer_nil, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  | _, _, d :: ds, t :: ts, _, h => by
    simp only [Map.answer_cons, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h
    obtain ⟨K1, -, -, h2⟩ := h
    exact Map.answer_rest h2
  | _, _, [], _ :: _, _, h | _, _, _ :: _, [], _, h => by
    simp [(Map.answer_mismatch _ _ _).1, (Map.answer_mismatch _ _ _).2] at h

omit [DecidableEq X] in
/-- Appended word lists, equal, split where the first parts' lengths agree. -/
private theorem map_append_split {f : V → E} {ρ : X → E} {as bs : List V} {ts us : List (Tm X)}
    (hl : as.length = ts.length)
    (e : (appR as bs).map f = (appR ts us).map (Tm.eval ρ)) :
    as.map f = ts.map (Tm.eval ρ) ∧ bs.map f = us.map (Tm.eval ρ) := by
  rw [appR_eq, appR_eq, List.map_append, List.map_append] at e
  exact List.append_inj e (by simp [hl])

private theorem Map.callK_fwd {σ : Val} {K K' : Nat} {f : FnId} {args rets : List V}
    {rs rs' : List (Cmd X)} (h : m.callK K f args rets rs = some (K', rs')) (hK : m.Known σ K)
    (hc : C f (args.map σ) (rets.map σ)) :
    m.Known σ K' ∧ (Cmd.SatListC C rd (m.rho σ) rs' → Cmd.SatListC C rd (m.rho σ) rs) := by
  unfold Map.callK at h
  split at h
  · next f' R targs trets rs0 =>
    split at h
    · next hb =>
      rw [Bool.and_eq_true] at hb
      obtain rfl := Nat.eq_of_beq_eq_true hb.1
      refine Map.answer_fwd h hK fun e => ?_
      obtain ⟨e1, e2⟩ := map_append_split (Nat.eq_of_beq_eq_true hb.2) e
      rw [Cmd.SatC, ← e1, ← e2]
      exact hc
    · cases h
  · cases h

private theorem Map.callK_bwd {ρ : X → E} {K K' : Nat} {f : FnId} {args rets : List V}
    {rs rs' : List (Cmd X)} (h : m.callK K f args rets rs = some (K', rs'))
    (hs : Cmd.SatListC C rd ρ rs) :
    C f (args.map (m.sig ρ)) (rets.map (m.sig ρ)) ∧ Cmd.SatListC C rd ρ rs' := by
  unfold Map.callK at h
  split at h
  · next f' R targs trets rs0 =>
    split at h
    · next hb =>
      rw [Bool.and_eq_true] at hb
      obtain rfl := Nat.eq_of_beq_eq_true hb.1
      refine Map.answer_bwd h hs fun e hl => ?_
      obtain ⟨e1, e2⟩ := map_append_split (Nat.eq_of_beq_eq_true hb.2) e
      rw [Cmd.SatC, ← e1, ← e2] at hl
      exact hl
    · cases h
  · cases h

private theorem Map.callIfK_fwd {σ : Val} {K K' : Nat} {c : V} {f : FnId} {args : List V}
    {rs rs' : List (Cmd X)} (h : m.callIfK K c f args rs = some (K', rs')) (hK : m.Known σ K)
    (hk : IsInK (σ c)) (hc : σ c ≠ 0 → C f (args.map σ) []) :
    m.Known σ K' ∧ (Cmd.SatListC C rd (m.rho σ) rs' → Cmd.SatListC C rd (m.rho σ) rs) := by
  unfold Map.callIfK at h
  split at h
  · next tc f' R targs rs0 =>
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true] at h
    obtain ⟨K1, h1, ⟨et, ef⟩, h2⟩ := h
    obtain rfl := Nat.eq_of_beq_eq_true ef
    obtain ⟨hK1, ec⟩ := Map.use_fwd h1 hK
    refine Map.answer_fwd h2 hK1 fun e => ?_
    rw [Cmd.SatC, ← Tm.eqb_sound et, ← ec]
    refine ⟨hk, fun _ => Cmd.satListC_nil, fun hne => ⟨?_, trivial⟩⟩
    rw [Cmd.SatC, ← e]
    exact hc hne
  · cases h

private theorem Map.callIfK_bwd {ρ : X → E} {K K' : Nat} {c : V} {f : FnId} {args : List V}
    {rs rs' : List (Cmd X)} (h : m.callIfK K c f args rs = some (K', rs'))
    (hs : Cmd.SatListC C rd ρ rs) :
    (IsInK (m.sig ρ c) ∧ (m.sig ρ c ≠ 0 → C f (args.map (m.sig ρ)) [])) ∧
      Cmd.SatListC C rd ρ rs' := by
  unfold Map.callIfK at h
  split at h
  · next tc f' R targs rs0 =>
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true] at h
    obtain ⟨K1, -, ⟨et, ef⟩, h2⟩ := h
    obtain rfl := Nat.eq_of_beq_eq_true ef
    refine Map.answer_bwd h2 hs fun e hl => ?_
    have ec : m.sig ρ c = tc.eval ρ := by rw [Map.sig, Tm.eqb_sound et]
    rw [Cmd.SatC, ← ec] at hl
    refine ⟨hl.1, fun hne => ?_⟩
    have := (hl.2.2 hne).1
    rw [Cmd.SatC, ← e] at this
    exact this
  · cases h

/-- A `dispatch`'s arms, checked, hold where the core's call does. -/
private theorem Map.dispArms_fwd {σ : Val} {K : Nat} {args rets : List V} (hK : m.Known σ K) :
    ∀ (fs : List FnId) (rarms : List (List (Cmd X))), m.dispArms K args rets fs rarms = true →
      ∀ j (hj : j < fs.length), C fs[j] (args.map σ) (rets.map σ) →
        ∃ hj' : j < rarms.length, Cmd.SatListC C rd (m.rho σ) rarms[j]
  | [], _, _, j, hj, _ => absurd hj (by simp)
  | f :: fs, rarms, h, j, hj, hc => by
    rcases rarms with _ | ⟨_ | ⟨_ | _ | _ | _ | _ | _ | _ | ⟨f', R, targs, trets⟩, _ | ⟨_, _⟩⟩, as⟩ <;>
      simp only [Map.dispArms, Bool.false_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨e1, e2⟩, e3⟩, h4⟩ := h
    cases j with
    | zero =>
      obtain rfl := Nat.eq_of_beq_eq_true e1
      obtain ⟨⟨K', rs'⟩, ha⟩ := Option.isSome_iff_exists.mp e3
      obtain rfl := Map.answer_rest ha
      refine ⟨by simp, ?_⟩
      refine (Map.answer_fwd (c := Cmd.call f R targs trets) ha hK fun e => ?_).2 trivial
      obtain ⟨e1, e2⟩ := map_append_split (Nat.eq_of_beq_eq_true e2) e
      rw [Cmd.SatC, ← e1, ← e2]
      exact hc
    | succ j =>
      obtain ⟨hj', hs⟩ := Map.dispArms_fwd hK fs as h4 j (by simpa using hj) hc
      exact ⟨by simpa using hj', hs⟩

/-- A `dispatch`'s arms, checked: an arm that holds gives its callee's call. -/
private theorem Map.dispArms_bwd {ρ : X → E} {K : Nat} {args rets : List V} :
    ∀ (fs : List FnId) (rarms : List (List (Cmd X))), m.dispArms K args rets fs rarms = true →
      ∀ j (hj : j < rarms.length), Cmd.SatListC C rd ρ rarms[j] →
        ∃ hj' : j < fs.length, C fs[j] (args.map (m.sig ρ)) (rets.map (m.sig ρ))
  | [], [], _, j, hj, _ => absurd hj (by simp)
  | [], _ :: _, h, _, _, _ => by simp [Map.dispArms] at h
  | f :: fs, rarms, h, j, hj, hs => by
    rcases rarms with _ | ⟨_ | ⟨_ | _ | _ | _ | _ | _ | _ | ⟨f', R, targs, trets⟩, _ | ⟨_, _⟩⟩, as⟩ <;>
      simp only [Map.dispArms, Bool.false_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨e1, e2⟩, e3⟩, h4⟩ := h
    cases j with
    | zero =>
      obtain rfl := Nat.eq_of_beq_eq_true e1
      obtain ⟨⟨K', rs'⟩, ha⟩ := Option.isSome_iff_exists.mp e3
      refine ⟨by simp, (Map.answer_bwd (c := Cmd.call f R targs trets) (P := C f _ _) ha
        hs fun e hl => ?_).1⟩
      obtain ⟨e1, e2⟩ := map_append_split (Nat.eq_of_beq_eq_true e2) e
      rw [Cmd.SatC, ← e1, ← e2] at hl
      exact hl
    | succ j =>
      obtain ⟨hj', hc⟩ := Map.dispArms_bwd fs as h4 j (by simpa using hj) (by simpa using hs)
      exact ⟨by simpa using hj', hc⟩

omit [DecidableEq X] in
/-- The words of a `KECCAK` of four cells and the 64-byte padding into two, split. -/
private theorem pair_words {msgs : List V} {o0 o1 : V} {f : V → E} {l0 l1 r0 r1 t0 t1 : Tm X}
    {ρ : X → E}
    (e : (msgs ++ [o0, o1]).map f = ([l0, l1, r0, r1] ++ pad64 ++ [t0, t1]).map (Tm.eval ρ)) :
    msgs.map f = hash2Msgs (l0.eval ρ) (l1.eval ρ) (r0.eval ρ) (r1.eval ρ) ∧
      f o0 = t0.eval ρ ∧ f o1 = t1.eval ρ := by
  rw [List.map_append, List.map_append] at e
  obtain ⟨e1, e2⟩ := List.append_inj' e (by simp)
  simp only [pad64, List.cons_append, List.nil_append, List.map_cons, List.map_nil, Tm.eval,
    List.cons.injEq, and_true] at e1 e2
  refine ⟨?_, e2⟩
  rw [e1, hash2Msgs, word_zero]

theorem Map.atom_fwd {σ : Val} {K K' : Nat} {a : Atom} {rs rs' : List (Cmd X)}
    (h : m.atom K a rs = some (K', rs')) (hK : m.Known σ K) (ha : a.Holds rd σ) :
    m.Known σ K' ∧ (Cmd.SatListC C rd (m.rho σ) rs' → Cmd.SatListC C rd (m.rho σ) rs) := by
  unfold Map.atom at h
  split at h
  · exact Map.assign_fwd h hK ha
  · obtain ⟨K1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hK1, es⟩ := Map.use_fwd h1 hK
    exact Map.assign_fwd h2 hK1 (Eq.trans ha es)
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨K1, h1, K2, h2, h3⟩ := h
    obtain ⟨hK1, ea⟩ := Map.use_fwd h1 hK
    obtain ⟨hK2, eb⟩ := Map.use_fwd h2 hK1
    exact Map.assign_fwd h3 hK2 (Eq.trans ha (congrArg₂ (· + ·) ea eb))
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨K1, h1, K2, h2, h3⟩ := h
    obtain ⟨hK1, ea⟩ := Map.use_fwd h1 hK
    obtain ⟨hK2, eb⟩ := Map.use_fwd h2 hK1
    exact Map.assign_fwd h3 hK2 (Eq.trans ha (congrArg₂ (· * ·) ea eb))
  · split at h
    · rename_i ho
      refine Map.answer_fwd h hK fun e => ?_
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
      rw [Cmd.SatC, ← e.1, ← e.2, ← beq_iff_eq.mp ho]
      exact ha
    · cases h
  · split at h
    · rename_i ho
      refine Map.answer_fwd h hK fun e => ?_
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
      rw [Cmd.SatC, ← e.1, ← e.2, beq_iff_eq.mp ho]
      exact ha
    · cases h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      refine Map.answer_fwd h hK fun e => ?_
      obtain ⟨es, eo0, eo1⟩ := pair_words e
      rw [Cmd.SatC, ← eo0, ← eo1]
      exact (keccak_pair_iff es).mp ha
    · cases h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hl, rfl⟩, rfl⟩ := hc
      refine Map.answer_fwd h hK fun e => ?_
      rw [List.map_append, List.map_append] at e
      obtain ⟨e1, e2⟩ := List.append_inj e (by simp [hl])
      simp only [List.map_cons, List.cons.injEq] at e2
      rw [Cmd.SatC, ← e1, ← e2.1, ← e2.2]
      exact keccakWords_map.mpr ha
    · cases h
  · refine Map.answer_fwd h hK fun e => ?_
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
    rw [Cmd.SatC, ← e.1, ← e.2]
    exact Value.e_add_eq_zero_iff.mp ha
  · refine Map.answer_fwd h hK fun e => ?_
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
    obtain ⟨ex, ey, e1, e2, ek⟩ := e
    rw [Cmd.SatC, ← ex, ← ey, ← e1, ← e2, ← ek]
    exact ha
  · refine Map.answer_fwd h hK fun e => ?_
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
    rw [Cmd.SatC, ← e.1, ← e.2]
    exact ha
  · cases h
    exact ⟨hK, id⟩
  · cases h

theorem Map.atom_bwd {ρ : X → E} {K K' : Nat} {a : Atom} {rs rs' : List (Cmd X)}
    (h : m.atom K a rs = some (K', rs')) (hs : Cmd.SatListC C rd ρ rs) :
    a.Holds rd (m.sig ρ) ∧ Cmd.SatListC C rd ρ rs' := by
  unfold Map.atom at h
  split at h
  · exact Map.assign_bwd h hs
  · obtain ⟨K1, -, h2⟩ := Option.bind_eq_some_iff.mp h
    exact Map.assign_bwd h2 hs
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨K1, -, K2, -, h3⟩ := h
    exact Map.assign_bwd h3 hs
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨K1, -, K2, -, h3⟩ := h
    exact Map.assign_bwd h3 hs
  · split at h
    · rename_i ho
      refine Map.answer_bwd h hs fun e hl => ?_
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
      rw [Cmd.SatC, ← e.1, ← e.2, ← beq_iff_eq.mp ho] at hl
      exact hl
    · cases h
  · split at h
    · rename_i ho
      refine Map.answer_bwd h hs fun e hl => ?_
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
      rw [Cmd.SatC, ← e.1, ← e.2, beq_iff_eq.mp ho] at hl
      exact hl
    · cases h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      refine Map.answer_bwd h hs fun e hl => ?_
      obtain ⟨es, eo0, eo1⟩ := pair_words e
      rw [Cmd.SatC, ← eo0, ← eo1] at hl
      exact (keccak_pair_iff es).mpr hl
    · cases h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hl, rfl⟩, rfl⟩ := hc
      refine Map.answer_bwd h hs fun e hk => ?_
      rw [List.map_append, List.map_append] at e
      obtain ⟨e1, e2⟩ := List.append_inj e (by simp [hl])
      simp only [List.map_cons, List.cons.injEq] at e2
      rw [Cmd.SatC, ← e1, ← e2.1, ← e2.2] at hk
      exact keccakWords_map.mp hk
    · cases h
  · refine Map.answer_bwd h hs fun e hl => ?_
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
    rw [Cmd.SatC, ← e.1, ← e.2] at hl
    exact Value.e_add_eq_zero_iff.mpr hl
  · refine Map.answer_bwd h hs fun e hl => ?_
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
    obtain ⟨ex, ey, e1, e2, ek⟩ := e
    rw [Cmd.SatC, ← ex, ← ey, ← e1, ← e2, ← ek] at hl
    exact hl
  · refine Map.answer_bwd h hs fun e hl => ?_
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
    rw [Cmd.SatC, ← e.1, ← e.2] at hl
    exact hl
  · cases h
    exact ⟨trivial, hs⟩
  · cases h

mutual
theorem Map.stmt_fwd {σ : Val} (kret : List E → Prop) :
    ∀ (s : Stmt) (K K' : Nat) (rs rs' : List (Cmd X)) (next : Prop),
      m.stmt K s rs = some (K', rs') → m.Known σ K → s.Holds C rd σ next kret →
      m.Known σ K' ∧ next ∧ (Cmd.SatListC C rd (m.rho σ) rs' → Cmd.SatListC C rd (m.rho σ) rs)
  | .atom a, K, K', rs, rs', next, h, hK, hs => by
    rw [Map.stmt, Map.atomK_eq] at h
    rw [Stmt.Holds] at hs
    obtain ⟨hK', i⟩ := Map.atom_fwd h hK hs.1
    exact ⟨hK', hs.2, i⟩
  | .ite c z n, K, K', rs, rs', next, h, hK, hs => by
    rw [Map.stmt] at h
    unfold Map.branch at h
    split at h <;>
      simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, reduceCtorEq] at h
    obtain ⟨K1, h1, hc, h2⟩ := h
    split at h2 <;> cases h2
    rename_i hz hn
    obtain ⟨hK1, ec⟩ := Map.use_fwd h1 hK
    rw [Stmt.Holds] at hs
    obtain ⟨hk, h0, h1'⟩ := hs
    have Z := fun e => Map.stmts_fwd kret z _ _ _ _ next hz hK1 (h0 e)
    have N := fun e => Map.stmts_fwd kret n _ _ _ _ next hn hK1 (h1' e)
    refine ⟨hK1, (em (σ c = 0)).elim (fun e => (Z e).2.1) fun e => (N e).2.1, fun hr => ?_⟩
    rw [Cmd.SatListC, Cmd.SatC, ← Tm.eqb_sound hc, ← ec]
    exact ⟨⟨hk, fun e => (Z e).2.2 Cmd.satListC_nil, fun e => (N e).2.2 Cmd.satListC_nil⟩, hr⟩
  | .match_ x arms, K, K', rs, rs', next, h, hK, hs => by
    rcases rs with _ | ⟨_ | _ | _ | _ | _ | _ | ⟨tc, rarms⟩ | _, rs⟩ <;> rw [Map.stmt] at h <;>
      try cases h
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨K1, h1, ⟨hc, ha⟩, rfl, rfl⟩ := h
    obtain ⟨hK1, ec⟩ := Map.use_fwd h1 hK
    rw [Stmt.Holds] at hs
    obtain ⟨hn, hsat⟩ := Map.arms_fwd kret arms rarms 0 K1 x next ha hK1 hs
    refine ⟨hK1, hn, fun hr => Cmd.satListC_cons.mpr ⟨?_, hr⟩⟩
    rw [Cmd.SatC, ← Tm.eqb_sound hc, ← ec]
    exact hsat
  | .call f args rets, K, K', rs, rs', next, h, hK, hs => by
    rw [Map.stmt] at h
    rw [Stmt.Holds] at hs
    obtain ⟨hK', i⟩ := Map.callK_fwd h hK hs.1
    exact ⟨hK', hs.2, i⟩
  | .callIf c f args, K, K', rs, rs', next, h, hK, hs => by
    rw [Map.stmt] at h
    rw [Stmt.Holds] at hs
    obtain ⟨hK', i⟩ := Map.callIfK_fwd h hK hs.1 hs.2.1
    exact ⟨hK', hs.2.2, i⟩
  | .dispatch x fs args rets, K, K', rs, rs', next, h, hK, hs => by
    rcases rs with _ | ⟨_ | _ | _ | _ | _ | _ | ⟨tc, rarms⟩ | _, rs⟩ <;> rw [Map.stmt] at h <;>
      try cases h
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨K1, h1, ⟨hc, ha⟩, rfl, rfl⟩ := h
    obtain ⟨hK1, ec⟩ := Map.use_fwd h1 hK
    rw [Stmt.Holds] at hs
    obtain ⟨⟨j, hj, hx, hcall⟩, hn⟩ := hs
    refine ⟨hK1, hn, fun hr => Cmd.satListC_cons.mpr ⟨?_, hr⟩⟩
    rw [Cmd.SatC, ← Tm.eqb_sound hc, ← ec, Cmd.satArmsC_iff_exists]
    obtain ⟨hj', hs⟩ := Map.dispArms_fwd hK1 fs rarms ha j hj hcall
    exact ⟨j, hj', by rw [Nat.zero_add]; exact hx, hs⟩
  | .ret _, _, _, _, _, _, h, _, _ => by rw [Map.stmt] at h; cases h

theorem Map.stmts_fwd {σ : Val} (kret : List E → Prop) :
    ∀ (ss : List Stmt) (K K' : Nat) (rs rs' : List (Cmd X)) (next : Prop),
      m.stmts K ss rs = some (K', rs') → m.Known σ K → Stmt.HoldsList C rd σ ss next kret →
      m.Known σ K' ∧ next ∧ (Cmd.SatListC C rd (m.rho σ) rs' → Cmd.SatListC C rd (m.rho σ) rs)
  | [], K, K', rs, rs', next, h, hK, hs => by
    rw [Map.stmts] at h
    cases h
    rw [Stmt.HoldsList] at hs
    exact ⟨hK, hs, id⟩
  | s :: ss, K, K', rs, rs', next, h, hK, hs => by
    rw [Map.stmts] at h
    obtain ⟨⟨K1, rs1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    rw [Stmt.HoldsList] at hs
    obtain ⟨hK1, hn, i1⟩ := Map.stmt_fwd kret s _ _ _ _ _ h1 hK hs
    obtain ⟨hK2, hn2, i2⟩ := Map.stmts_fwd kret ss _ _ _ _ _ h2 hK1 hn
    exact ⟨hK2, hn2, i1 ∘ i2⟩

theorem Map.arms_fwd {σ : Val} (kret : List E → Prop) :
    ∀ (arms : List (List Stmt)) (rarms : List (List (Cmd X))) (j K : Nat) (x : V) (next : Prop),
      m.arms K arms rarms = true → m.Known σ K → Stmt.HoldsArms C rd σ x j arms next kret →
      next ∧ Cmd.SatArmsC C rd (m.rho σ) (σ x) j rarms
  | [], _, _, _, _, _, _, _, hs => by rw [Stmt.HoldsArms] at hs; exact hs.elim
  | _ :: _, [], _, _, _, _, h, _, _ => by simp [Map.arms] at h
  | a :: as, r :: rs, j, K, x, next, h, hK, hs => by
    rw [Map.arms, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [Stmt.HoldsArms] at hs
    rw [Cmd.SatArmsC]
    rcases hs with ⟨hx, ha⟩ | hs
    · split at h1
      · rename_i K' he
        obtain ⟨-, hn, i⟩ := Map.stmts_fwd kret a K K' r [] next he hK ha
        exact ⟨hn, .inl ⟨hx, i Cmd.satListC_nil⟩⟩
      · cases h1
    · exact (Map.arms_fwd kret as rs (j + 1) K x next h2 hK hs).imp_right .inr
end

mutual
theorem Map.stmt_bwd {ρ : X → E} (kret : List E → Prop) :
    ∀ (s : Stmt) (K K' : Nat) (rs rs' : List (Cmd X)) (next : Prop),
      m.stmt K s rs = some (K', rs') → Cmd.SatListC C rd ρ rs → (Cmd.SatListC C rd ρ rs' → next) →
      s.Holds C rd (m.sig ρ) next kret
  | .atom a, K, K', rs, rs', next, h, hs, hn => by
    rw [Map.stmt, Map.atomK_eq] at h
    rw [Stmt.Holds]
    obtain ⟨ha, hr⟩ := Map.atom_bwd h hs
    exact ⟨ha, hn hr⟩
  | .ite c z n, K, K', rs, rs', next, h, hs, hn => by
    rw [Map.stmt] at h
    unfold Map.branch at h
    split at h <;>
      simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, reduceCtorEq] at h
    obtain ⟨K1, -, hc, h2⟩ := h
    split at h2 <;> cases h2
    rename_i hz hn'
    rw [Cmd.SatListC, Cmd.SatC, ← Tm.eqb_sound hc] at hs
    obtain ⟨⟨hk, h0, h1'⟩, hr⟩ := hs
    rw [Stmt.Holds]
    exact ⟨hk, fun e => Map.stmts_bwd kret z _ _ _ _ next hz (h0 e) fun _ => hn hr,
      fun e => Map.stmts_bwd kret n _ _ _ _ next hn' (h1' e) fun _ => hn hr⟩
  | .match_ x arms, K, K', rs, rs', next, h, hs, hn => by
    rcases rs with _ | ⟨_ | _ | _ | _ | _ | _ | ⟨tc, rarms⟩ | _, rs⟩ <;> rw [Map.stmt] at h <;>
      try cases h
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨K1, -, ⟨hc, ha⟩, rfl, rfl⟩ := h
    rw [Cmd.SatListC, Cmd.SatC, ← Tm.eqb_sound hc] at hs
    rw [Stmt.Holds]
    exact Map.arms_bwd kret arms rarms 0 K1 x next ha hs.1 (hn hs.2)
  | .call f args rets, K, K', rs, rs', next, h, hs, hn => by
    rw [Map.stmt] at h
    rw [Stmt.Holds]
    obtain ⟨hc, hr⟩ := Map.callK_bwd h hs
    exact ⟨hc, hn hr⟩
  | .callIf c f args, K, K', rs, rs', next, h, hs, hn => by
    rw [Map.stmt] at h
    rw [Stmt.Holds]
    obtain ⟨hc, hr⟩ := Map.callIfK_bwd h hs
    exact ⟨hc.1, hc.2, hn hr⟩
  | .dispatch x fs args rets, K, K', rs, rs', next, h, hs, hn => by
    rcases rs with _ | ⟨_ | _ | _ | _ | _ | _ | ⟨tc, rarms⟩ | _, rs⟩ <;> rw [Map.stmt] at h <;>
      try cases h
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨K1, -, ⟨hc, ha⟩, rfl, rfl⟩ := h
    rw [Cmd.SatListC, Cmd.SatC, ← Tm.eqb_sound hc, Cmd.satArmsC_iff_exists] at hs
    obtain ⟨⟨j, hj, hx, ha'⟩, hr⟩ := hs
    rw [Stmt.Holds]
    obtain ⟨hj', hcall⟩ := Map.dispArms_bwd fs rarms ha j hj ha'
    exact ⟨⟨j, hj', by rw [Nat.zero_add] at hx; exact hx, hcall⟩, hn hr⟩
  | .ret _, _, _, _, _, _, h, _, _ => by rw [Map.stmt] at h; cases h

theorem Map.stmts_bwd {ρ : X → E} (kret : List E → Prop) :
    ∀ (ss : List Stmt) (K K' : Nat) (rs rs' : List (Cmd X)) (next : Prop),
      m.stmts K ss rs = some (K', rs') → Cmd.SatListC C rd ρ rs → (Cmd.SatListC C rd ρ rs' → next) →
      Stmt.HoldsList C rd (m.sig ρ) ss next kret
  | [], K, K', rs, rs', next, h, hs, hn => by
    rw [Map.stmts] at h
    cases h
    rw [Stmt.HoldsList]
    exact hn hs
  | s :: ss, K, K', rs, rs', next, h, hs, hn => by
    rw [Map.stmts] at h
    obtain ⟨⟨K1, rs1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    rw [Stmt.HoldsList]
    exact Map.stmt_bwd kret s _ _ _ _ _ h1 hs fun hr =>
      Map.stmts_bwd kret ss _ _ _ _ _ h2 hr hn

theorem Map.arms_bwd {ρ : X → E} (kret : List E → Prop) :
    ∀ (arms : List (List Stmt)) (rarms : List (List (Cmd X))) (j K : Nat) (x : V) (next : Prop),
      m.arms K arms rarms = true → Cmd.SatArmsC C rd ρ (m.sig ρ x) j rarms → next →
      Stmt.HoldsArms C rd (m.sig ρ) x j arms next kret
  | _, [], _, _, _, _, _, hs, _ => by rw [Cmd.SatArmsC] at hs; exact hs.elim
  | [], _ :: _, _, _, _, _, h, _, _ => by simp [Map.arms] at h
  | a :: as, r :: rs, j, K, x, next, h, hs, hn => by
    rw [Map.arms, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [Cmd.SatArmsC] at hs
    rw [Stmt.HoldsArms]
    rcases hs with ⟨hx, ha⟩ | hs
    · split at h1
      · rename_i K' he
        exact .inl ⟨hx, Map.stmts_bwd kret a K K' r [] next he ha fun _ => hn⟩
      · cases h1
    · exact .inr (Map.arms_bwd kret as rs (j + 1) K x next h2 hs hn)
end

theorem Map.body_fwd {σ : Val} {kret : List E → Prop} :
    ∀ (ss : List Stmt) (K : Nat) (rs : List (Cmd X)) (rets : List (Tm X)),
      m.body K ss rs rets = true → m.Known σ K → Stmt.HoldsList C rd σ ss False kret →
      Cmd.SatListC C rd (m.rho σ) rs ∧ kret (rets.map (Tm.eval (m.rho σ)))
  | [], _, _, _, h, _, _ => by simp [Map.body] at h
  | s :: ss, K, rs, rets, h, hK, hs => by
    rw [Map.body, Bool.or_eq_true] at h
    rw [Stmt.HoldsList] at hs
    rcases h with h | h
    · unfold Map.last at h
      split at h
      · rw [Bool.and_eq_true, Option.isSome_iff_exists] at h
        obtain ⟨⟨K', hu⟩, er⟩ := h
        rw [Stmt.Holds, (Map.uses_fwd hu hK).2, Tm.eqbs_sound er] at hs
        exact ⟨Cmd.satListC_nil, hs⟩
      · cases h
    · split at h
      · rename_i p h1
        obtain ⟨hK1, hn, i⟩ := Map.stmt_fwd kret s _ _ _ _ _ h1 hK hs
        exact (Map.body_fwd ss _ _ rets h hK1 hn).imp_left i
      · cases h

theorem Map.body_bwd {ρ : X → E} {kret : List E → Prop} :
    ∀ (ss : List Stmt) (K : Nat) (rs : List (Cmd X)) (rets : List (Tm X)),
      m.body K ss rs rets = true → Cmd.SatListC C rd ρ rs → kret (rets.map (Tm.eval ρ)) →
      Stmt.HoldsList C rd (m.sig ρ) ss False kret
  | [], _, _, _, h, _, _ => by simp [Map.body] at h
  | s :: ss, K, rs, rets, h, hs, hk => by
    rw [Map.body, Bool.or_eq_true] at h
    rw [Stmt.HoldsList]
    rcases h with h | h
    · unfold Map.last at h
      split at h
      · rw [Bool.and_eq_true] at h
        rw [Stmt.Holds, show ∀ l : List V, l.map (m.sig ρ) = (l.map m.h).map (Tm.eval ρ) from
          fun l => (List.map_map ..).symm, Tm.eqbs_sound h.2]
        exact hk
      · cases h
    · split at h
      · rename_i p h1
        exact Map.stmt_bwd kret s _ _ _ _ _ h1 hs fun hr => Map.body_bwd ss _ _ rets h hr hk
      · cases h

omit [DecidableEq X] in
private theorem map_v_eval (ρ : X → E) (l : List X) : (l.map Tm.v).map (Tm.eval ρ) = l.map ρ := by
  rw [List.map_map]; rfl

/-! ## A body in pieces -/

/-- A list cut into pieces of the given lengths, and the rest. -/
def cutAt {α : Type} : List Nat → List α → List (List α)
  | [], l => [l]
  | c :: cs, l => l.take c :: cutAt cs (l.drop c)

theorem flatten_cutAt {α : Type} : ∀ (cs : List Nat) (l : List α), (cutAt cs l).flatten = l
  | [], l => by simp [cutAt]
  | c :: cs, l => by rw [cutAt, List.flatten_cons, flatten_cutAt cs, List.take_append_drop]

theorem length_cutAt {α : Type} :
    ∀ (cs : List Nat) (l : List α), (cutAt cs l).length = cs.length + 1
  | [], _ => rfl
  | _ :: cs, l => by rw [cutAt, List.length_cons, length_cutAt cs, List.length_cons]

/-- A piece of a body answers its commands exactly from the known values `K`, leaving those of
`Kc` known. -/
def Map.segOk (m : Map X) (K Kc : Nat) (ss : List Stmt) (rs : List (Cmd X)) : Bool :=
  match m.stmts K ss rs with
  | some (k, []) => k &&& Kc == Kc
  | _ => false

/-- A body in pieces against its commands in pieces: each piece but the last answers its commands
from the known values `K` (the first) or `Kc` (the others), leaving those of `Kc` known, and the
last ends the body, returning `rets`. -/
def Map.Pieces (m : Map X) (Kc : Nat) (rets : List (Tm X)) :
    Nat → List (List Stmt) → List (List (Cmd X)) → Prop
  | K, [ss], [rs] => m.body K ss rs rets = true
  | K, ss :: s' :: P, rs :: r' :: Q =>
      m.segOk K Kc ss rs = true ∧ Map.Pieces m Kc rets Kc (s' :: P) (r' :: Q)
  | _, _, _ => False

theorem Map.known_mono {σ : Val} {K Kc : Nat} (h : K &&& Kc = Kc) (hK : m.Known σ K) :
    m.Known σ Kc :=
  ⟨hK.1, fun k hk => hK.2 k (by
    rw [← h, Nat.testBit_and] at hk; exact ((Bool.and_eq_true _ _).mp hk).1)⟩

theorem Map.segOk_eq {K Kc : Nat} {ss : List Stmt} {rs : List (Cmd X)}
    (h : m.segOk K Kc ss rs = true) :
    ∃ k, m.stmts K ss rs = some (k, []) ∧ k &&& Kc = Kc := by
  unfold Map.segOk at h
  split at h
  exacts [⟨_, ‹_›, by simpa using h⟩, by cases h]

private theorem Map.pieces_fwd {σ : Val} {kret : List E → Prop} {Kc : Nat} {rets : List (Tm X)} :
    ∀ (K : Nat) (P : List (List Stmt)) (Q : List (List (Cmd X))), m.Pieces Kc rets K P Q →
      m.Known σ K → Stmt.HoldsList C rd σ P.flatten False kret →
      Cmd.SatListC C rd (m.rho σ) Q.flatten ∧ kret (rets.map (Tm.eval (m.rho σ)))
  | K, [ss], [rs], h, hK, hb => by
    rw [Map.Pieces] at h
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hb ⊢
    exact Map.body_fwd _ _ _ _ h hK hb
  | K, ss :: s' :: P, rs :: r' :: Q, h, hK, hb => by
    rw [Map.Pieces] at h
    obtain ⟨k, hs, hk⟩ := Map.segOk_eq h.1
    rw [List.flatten_cons, holdsList_append] at hb
    obtain ⟨hK', hn, i⟩ := Map.stmts_fwd kret ss _ _ _ _ _ hs hK hb
    obtain ⟨hr, hret⟩ := Map.pieces_fwd Kc _ _ h.2 (Map.known_mono hk hK') hn
    exact ⟨by rw [List.flatten_cons, Cmd.satListC_append]; exact ⟨i Cmd.satListC_nil, hr⟩, hret⟩
  | _, [], _, h, _, _ | _, _ :: _, [], h, _, _ | _, [_], _ :: _ :: _, h, _, _
  | _, _ :: _ :: _, [_], h, _, _ => by simp [Map.Pieces] at h

private theorem Map.pieces_bwd {ρ : X → E} {kret : List E → Prop} {Kc : Nat} {rets : List (Tm X)} :
    ∀ (K : Nat) (P : List (List Stmt)) (Q : List (List (Cmd X))), m.Pieces Kc rets K P Q →
      Cmd.SatListC C rd ρ Q.flatten → kret (rets.map (Tm.eval ρ)) →
      Stmt.HoldsList C rd (m.sig ρ) P.flatten False kret
  | K, [ss], [rs], h, hs, hk => by
    rw [Map.Pieces] at h
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hs ⊢
    exact Map.body_bwd _ _ _ _ h hs hk
  | K, ss :: s' :: P, rs :: r' :: Q, h, hs, hk => by
    rw [Map.Pieces] at h
    obtain ⟨k, hst, -⟩ := Map.segOk_eq h.1
    rw [List.flatten_cons, Cmd.satListC_append] at hs
    rw [List.flatten_cons, holdsList_append]
    exact Map.stmts_bwd kret ss _ _ _ _ _ hst hs.1 fun _ => Map.pieces_bwd Kc _ _ h.2 hs.2 hk
  | _, [], _, h, _, _ | _, _ :: _, [], h, _, _ | _, [_], _ :: _ :: _, h, _, _
  | _, _ :: _ :: _, [_], h, _, _ => by simp [Map.Pieces] at h

/-- `Map.Pieces` from its pieces read by index: the first from `K`, the others from `Kc`. -/
theorem Map.pieces_of {Kc : Nat} {rets : List (Tm X)} :
    ∀ (n K : Nat) (P : List (List Stmt)) (Q : List (List (Cmd X))), P.length = n + 1 →
      Q.length = n + 1 →
      (∀ i < n, m.segOk (if i = 0 then K else Kc) Kc (P.getD i []) (Q.getD i []) = true) →
      m.body (if n = 0 then K else Kc) (P.getD n []) (Q.getD n []) rets = true →
      m.Pieces Kc rets K P Q
  | 0, K, P, Q, hP, hQ, _, ht => by
    obtain ⟨ss, rfl⟩ := List.length_eq_one_iff.mp hP
    obtain ⟨rs, rfl⟩ := List.length_eq_one_iff.mp hQ
    rw [Map.Pieces]
    simpa using ht
  | n + 1, K, P, Q, hP, hQ, hs, ht => by
    match P, Q, hP, hQ with
    | ss :: s' :: P, rs :: r' :: Q, hP, hQ =>
      rw [Map.Pieces]
      exact ⟨by simpa using hs 0 (by omega), Map.pieces_of n Kc _ _ (by simpa using hP)
        (by simpa using hQ) (fun i hi => by simpa using hs (i + 1) (by omega)) (by simpa using ht)⟩
    | [], _, h, _ | [_], _, h, _ | _, [], _, h | _, [_], _, h => simp at h

/-! ## Owners at given values -/

/-- Each listed core value is the owner of the listed name. -/
def ownersAt (m : Map X) (pos : List (Nat × X)) : Bool :=
  pos.all fun p => match m.e p.1 with
    | (.v x, true) => decide (x = p.2)
    | _ => false

/-! ## Soundness of a check -/

/-- **A map that checks a core function's body in pieces makes it its reference function**: from
a valuation of the core values, the names' (their owners' words) satisfy the commands and give
the return words; the listed values own their names. The calls of the reference function name
their callees' relations under the core's call relation `C` (`hC`, by `ref_no_calls` for one
without calls). -/
theorem Map.pieces_fwd_at [Coded X] {f : Fn} {r : Func X} {K Kc : Nat}
    {P : List (List Stmt)} {Q : List (List (Cmd X))} {pos : List (Nat × X)}
    (hd : distinct m.ent 0 = true) (hu : m.uses 0 f.params = some K)
    (hp : f.params.map m.h = r.params.map .v) (hP : f.body = P.flatten) (hQ : r.body = Q.flatten)
    (hs : m.Pieces Kc r.rets K P Q) (hpos : ownersAt m pos = true) {σ : Val}
    {kret : List E → Prop} (hb : Stmt.HoldsList C rd σ f.body False kret)
    (hC : Cmd.CallsOk C rd r.body := by ref_no_calls) :
    f.params.map σ = r.params.map (m.rho σ) ∧ (∀ p ∈ pos, m.rho σ p.2 = σ (.n p.1)) ∧
      Cmd.SatList rd (m.rho σ) r.body ∧ kret (r.rets.map (Tm.eval (m.rho σ))) := by
  obtain ⟨hK, ep⟩ := Map.uses_fwd (σ := σ) hu
    ⟨fun _ _ => Map.rho_owner hd σ, fun k hk => by simp at hk⟩
  obtain ⟨hsat, hret⟩ := Map.pieces_fwd K P Q hs hK (hP ▸ hb)
  refine ⟨by rw [ep, hp, map_v_eval], fun p hp => ?_, (Cmd.satListC_iff _ hC).mp (hQ ▸ hsat),
    hret⟩
  have := List.all_eq_true.mp hpos p hp
  split at this
  · rename_i x he
    rw [← of_decide_eq_true this]
    exact Map.rho_owner hd σ he
  · cases this

/-- **A map that checks a core function's body in pieces makes its reference function the core
function's**: from a valuation of the names satisfying the commands, the core values' words (their
terms', `Map.sig`) satisfy the body and give the return words; the listed values take their
names' words. -/
theorem Map.pieces_bwd_at {f : Fn} {r : Func X} {K Kc : Nat}
    {P : List (List Stmt)} {Q : List (List (Cmd X))} {pos : List (Nat × X)}
    (hp : f.params.map m.h = r.params.map .v) (hP : f.body = P.flatten) (hQ : r.body = Q.flatten)
    (hs : m.Pieces Kc r.rets K P Q) (hpos : ownersAt m pos = true) {ρ : X → E}
    {kret : List E → Prop} (hsat : Cmd.SatList rd ρ r.body) (hret : kret (r.rets.map (Tm.eval ρ)))
    (hC : Cmd.CallsOk C rd r.body := by ref_no_calls) :
    f.params.map (m.sig ρ) = r.params.map ρ ∧ (∀ p ∈ pos, m.sig ρ (.n p.1) = ρ p.2) ∧
      Stmt.HoldsList C rd (m.sig ρ) f.body False kret := by
  refine ⟨?_, fun p hp => ?_,
    hP ▸ Map.pieces_bwd K P Q hs (hQ ▸ (Cmd.satListC_iff _ hC).mpr hsat) hret⟩
  · rw [← map_v_eval ρ r.params, ← hp, List.map_map]
    rfl
  · have := List.all_eq_true.mp hpos p hp
    show (m.e p.1).1.eval ρ = ρ p.2
    split at this
    · rename_i x he
      rw [he, ← of_decide_eq_true this]
      rfl
    · cases this

/-- **A map that checks a core function's body in pieces makes it its reference function**: the
same relation on the memory, the arguments and the return words. -/
theorem Map.pieces_sem_iff [Coded X] {f : Fn} {r : Func X} {K Kc : Nat}
    {P : List (List Stmt)} {Q : List (List (Cmd X))}
    (hd : distinct m.ent 0 = true) (hu : m.uses 0 f.params = some K)
    (hp : f.params.map m.h = r.params.map .v) (hP : f.body = P.flatten) (hQ : r.body = Q.flatten)
    (hs : m.Pieces Kc r.rets K P Q) (args rets : List E)
    (hC : Cmd.CallsOk C rd r.body := by ref_no_calls) :
    f.Sem C rd args rets ↔ r.Sem rd args rets := by
  unfold Fn.Sem Func.Sem
  constructor
  · rintro ⟨σ, rfl, hb⟩
    obtain ⟨ep, -, hsat, hret⟩ := Map.pieces_fwd_at (pos := []) hd hu hp hP hQ hs rfl hb hC
    exact ⟨_, ep.symm, hsat, hret⟩
  · rintro ⟨ρ, rfl, hsat, hret⟩
    obtain ⟨ep, -, hb⟩ :=
      Map.pieces_bwd_at (pos := []) (kret := (· = rets)) hp hP hQ hs rfl hsat hret hC
    exact ⟨m.sig ρ, ep, hb⟩

/-- `Map.checkC`'s parts: the owners distinct, the parameters read and named, the body checked. -/
theorem Map.checkC_parts [Coded X] {f : Fn} {r : Func X} (h : m.checkC f r = true) :
    distinct m.ent 0 = true ∧ ∃ K, m.uses 0 f.params = some K ∧
      f.params.map m.h = r.params.map .v ∧ m.body K f.body r.body r.rets = true := by
  unfold Map.checkC at h
  rw [Bool.and_eq_true] at h
  split at h
  · rename_i K hu
    rw [Bool.and_eq_true] at h
    exact ⟨h.1, K, hu, Tm.eqbs_sound h.2.1, h.2.2⟩
  · exact absurd h.2 (by simp)

/-- `Map.check`'s parts: no call, and `Map.checkC`. -/
theorem Map.check_parts [Coded X] {f : Fn} {r : Func X} (h : m.check f r = true) :
    Cmd.noCalls r.body = true ∧ m.checkC f r = true := by
  rwa [Map.check, Bool.and_eq_true] at h

/-- **A map that checks a core function makes it its reference function**, forward: a valuation
of the core values gives the names' (their owners' words); the listed values own their names. -/
theorem Map.checkC_fwd_at [Coded X] {f : Fn} {r : Func X} {pos : List (Nat × X)}
    (h : m.checkC f r = true) (hpos : ownersAt m pos = true) {σ : Val} {kret : List E → Prop}
    (hb : Stmt.HoldsList C rd σ f.body False kret)
    (hC : Cmd.CallsOk C rd r.body := by ref_no_calls) :
    f.params.map σ = r.params.map (m.rho σ) ∧ (∀ p ∈ pos, m.rho σ p.2 = σ (.n p.1)) ∧
      Cmd.SatList rd (m.rho σ) r.body ∧ kret (r.rets.map (Tm.eval (m.rho σ))) := by
  obtain ⟨hd, K, hu, hp, hb'⟩ := Map.checkC_parts h
  exact Map.pieces_fwd_at (Kc := 0) (P := [f.body]) (Q := [r.body]) hd hu hp (by simp) (by simp)
    hb' hpos hb hC

/-- **A map that checks a core function makes its reference function the core function's**,
backward: a valuation of the names gives the core values' (their terms' words). -/
theorem Map.checkC_bwd_at [Coded X] {f : Fn} {r : Func X} {pos : List (Nat × X)}
    (h : m.checkC f r = true) (hpos : ownersAt m pos = true) {ρ : X → E} {kret : List E → Prop}
    (hsat : Cmd.SatList rd ρ r.body) (hret : kret (r.rets.map (Tm.eval ρ)))
    (hC : Cmd.CallsOk C rd r.body := by ref_no_calls) :
    f.params.map (m.sig ρ) = r.params.map ρ ∧ (∀ p ∈ pos, m.sig ρ (.n p.1) = ρ p.2) ∧
      Stmt.HoldsList C rd (m.sig ρ) f.body False kret := by
  obtain ⟨-, K, -, hp, hb'⟩ := Map.checkC_parts h
  exact Map.pieces_bwd_at (Kc := 0) (P := [f.body]) (Q := [r.body]) hp (by simp) (by simp) hb' hpos
    hsat hret hC

/-- `Map.checkC_fwd_at` without calls. -/
theorem Map.check_fwd_at [Coded X] {f : Fn} {r : Func X} {pos : List (Nat × X)}
    (h : m.check f r = true) (hpos : ownersAt m pos = true) {σ : Val} {kret : List E → Prop}
    (hb : Stmt.HoldsList C rd σ f.body False kret) :
    f.params.map σ = r.params.map (m.rho σ) ∧ (∀ p ∈ pos, m.rho σ p.2 = σ (.n p.1)) ∧
      Cmd.SatList rd (m.rho σ) r.body ∧ kret (r.rets.map (Tm.eval (m.rho σ))) :=
  Map.checkC_fwd_at (Map.check_parts h).2 hpos hb (Cmd.callsOk_of_noCalls _ (Map.check_parts h).1)

/-- `Map.checkC_bwd_at` without calls. -/
theorem Map.check_bwd_at [Coded X] {f : Fn} {r : Func X} {pos : List (Nat × X)}
    (h : m.check f r = true) (hpos : ownersAt m pos = true) {ρ : X → E} {kret : List E → Prop}
    (hsat : Cmd.SatList rd ρ r.body) (hret : kret (r.rets.map (Tm.eval ρ))) :
    f.params.map (m.sig ρ) = r.params.map ρ ∧ (∀ p ∈ pos, m.sig ρ (.n p.1) = ρ p.2) ∧
      Stmt.HoldsList C rd (m.sig ρ) f.body False kret :=
  Map.checkC_bwd_at (Map.check_parts h).2 hpos hsat hret
    (Cmd.callsOk_of_noCalls _ (Map.check_parts h).1)

/-- **A map that checks a core function makes it its reference function**, calls included: the
same relation on the memory, the arguments and the return words, when the reference function's
calls name their callees' relations under `C`. -/
theorem Map.checkC_sem_iff [Coded X] {f : Fn} {r : Func X} (h : m.checkC f r = true)
    (args rets : List E) (hC : Cmd.CallsOk C rd r.body) :
    f.Sem C rd args rets ↔ r.Sem rd args rets := by
  obtain ⟨hd, K, hu, hp, hb⟩ := Map.checkC_parts h
  exact Map.pieces_sem_iff (Kc := 0) (P := [f.body]) (Q := [r.body]) hd hu hp (by simp) (by simp)
    hb args rets hC

/-- **A map that checks a core function makes it its reference function**: the same relation on
the memory, the arguments and the return words. -/
theorem Map.check_sem_iff [Coded X] {f : Fn} {r : Func X} (h : m.check f r = true)
    (args rets : List E) : f.Sem C rd args rets ↔ r.Sem rd args rets :=
  Map.checkC_sem_iff (Map.check_parts h).2 args rets
    (Cmd.callsOk_of_noCalls _ (Map.check_parts h).1)

omit [DecidableEq X] in
/-- A reference function's relation, its calls under the call relation `C` (`Cmd.SatListC`). -/
def Func.SemC (C : CallRel) (rd : Reader) (r : Func X) (args rets : List E) : Prop :=
  ∃ ρ : X → E, r.params.map ρ = args ∧ Cmd.SatListC C rd ρ r.body ∧ r.rets.map (Tm.eval ρ) = rets

/-- **A map that checks a core function makes it its reference function, under any call
relation**: the calls of both read as `C`. At `C = P.relN rd d` it unfolds a recursive function
one level (a loop's self-call). -/
theorem Map.checkC_semC_iff [Coded X] {f : Fn} {r : Func X} (h : m.checkC f r = true)
    (args rets : List E) : f.Sem C rd args rets ↔ r.SemC C rd args rets := by
  obtain ⟨hd, K, hu, hp, hb⟩ := Map.checkC_parts h
  unfold Fn.Sem Func.SemC
  constructor
  · rintro ⟨σ, rfl, hbody⟩
    obtain ⟨hK, ep⟩ := Map.uses_fwd (σ := σ) hu
      ⟨fun _ _ => Map.rho_owner hd σ, fun k hk => by simp at hk⟩
    obtain ⟨hsat, hret⟩ := Map.body_fwd _ _ _ _ hb hK hbody
    have e1 : f.params.map σ = r.params.map (m.rho σ) := by rw [ep, hp, map_v_eval]
    exact ⟨m.rho σ, e1.symm, hsat, hret⟩
  · rintro ⟨ρ, rfl, hsat, hret⟩
    refine ⟨m.sig ρ, ?_, Map.body_bwd _ _ _ _ hb hsat hret⟩
    rw [← map_v_eval ρ r.params, ← hp, List.map_map]
    rfl

end
end LeanVM.Guest.Ref
