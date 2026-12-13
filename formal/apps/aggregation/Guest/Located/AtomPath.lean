/-
  Guest.Located.AtomPath

  A core atom's position in a function's body, the pc of its `KECCAK`, and when its path takes it.
-/

module

public import Guest.Glob
public import Guest.CoreLemmas

/-!
# Atom positions

`AtomPath`: a top-level statement `t`, and if it is a `match`, atom `i` of its arm `a`. `atomAt f p` is
the atom there; `TakenAt σ f p` says the path under `σ` takes the arm; `PathOk f p` that every
statement before it is one whose run the walk follows (no `ret`, no frame address, no conditional
call at the top level of its block), and a `match` has fewer than `2^32` arms.

`pcAt f p` is the pc of the `KECCAK` instruction of a `KECCAK` atom at `p`: the emitter puts one
`KECCAK` per `KECCAK` atom in pre-order and no other (`Emit/Emit.lean`), so it is the `m`-th of the
code, `m` the `KECCAK` atoms before `p` (`keccakSerial`).
-/

namespace LeanVM.Guest.Located

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core
open Common.Parameters

@[expose] public section

/-- **A core atom's position**: top-level statement `t`; if it is a `match`, atom `i` of arm `a`. A
top-level atom has `a = i = 0`. -/
structure AtomPath where
  t : ℕ
  a : ℕ
  i : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- The atom of `body` at `p`. -/
def atomAtL (body : List Stmt) (p : AtomPath) : Option Atom :=
  match body[p.t]? with
  | some (.atom x) => bif Nat.beq p.a 0 && Nat.beq p.i 0 then some x else none
  | some (.match_ _ arms) =>
    match arms[p.a]? with
    | some arm =>
      match arm[p.i]? with
      | some (.atom x) => some x
      | _ => none
    | none => none
  | _ => none

/-- The atom of function `f` at `p`. -/
noncomputable def atomAt (f : FnId) (p : AtomPath) : Option Atom := atomAtL (coreOf f).body p

/-- **The path under `σ` takes `p`'s arm**: a `match` at `p.t` selects arm `p.a`. -/
def TakenAtL (body : List Stmt) (σ : Val) (p : AtomPath) : Prop :=
  match body[p.t]? with
  | some (.match_ x _) => σ x = ofK (addressOfIndex p.a)
  | _ => True

/-- `TakenAtL` in function `f`. -/
noncomputable def TakenAt (σ : Val) (f : FnId) (p : AtomPath) : Prop := TakenAtL (coreOf f).body σ p

/-- A statement the walk follows at the top level of its block: no `ret` at any depth, no frame
address, no conditional call. -/
def topOk : Stmt → Bool
  | .atom (.frameAddr _ _) => false
  | .callIf _ _ _ => false
  | s => Stmt.noRet s

/-- Every statement of a block is `topOk`. -/
def topOkL (ss : List Stmt) : Bool := ss.all topOk

/-- **Every statement before `p` is followed**: the top-level ones before `p.t`, and in a `match`,
the arm's before `p.i`. -/
def PathOkL (body : List Stmt) (p : AtomPath) : Bool :=
  topOkL (body.take p.t) &&
    match body[p.t]? with
    | some (.match_ _ arms) => topOkL ((arms.getD p.a []).take p.i) && Nat.blt arms.length 4294967296
    | _ => true

/-- `PathOkL` in function `f`. -/
noncomputable def PathOk (f : FnId) (p : AtomPath) : Prop := PathOkL (coreOf f).body p = true

/-- The frame cell of value `v` of function `f`. -/
noncomputable def locOf (f : FnId) (v : V) : ℕ := (certOf f).locs.getD v.idx 0

/-! ## Counting `KECCAK`s -/

/-- An atom's `KECCAK`s. -/
def nKAtom : Atom → ℕ
  | .keccak .. => 1
  | _ => 0

mutual
/-- A statement's `KECCAK` atoms, at any depth. -/
def nKS : Stmt → ℕ
  | .atom a => nKAtom a
  | .ite _ z n => nKL z + nKL n
  | .match_ _ arms => nKA arms
  | _ => 0

/-- A block's `KECCAK` atoms. -/
def nKL : List Stmt → ℕ
  | [] => 0
  | s :: ss => nKS s + nKL ss

/-- Arms' `KECCAK` atoms. -/
def nKA : List (List Stmt) → ℕ
  | [] => 0
  | a :: as => nKL a + nKA as
end

/-- **The `KECCAK` atoms before `p`** in pre-order. -/
def keccakSerial (body : List Stmt) (p : AtomPath) : ℕ :=
  nKL (body.take p.t) +
    match body[p.t]? with
    | some (.match_ _ arms) => nKA (arms.take p.a) + nKL ((arms.getD p.a []).take p.i)
    | _ => 0

/-- A `KECCAK` instruction. -/
def isKeccakI : OffsetInstruction → Bool
  | .keccak .. => true
  | _ => false

/-- The `KECCAK` instructions of a code. -/
def nKI (code : List OffsetInstruction) : ℕ := (code.filter isKeccakI).length

/-- **The offset of the `m`-th `KECCAK` instruction** of `code` (from `0`), its length if none. -/
def keccakPos : List OffsetInstruction → ℕ → ℕ
  | [], _ => 0
  | ins :: is, m =>
    bif isKeccakI ins then
      (match m with
       | 0 => 0
       | m + 1 => keccakPos is m + 1)
    else keccakPos is m + 1

/-- **The pc of the `KECCAK` of a `KECCAK` atom at `p`** of function `f`. -/
noncomputable def pcAt (f : FnId) (p : AtomPath) : ℕ :=
  (fnOf f).entryPc + keccakPos (fnOf f).code (keccakSerial (coreOf f).body p)

/-! ## Lemmas -/

theorem nKL_append : ∀ a b : List Stmt, nKL (a ++ b) = nKL a + nKL b
  | [], _ => by simp [nKL]
  | s :: a, b => by simp only [List.cons_append, nKL, nKL_append a b]; omega

theorem nKA_take_succ : ∀ (arms : List (List Stmt)) (e : ℕ), e < arms.length →
    nKA (arms.take (e + 1)) = nKA (arms.take e) + nKL (arms.getD e [])
  | [], _, h => absurd h (by simp)
  | a :: as, 0, _ => by simp [nKA]
  | a :: as, e + 1, h => by
    simp only [List.take_succ_cons, nKA, List.getD_cons_succ]
    rw [nKA_take_succ as e (by simpa using h)]
    omega

theorem nKI_cons (ins : OffsetInstruction) (is : List OffsetInstruction) :
    nKI (ins :: is) = (bif isKeccakI ins then 1 else 0) + nKI is := by
  unfold nKI
  cases h : isKeccakI ins <;> simp [h, Nat.add_comm]

/-- **The `KECCAK` at offset `pc`, `m` before it, is the `m`-th.** -/
theorem keccakPos_eq : ∀ (code : List OffsetInstruction) (pc m : ℕ) (ins : OffsetInstruction),
    code[pc]? = some ins → isKeccakI ins = true → nKI (code.take pc) = m → keccakPos code m = pc
  | [], _, _, _, h, _, _ => by simp at h
  | c :: cs, 0, m, ins, h, hk, hm => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.take_zero, nKI, List.filter_nil, List.length_nil] at hm
    subst hm
    simp [keccakPos, hk]
  | c :: cs, pc + 1, m, ins, h, hk, hm => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.take_succ_cons, nKI_cons] at hm
    cases hc : isKeccakI c
    · simp only [hc, Bool.cond_false, Nat.zero_add] at hm
      simp only [keccakPos, hc, Bool.cond_false]
      rw [keccakPos_eq cs pc m ins h hk hm]
    · simp only [hc, Bool.cond_true] at hm
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [keccakPos, hc, Bool.cond_true]
      rw [keccakPos_eq cs pc m' ins h hk (by omega)]

theorem topOkL_append (a b : List Stmt) : topOkL (a ++ b) = (topOkL a && topOkL b) := by
  simp [topOkL, List.all_append]

/-- A shorter prefix of a followed block is followed. -/
theorem topOkL_take {ss : List Stmt} {n n' : ℕ} (hn : n ≤ n') (h : topOkL (ss.take n') = true) :
    topOkL (ss.take n) = true := by
  have : ss.take n = (ss.take n').take n := by rw [List.take_take, Nat.min_eq_left hn]
  rw [this]
  unfold topOkL at h ⊢
  exact List.all_eq_true.mpr fun s hs ↦ List.all_eq_true.mp h s (List.mem_of_mem_take hs)

/-- **`PathOk` from one check of the function's top level up to `T`** and the arm's prefix. -/
theorem pathOkL_of {body : List Stmt} {T : ℕ} (hT : topOkL (body.take T) = true) {p : AtomPath} (ht : p.t ≤ T)
    (ha : (match body[p.t]? with
      | some (.match_ _ arms) => topOkL ((arms.getD p.a []).take p.i) && Nat.blt arms.length 4294967296
      | _ => true) = true) : PathOkL body p = true := by
  unfold PathOkL
  rw [topOkL_take ht hT, Bool.true_and]
  exact ha

end

end LeanVM.Guest.Located
