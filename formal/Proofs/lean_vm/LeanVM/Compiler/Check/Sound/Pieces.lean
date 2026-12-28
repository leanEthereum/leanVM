/-
  LeanVM.Compiler.Check.Sound.Pieces

  The soundness check of a function in pieces: what is evaluated.
-/

module

public import LeanVM.Compiler.Check.Sound.Check
public import LeanVM.Core.Renumber
public import LeanVM.Compiler.PlaceTable

/-!
# The soundness check of a function in pieces: what is evaluated

The windows of places (`Win`, `winOk`, `rRec`), the facts between two pieces (`Known`, `hasFacts`) and the end of a
piece (`pieceEnd`). The theorems are in `Sound/PiecesSound.lean`.
-/

namespace LeanVM.Compiler.CheckT

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Compiler LeanVM.Compiler.CheckS

@[expose] public section

/-! ## Places -/

/-- The codes (`PlaceTable.code`) of the values from `lo`, a multiple of 64, 40 bits each in `t`: `n` leaves of the
table side by side. -/
structure Win where
  lo : Nat
  n : Nat
  t : Nat

/-- Leaf `i` of the table, `0` where there is none. -/
def leafAt (tab : PlaceTable) (i : Nat) : Nat :=
  match tab.get i with
  | none => 0
  | some w => w

def leavesOk (tab : PlaceTable) (t j : Nat) : Nat → Bool
  | 0 => true
  | i + 1 => Nat.beq (leafAt tab (Nat.add j i)) (Nat.mod (Nat.shiftRight t (Nat.mul 2560 i)) (Nat.pow 2 2560)) &&
      leavesOk tab t j i

/-- The window holds the table's leaves, compared whole. -/
def winOk (tab : PlaceTable) (w : Win) : Bool :=
  match w with
  | ⟨lo, n, t⟩ => Nat.beq (Nat.mul 64 (Nat.div lo 64)) lo && (Nat.blt t (Nat.pow 2 (Nat.mul 2560 n)) &&
      leavesOk tab t (Nat.div lo 64) n)

/-- The code of value `k` in the windows, the last first: one comparison a window. -/
noncomputable def winD (ws : List Win) (k : Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Bool.rec (motive := fun _ => Nat) ih
    (Nat.land (Nat.shiftRight w.t (Nat.mul 40 (Nat.sub k w.lo))) 1099511627775) (Nat.ble w.lo k)) ws

/-- The lookup the check reads. The generator writes it out for the windows of a module, `R = rRec ws` by the kernel:
`rRec` itself walks the list at each value. -/
noncomputable def rRec (ws : List Win) : V → Nat := fun v =>
  V.rec (motive := fun _ => Nat) (fun p t k => List.rec (motive := fun _ => Nat)
    (Nat.rec (motive := fun _ => Nat) (winD ws k) (fun _ _ => 0) t) (fun _ _ _ => 0) p) v

/-! ## Facts -/

/-- Facts as data: the defined cells, and the loads by pointer cell, offset and cell. -/
structure Known where
  defs : List (Nat × Fact)
  loads : List (Nat × Nat × Nat)

def defsF : List (Nat × Fact) → Trie Fact
  | [] => .nil
  | x :: xs => (defsF xs).set x.1 x.2

def loadsF : List (Nat × Nat × Nat) → Trie (Trie Cell)
  | [] => .nil
  | x :: xs => match x with
      | (p, off, o) => (loadsF xs).set p ((((loadsF xs).get p).getD .nil).set off o)

/-- The facts a piece starts from. -/
def Known.facts (K : Known) : Facts := ⟨defsF K.defs, loadsF K.loads⟩

def factEq : Fact → Fact → Bool
  | .const a b c, .const a' b' c' => Nat.beq a a' && (Nat.beq b b' && Nat.beq c c')
  | .xor a b, .xor a' b' => Nat.beq a a' && Nat.beq b b'
  | .mul a b, .mul a' b' => Nat.beq a a' && Nat.beq b b'
  | .self, .self => true
  | .atSelf, .atSelf => true
  | .frame, .frame => true
  | _, _ => false

/-- The facts of a path have those of `K`. -/
def hasFacts (f : Facts) (K : Known) : Bool :=
  (K.defs.all fun x => match f.defs.get x.1 with
    | some y => factEq x.2 y
    | none => false) &&
  K.loads.all fun x => match f.loads.get x.1 with
    | some t => (match t.get x.2.1 with
        | some o => Nat.beq o x.2.2
        | none => false)
    | none => false

/-! ## Pieces -/

/-- The arms of a `match`. -/
def armsT : Stmt → List (List Stmt)
  | .match_ _ arms => arms
  | _ => []

/-- What the check of a piece ends with: only instructions left, and the facts of `k`. -/
def pieceEnd (W : Nat) (k : Known) : Cont := fun ps f =>
  skipT W ps f fun ps f => (match ps with
    | [] => true
    | _ :: _ => false) && hasFacts f k

/-- What the check asks of the head of a chain. -/
def headOk (ctx : Ctx) (F : Places) (f : Facts) (x : V) (lx one sfp : Cell) : Bool :=
  cellIs F f x lx && (isSelf f ctx.isMain sfp && isOne f one)

end
end LeanVM.Compiler.CheckT
