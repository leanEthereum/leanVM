/-
  LeanVM.Compiler.Check.Complete.Fast.Prim

  The state of the fast check, on packed tables and bit sets.
-/

module

public import LeanVM.Compiler.Check.Complete.Check
public import LeanVM.Compiler.Check.Complete.Fast.Tab
public import LeanVM.Compiler.Kernel.Prim
public import LeanVM.Compiler.PlaceTable

/-!
# The state of the fast check

`FSt` is `CSt` for the kernel. The places and the instruction defining each cell are read from packed tables given with
the function; a write sets one bit where the table has the instruction, else goes to the maps of `CSt`. Nothing is asked
of the instruction table. `Rel.lean` proves each primitive its `CheckC` counterpart.
-/

namespace LeanVM.Compiler.CheckC.Fast

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Compiler.Complete

@[expose] public section

local infixr:35 " &. " => band
local infixr:30 " |. " => bor
local notation:max "!. " b:40 => bnot b

local syntax:lead (name := fif) "fif " term " then " term " else " term : term
local macro_rules | `(term| fif $c then $t else $e) => `(ife $c $t $e)

/-! ## Sets

As `Kernel.bit` has them, the low 64 bits changed by every operation. -/

/-- `X` with its low 64 bits changed by `r`. -/
noncomputable def stir (X r : Nat) : Nat := Nat.xor X (Nat.mod r 18446744073709551557)
/-- The union. -/
noncomputable def un (A B : Nat) : Nat := stir (Nat.lor A B) B
/-- The intersection. -/
noncomputable def it (A B : Nat) : Nat := stir (Nat.land A B) (Nat.xor A B)
/-- `S` with `c`. -/
noncomputable def ins (S c : Nat) : Nat := un S (Nat.shiftLeft 1 (Nat.add c 64))
/-- The sets are disjoint. -/
noncomputable def dj (A B : Nat) : Bool := Nat.beq (Nat.shiftRight (Nat.land A B) 64) 0

/-! ## Tables -/

/-- The leaf at `i`. -/
noncomputable def T.get (t : T) (i : Nat) : Nat :=
  T.rec (motive := fun _ => Nat → Nat) (fun n _ => n)
    (fun _ _ l r i => natSeqK (Nat.shiftRight i 1) fun h => ife (Nat.beq (Nat.land i 1) 0) (l h) (r h)) t i

/-- Entry `i` of a table of entries of `w` bits, `m` the number of `w` ones. -/
noncomputable def T.at (t : T) (w m i : Nat) : Nat :=
  Nat.land (Nat.shiftRight (t.get (Nat.shiftRight i 8)) (Nat.mul w (Nat.land i 255))) m

/-- `k i y` on the index and the place's code `y` of a value named by its index alone, else `z`: `z` for no place. The
code is that of `PlaceTable`: a cell, or a cell and its shift plus one above the low 20 bits. -/
noncomputable def pl {β : Type} (P : PlaceTable) (v : V) (z : β) (k : Nat → Nat → β) : β :=
  V.rec (motive := fun _ => β) (fun p t i => List.rec (motive := fun _ => β)
    (Nat.rec (motive := fun _ => β) (Nat.rec (motive := fun _ => β) z (fun m _ => k i (Nat.succ m)) (P.code i))
      (fun _ _ => z) t) (fun _ _ _ => z) p) v

/-- The cell of a shifted place's code. -/
noncomputable def base (y : Nat) : Nat := Nat.land y 1048575
/-- Its shift. -/
noncomputable def shift (y : Nat) : Nat := Nat.pred (Nat.shiftRight y 20)

/-- The code of an instruction on the cells of codes `x`, `y`: tag `t`. -/
noncomputable def enc (t x y : Nat) : Nat := Nat.lor (Nat.shiftLeft (Nat.lor x (Nat.shiftLeft y 20)) 3) t

/-- The code at a cell. -/
noncomputable def Tabs.at (tb : Tabs) (n : Nat) : Nat :=
  Tabs.rec (motive := fun _ => Nat) (fun c _ => c.at 68 295147905179352825855 n) tb

/-- The limbs of the constant `p`, 64 bits each. -/
noncomputable def Tabs.wat (tb : Tabs) (p : Nat) : Nat :=
  Tabs.rec (motive := fun _ => Nat) (fun _ w => Nat.land (Nat.shiftRight (w.get (Nat.shiftRight p 5))
    (Nat.mul 192 (Nat.land p 31))) 6277101735386680763835789423207666416102355444464034512895) tb

/-- The definition an instruction code gives, `z` if none: tag `0` a product, `1` a constant of one limb, `2` a sum, `3`
the frame pointer, `5` a constant of several limbs. -/
noncomputable def ddef (tb : Tabs) (x : Nat) (z : Option Def) : Option Def :=
  natSeqK (Nat.land x 7) fun t => natSeqK (Nat.shiftRight x 3) fun p =>
    ife (Nat.beq t 1) (some (.const p 0 0))
      (ife (Nat.beq t 3) (some .fpw)
        (ife (Nat.beq t 5) (some (.const (Nat.land (tb.wat p) 18446744073709551615)
            (Nat.land (Nat.shiftRight (tb.wat p) 64) 18446744073709551615) (Nat.shiftRight (tb.wat p) 128)))
        (ife (Nat.beq t 0) (some (.mul (Nat.land p 1048575) (Nat.shiftRight p 20)))
          (ife (Nat.beq t 2) (some (.xor (Nat.land p 1048575) (Nat.shiftRight p 20))) z))))

/-! ## The state -/

/-- `CSt` with the cells `F` whose instruction is the table's, `tb` the table, `D` and `R` what is not in it. -/
structure FSt where
  W : Nat
  L : Nat
  K : Nat
  F : Nat
  D : NMap Def
  R : NMap (List (Nat × Nat))
  tb : Tabs
  deriving Inhabited

/-- What the walk reads of the function, the places a table. -/
structure FEnv where
  P : PlaceTable
  size : Nat
  id : FnId
  nargs : Nat
  reg : FnId → Bool
  shared : List (List FnId × Nat)
  kcs : List (Nat × Nat × Nat × Nat)

/-- How a block leaves (`Res`). -/
inductive FRes where
  | ret
  | fall (st : FSt) (ps : List PStmt)
  deriving Inhabited

noncomputable def FSt.at (st : FSt) (n : Nat) : Nat := st.tb.at n

noncomputable def cellV (e : FEnv) (v : V) : Option Nat :=
  pl e.P v none fun _ y => ife (Nat.blt 1048575 y) none (some y)

noncomputable def FSt.known (st : FSt) (v : V) : Bool :=
  V.rec (motive := fun _ => Bool) (fun p t i => List.rec (motive := fun _ => Bool)
    (band (Nat.beq t 0) (bit st.K i)) (fun _ _ _ => false) p) v

noncomputable def canon (v : V) : Bool :=
  V.rec (motive := fun _ => Bool)
    (fun p t _ => List.rec (motive := fun _ => Bool) (Nat.beq t 0) (fun _ _ _ => false) p) v

noncomputable def kc (e : FEnv) (st : FSt) (v : V) : Option Nat := ife (st.known v) (cellV e v) none

noncomputable def fr (e : FEnv) (st : FSt) (n : Nat) : Bool := ife (bit st.W n) false (Nat.blt n e.size)

noncomputable def FSt.wr (st : FSt) (n : Nat) : FSt :=
  match st with
  | ⟨W, L, K, F, D, R, tb⟩ => natSeqK (ins W n) fun W => natSeqK (ins L n) fun L => ⟨W, L, K, F, D, R, tb⟩

noncomputable def FSt.know (st : FSt) (v : V) : FSt :=
  match st with
  | ⟨W, L, K, F, D, R, tb⟩ => natSeqK (ins K v.idx) fun K => ⟨W, L, K, F, D, R, tb⟩

noncomputable def FSt.runs (st : FSt) (M N : Nat) : FSt :=
  match st with
  | ⟨W, L, K, F, D, R, tb⟩ => natSeqK (un W M) fun W => natSeqK (un L M) fun L => natSeqK (un K N) fun K =>
    ⟨W, L, K, F, D, R, tb⟩

/-- The cell `n` is defined by `d`, whose code is `x`; `ok`: the code gives `d` back. If the table has another code, the
cell leaves `F`, for `dget` to read `D`; a load's code stays, `ddef` having no definition for it. -/
noncomputable def FSt.dfx (st : FSt) (n x : Nat) (ok : Bool) (d : Def) : FSt :=
  match st with
  | ⟨W, L, K, F, D, R, tb⟩ => ife (ok &. Nat.beq (tb.at n) x)
      (natSeqK (ins F n) fun F => ⟨W, L, K, F, D, R, tb⟩)
      (natSeqK (ife (bit F n &. !. (Nat.beq (Nat.land (tb.at n) 7) 4)) (Nat.xor F (Nat.shiftLeft 1 (Nat.add n 64))) F)
        fun F => ⟨W, L, K, F, D.insert n d, R, tb⟩)

/-- The code `c` is that of the constant of limbs `x`, `y`, `z`. -/
noncomputable def isWide (tb : Tabs) (c x y z : Nat) : Bool :=
  Nat.beq (Nat.land c 7) 5 &. (natSeqK (tb.wat (Nat.shiftRight c 3)) fun w =>
    Nat.beq (Nat.land w 18446744073709551615) x &.
      (Nat.beq (Nat.land (Nat.shiftRight w 64) 18446744073709551615) y &. Nat.beq (Nat.shiftRight w 128) z))

noncomputable def small (a b : Nat) : Bool := Nat.blt (Nat.lor a b) 1048576

noncomputable def FSt.df (st : FSt) (n : Nat) (d : Def) : FSt :=
  match d with
  | .const x y z => ife (Nat.beq (Nat.lor y z) 0) (st.dfx n (Nat.add (Nat.mul x 8) 1) true (.const x 0 0))
      (natSeqK (st.at n) fun c => st.dfx n c (isWide st.tb c x y z) (.const x y z))
  | .xor a b => st.dfx n (enc 2 a b) (small a b) (.xor a b)
  | .mul a b => st.dfx n (enc 0 a b) (small a b) (.mul a b)
  | .fpw => st.dfx n 3 true .fpw

/-- The definition of the cell `n`. -/
noncomputable def FSt.dget (st : FSt) (n : Nat) : Option Def :=
  ife (bit st.F n) (ddef st.tb (st.at n) (st.D.get? n)) (st.D.get? n)

noncomputable def FSt.ld (st : FSt) (n p off : Nat) : FSt :=
  match st with
  | ⟨W, L, K, F, D, R, tb⟩ => ife (Nat.blt p 1048576 &. Nat.beq (tb.at n) (enc 4 p off))
      (natSeqK (ins F n) fun F => ⟨W, L, K, F, D, R, tb⟩)
      (match R.get? n with
       | some l => ⟨W, L, K, F, D, R.insert n ((p, off) :: l), tb⟩
       | none => ⟨W, L, K, F, D, R.insert n [(p, off)], tb⟩)

/-- The cell `n` holds the load of `p` past `off`. -/
noncomputable def loaded (st : FSt) (n p off : Nat) : Bool :=
  ((bit st.F n &. Nat.blt p 1048576) &. Nat.beq (st.at n) (enc 4 p off)) |.
    (match st.R.get? n with
     | some l => isLoad p off l
     | none => false)

noncomputable def isConst (st : FSt) (n x y z : Nat) : Bool :=
  match st.dget n with
  | some (.const x1 y1 z1) => Nat.beq x1 x &. (Nat.beq y1 y &. Nat.beq z1 z)
  | _ => false

noncomputable def isOne (st : FSt) (n : Nat) : Bool := (bit st.F n &. Nat.beq (st.at n) 9) |. isConst st n 1 0 0

/-- The cell holds the frame pointer (`main`, at frame `0`: `1`). -/
noncomputable def isFp (e : FEnv) (st : FSt) (n : Nat) : Bool :=
  (bit st.F n &. Nat.beq (st.at n) 3) |.
  match st.dget n with
  | some .fpw => true
  | some (.const x y z) => Nat.beq e.id 1 &. (Nat.beq x 1 &. (Nat.beq y 0 &. Nat.beq z 0))
  | _ => false

/-- `mat` on the fast state. -/
noncomputable def mat (st : FSt) (stop : Nat → Bool) (s : Nat) (n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false) (fun _ r x acc =>
    ife (stop x) (Nat.blt s 1048576 &. Nat.beq acc (gpowBits s))
      (match st.dget x with
       | some (.mul a c) =>
         match st.dget c with
         | some (.const c0 c1 c2) =>
           Nat.beq c1 0 &. (Nat.beq c2 0 &. natSeqK (Parameters.mulN acc c0) fun acc => r a acc)
         | _ => false
       | _ => false)) n

/-- `offs` of a known value whose place has the code `y`. -/
noncomputable def offsY (st : FSt) (y x : Nat) : Option Nat :=
  ife (Nat.blt y 1048576) (ife (Nat.beq y x) (some 0) none)
    (natSeqK (base y) fun n => natSeqK (shift y) fun s =>
      ife (Nat.beq n x) (some s) (ife (mat st (Nat.beq n) s matFuel x 1) (some 0) none))

noncomputable def offs (e : FEnv) (st : FSt) (v : V) (x : Nat) : Option Nat :=
  pl e.P v none fun i y => ife (bit st.K i) (offsY st y x) none

/-- The cell `x` holds the known value `v`. -/
noncomputable def atCell (e : FEnv) (st : FSt) (v : V) (x : Nat) : Bool :=
  pl e.P v false fun i y => bit st.K i &. match offsY st y x with
    | some s => Nat.beq s 0
    | none => false

/-- `v` is known, its place the cell `n`. -/
noncomputable def inCell (e : FEnv) (st : FSt) (v : V) (n : Nat) : Bool :=
  pl e.P v false fun i y => bit st.K i &. (Nat.blt y 1048576 &. Nat.beq y n)

/-- The definition of the cell `c` satisfies `p`. -/
noncomputable def hitAt (st : FSt) (c : Nat) (p : Def → Bool) : Bool :=
  match st.dget c with
  | some x => p x
  | none => false

/-- What `drain` does before `k`: `sk` skips a statement taken with the one before it. -/
noncomputable def drainK {β : Type} (e : FEnv) (k : FSt → List PStmt → β) (l : List PStmt) : Bool → FSt → β :=
  List.rec (motive := fun _ => Bool → FSt → β) (fun _ st => k st [])
    (fun s ps r sk st => ife sk (r false st) (match s with
      | .op _ o =>
        (match o with
        | .set c v => (match v with
          | .const x y z => ife (fr e st c) (r false ((st.wr c).df c (.const x y z))) (k st (s :: ps))
          | _ => k st (s :: ps))
        | .xor a b c => ife (fr e st c &. (bit st.L a &. bit st.L b)) (r false ((st.wr c).df c (.xor a b)))
            (k st (s :: ps))
        | .mul a b c => ife (fr e st c &. (bit st.L a &. bit st.L b)) (r false ((st.wr c).df c (.mul a b)))
            (k st (s :: ps))
        | .deref q o1 o2 m => (match m with
          | .fp => ife (Nat.beq o1 0 &. Nat.beq o2 0)
            (match ps with
            | .op _ (.deref q1 o3 d .cell) :: _ =>
              ife (Nat.beq o3 0 &. (Nat.beq q1 q &. (Nat.beq d (Nat.succ q) &. (fr e st q &. fr e st (Nat.succ q)))))
                (r true (((st.wr q).wr (Nat.succ q)).df (Nat.succ q) .fpw)) (k st (s :: ps))
            | _ => k st (s :: ps)) (k st (s :: ps))
          | _ => k st (s :: ps))
        | _ => k st (s :: ps))
      | _ => k st (s :: ps))) l

noncomputable def drain (e : FEnv) (st : FSt) (ps : List PStmt) : FSt × List PStmt :=
  drainK e (fun st ps => (st, ps)) ps false st

end
end LeanVM.Compiler.CheckC.Fast
