module

public import ProverAsm.Bus.X64.Sort.QsL.Cuts

/-!
# The edges of a Lomuto `quicksort`

An edge into a cut `B` sets `B`'s ghosts from the leaf's state `S` (`σOf`): a ghost a register of `B` holds, that
register's value; a region's base ghost that an alias of `B` names, the alias's value under those, less its offset;
a ghost a frame word of `B` holds, the word the leaf wrote there, if it wrote one. The monomorphs keep their values in
different registers; `σOf` reads them from the target cut, so one definition serves them all.
-/

namespace ProverAsm.Bus.X64.Sort.QsL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A register of a leaf. -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- The word a leaf wrote at offset `o` of the frame, if it wrote one there. -/
def fw (S : SState) (o : Nat) : Option Sym :=
  match findWrite 0 o S.mem with
  | some (v, 0) => some v
  | _ => none

/-- `x` with the ghosts `σ` gives substituted. -/
def substG (σ : List (Nat × Sym)) : Sym → Sym
  | .var j => sv σ j
  | .bin op w a b => .bin op w (substG σ a) (substG σ b)
  | .un op w a => .un op w (substG σ a)
  | x => x

/-- A sum of ghosts and literals, which `substG` substitutes whole. -/
def substOk : Sym → Bool
  | .var _ | .lit _ => true
  | .bin _ _ a b => substOk a && substOk b
  | .un _ _ a => substOk a
  | _ => false

/-- `x - o`. -/
def lessOff (x : Sym) (o : Int) : Sym :=
  if o = 0 then x else .bin .add .W64 x (.lit (((-o) % 2 ^ 64).toNat))

/-- The ghosts of `B`'s registers, from the leaf `S`. -/
def σRegs (B : Cut2) (S : SState) : List (Nat × Sym) :=
  B.regs.filterMap fun p => match p.2 with
    | .var j => if 18 ≤ j then some (j, rg S p.1) else none
    | _ => none

/-- The region bases `B`'s aliases name, under `σ`. -/
def σAls (B : Cut2) (σ : List (Nat × Sym)) : List (Nat × Sym) :=
  B.aliases.filterMap fun a => match B.rs[a.2.1]? with
    | some (b, _) => if a.2.1 ≠ 0 ∧ 18 ≤ b ∧ (σ.lookup b).isNone then some (b, lessOff (substG σ a.1) a.2.2)
      else none
    | none => none

/-- The ghosts of `B`'s frame words the leaf `S` wrote (a word it did not write keeps its ghost). -/
def σWords (B : Cut2) (S : SState) : List (Nat × Sym) :=
  B.words.filterMap fun w => match w.v with
    | .var j => if w.r = 0 ∧ 18 ≤ j then (fw S w.off).map (j, ·) else none
    | _ => none

/-- **An edge's ghosts** into `B` from the leaf `S`, but the call's results `ex`. -/
def σOf (B : Cut2) (S : SState) (ex : List Nat := []) : List (Nat × Sym) :=
  let σ := (σRegs B S ++ σWords B S).filter fun q => !ex.contains q.1
  σ ++ σAls B σ

/-- The bytes a leaf from `A` may write: the frame and `A`'s writable regions. -/
def limOf (A : Cut2) : List (Nat × Nat × Nat) :=
  (A.rs.zipIdx.filterMap fun (p, r) =>
    if r = 0 then some (0, 0, p.2 - 8) else if A.ro.contains r then none else some (r, 0, p.2))

end

end ProverAsm.Bus.X64.Sort.QsL
