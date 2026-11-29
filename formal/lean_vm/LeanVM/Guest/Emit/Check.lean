/-
  LeanVM.Guest.Emit.Check

  The per-function check of the verified emitter: the compiled code equals the emitted code, up
  to the operand order of `XOR` and `MUL`, the symbolic immediates resolved by the function's
  context; and the checks completeness and sharing add.
-/

module

public import LeanVM.Guest.Emit.Emit

/-!
# The emitter's checks

* `emitOk X cf A code`: one lockstep walk of `code` against `emit X cf A` (`lockstep`), each pair
  compared by `instrOk`: an `XOR` up to any permutation of its three cells (characteristic two), a
  `MUL` up to its two operands, a `SET` immediate against its symbolic form (`immOk`: a power of
  `g` through the context's `PowTree`, a function offset from the entry, a callee's entry by
  name), a slot read against the jump tables' base. An `EInstr.fail` matches nothing, so a choice
  the emitter rejects fails the check.
* `tablesOk X jt cf A`: the jump-table slots the emitted code reads hold the targets it assumes
  (`St.tbl`), against the program's table `Glob.jt`.
* `retOk cf C`: the body ends in a `ret`, every `ret` returns `C.nret` words (none in `main`), and
  `C.post` is empty.
* `entryOk cf C A`: the parameters at the cells from `2`, a loop helper's own frame pointer cell in
  its entry environment.
* `arityOk cf ss`: every call names a callee of `ss` of its arity.
* `freshOk X cf A`: the emitter met no freshness violation (`St.bad`): on every path, a cell is
  written once. A write is fresh (unwritten on every path); or a check of a word the instruction
  determines, into a cell written on every path (a `SET`'s constant, a `KECCAK`'s outputs, a
  `DEREF`'s frame side), or a `SET` an identical one dominates; an `XOR` or `MUL` writes at most
  one unwritten cell; a read cell is written on every path. A callee frame pointer and a table
  read's target are always fresh. A hinted value with no cell writes nothing. Completeness and
  sharing read it; soundness does not.

All three are `Bool`s the kernel decides per function (`decide +kernel`), their soundness proved
once (`Emit/Spec.lean` names the targets).
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

/-- A callee's entry pc, by name. -/
def entryOf (X : Ctx) (f : String) : Option ℕ := (X.entries.find? fun p ↦ p.1 == f).map (·.2)

/-- A `SET` immediate's limbs against its symbolic form. -/
noncomputable def immOk (X : Ctx) (k0 k1 : ℕ) : Imm → Bool
  | .lit a b => Nat.beq k0 a && Nat.beq k1 b
  | .gp e => Nat.beq k1 0 && gpOk X k0 e
  | .pc t => Nat.beq k1 0 && gpOk X k0 (Nat.add X.entry t)
  | .entry f => Nat.beq k1 0 && (match entryOf X f with
      | some e => gpOk X k0 e
      | none => false)
  | .halt => Nat.beq k1 0 && gpOk X k0 X.halt

/-- Equality of `DEREF` modes. -/
def modeEq : DerefMode → DerefMode → Bool
  | .cell, .cell => true
  | .pc, .pc => true
  | .fp, .fp => true
  | _, _ => false

/-- Equality of `KECCAK` output widths. -/
def outEq : KeccakOutputCells → KeccakOutputCells → Bool
  | .one, .one => true
  | .two, .two => true
  | .all, .all => true
  | _, _ => false

/-- **A compiled instruction against an emitted one.** -/
noncomputable def instrOk (X : Ctx) : OffsetInstruction → EInstr → Bool
  | .xor a b c, .xor x y z => perm3 a b c x y z
  | .mul a b c, .mul x y z =>
      Nat.beq c z && ((Nat.beq a x && Nat.beq b y) || (Nat.beq a y && Nat.beq b x))
  | .set o k0 k1, .set o' k => Nat.beq o o' && immOk X k0 k1 k
  | .deref o1 o2 o3 m, .deref p1 p2 p3 m' =>
      Nat.beq o1 p1 && Nat.beq o2 p2 && Nat.beq o3 p3 && modeEq m m'
  | .deref o1 o2 o3 m, .slot x first d =>
      Nat.beq o1 x && Nat.beq o2 (Nat.add X.tblBase first) && Nat.beq o3 d && modeEq m .cell
  | .jump a b c, .jump x y z => Nat.beq a x && Nat.beq b y && Nat.beq c z
  | .keccak m0 m1 m2 m3 t b8 cap out iO oO oc, .keccak n0 n1 n2 n3 t' b8' cap' out' iO' oO' oc' =>
      Nat.beq m0 n0 && Nat.beq m1 n1 && Nat.beq m2 n2 && Nat.beq m3 n3 && Nat.beq t t' &&
        Nat.beq b8 b8' && Nat.beq cap cap' && Nat.beq out out' && iO == iO' && oO == oO' && outEq oc oc'
  | _, _ => false

/-- The code against the emitted list, in lockstep, of one length. -/
noncomputable def lockstep (X : Ctx) : List OffsetInstruction → List EInstr → Bool
  | [], [] => true
  | i :: is, e :: es => instrOk X i e && lockstep X is es
  | _, _ => false

/-- **The emitter's check of one function**: its code is the emitted code. -/
noncomputable def emitOk (X : Ctx) (cf : Core.Fn) (A : Choices) (code : List OffsetInstruction) : Bool :=
  lockstep X code (emit X cf A)

/-- The pc a slot obligation's target names. -/
def slotTgt (X : Ctx) : Imm → Option ℕ
  | .pc t => some (Nat.add X.entry t)
  | .entry f => entryOf X f
  | _ => none

/-- **The jump-table slots** the emitted code reads hold the targets it assumes: slot `s` of the
program's table, keyed from the tables' base. -/
noncomputable def tablesOk (X : Ctx) (jt : Trie ℕ) (cf : Core.Fn) (A : Choices) : Bool :=
  (run X cf A).tbl.all fun p ↦ match slotTgt X p.2 with
    | some pc => getF jt (Nat.add X.tblBase p.1) == some pc
    | none => false

mutual
/-- Every `ret` of a block, its arms' included, returns `n` words. -/
def retsL (n : ℕ) : List Core.Stmt → Bool
  | [] => true
  | s :: ss => retsS n s && retsL n ss

/-- Every `ret` of a statement returns `n` words. -/
def retsS (n : ℕ) : Core.Stmt → Bool
  | .ret vs => Nat.beq vs.length n
  | .ite _ z m => retsL n z && retsL n m
  | .match_ _ arms => retsA n arms
  | _ => true

/-- Every `ret` of a `match`'s arms returns `n` words. -/
def retsA (n : ℕ) : List (List Core.Stmt) → Bool
  | [] => true
  | a :: as => retsL n a && retsA n as
end

/-- The block's last statement is a `ret`: it never falls through its end. -/
def lastRet : List Core.Stmt → Bool
  | [] => false
  | [.ret _] => true
  | [_] => false
  | _ :: s :: ss => lastRet (s :: ss)

/-- **The returns' check**: the body ends in a `ret`, every `ret` returns the certificate's number of
words (none in `main`), and the function has no bounds after (`Cert.post`), which the emitter does
not discharge: a function with them takes the local check (`runSound_of_localPass`). -/
def retOk (cf : Core.Fn) (C : Cert) : Bool :=
  lastRet cf.body && retsL C.nret cf.body && C.post.isEmpty && (!C.facts.fpOne || Nat.beq C.nret 0)

/-- **The entry's check**: the cells within the cells' tree (`indexDepth`), the parameters in the
cells from `2` (`runAt`), and a loop helper's own
frame pointer cell `A.fp0`, the scope's at entry, one its entry environment holds the frame pointer
(written by its caller). -/
noncomputable def entryOk (cf : Core.Fn) (C : Cert) (A : Choices) : Bool :=
  Nat.blt C.locs.length (2 ^ indexDepth) && C.locs.all (fun c ↦ Nat.blt (c + 1) (2 ^ indexDepth)) &&
  runAt (locTrieFrom C.locs 0 .nil) 2 cf.params &&
    (Nat.beq A.fp0 0 || (match (Exec.envOf C.facts.env).get A.fp0 with
      | some (.fpg 0) => true
      | _ => false))

/-- A callee among the signatures `ss` named `f` takes `na` arguments and returns `nr` words. -/
def sigIs (ss : List Sig) (f : String) (na nr : ℕ) : Bool :=
  ss.any fun s ↦ s.name == f && Nat.beq s.nargs na && Nat.beq s.nret nr

mutual
/-- Every call of a block, its arms' included, names a callee of `ss` of its arity. -/
def aritiesL (ss : List Sig) : List Core.Stmt → Bool
  | [] => true
  | s :: rest => aritiesS ss s && aritiesL ss rest

/-- A statement's calls name callees of `ss` of their arity. -/
def aritiesS (ss : List Sig) : Core.Stmt → Bool
  | .call f args rets => sigIs ss f args.length rets.length
  | .callIf _ f args => sigIs ss f args.length 0
  | .dispatch _ fs args rets => fs.all fun f ↦ sigIs ss f args.length rets.length
  | .ite _ z m => aritiesL ss z && aritiesL ss m
  | .match_ _ arms => aritiesA ss arms
  | _ => true

/-- A `match`'s arms' calls name callees of `ss` of their arity. -/
def aritiesA (ss : List Sig) : List (List Core.Stmt) → Bool
  | [] => true
  | a :: as => aritiesL ss a && aritiesA ss as
end

/-- **The calls' arities**: every call, conditional call and dispatch target names a callee among
`ss` (the certificate's callees' signatures) taking as many arguments and returning as many words
as the statement, which the emitter does not test and the callee's contract reads. -/
def arityOk (cf : Core.Fn) (ss : List Sig) : Bool := aritiesL ss cf.body

/-- A callee's contract that the emitter's calls establish: no bounds, memory or tagged tuples,
and no entry environment but a loop callee's own pointer at `2 + n`, the callee among `loops`
(whose calls store it, `loopOk`). -/
def calleeOk (loops : List String) (s : Sig) : Bool :=
  s.pre.isEmpty && s.mem.isEmpty && s.sem.isEmpty &&
    (s.env.isEmpty || (s.env == [(2 + s.nargs, .fpg 0)] && loops.contains s.name))

/-- **The callees' contracts**: each of the signatures `ss` one the emitter's calls establish. -/
def calleesOk (X : Ctx) (ss : List Sig) : Bool := ss.all (calleeOk X.loops)

/-- **Freshness** of the emitted code on every path (completeness's and sharing's). -/
noncomputable def freshOk (X : Ctx) (cf : Core.Fn) (A : Choices) : Bool := Nat.beq (run X cf A).bad 0

end
end LeanVM.Guest.Emit
