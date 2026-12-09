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
  `C.post` is empty if it returns none (the bounds after on return cells each `ret` tests, `postOk`).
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

/-- A callee's entry pc, by index. -/
def entryOf (X : Ctx) (f : FnId) : Option ℕ := (X.entries.find? fun p ↦ p.1 == f).map (·.2)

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

/-- Equality of `KECCAK` windows. -/
def kwinEq : KeccakWindow → KeccakWindow → Bool
  | .plain k, .plain k' => Nat.beq k.val k'.val
  | .padded k, .padded k' => Nat.beq k.val k'.val
  | _, _ => false

theorem kwinEq_eq {w w' : KeccakWindow} (h : kwinEq w w' = true) : w = w' := by
  cases w <;> cases w' <;> simp only [kwinEq, Nat.beq_eq, Bool.false_eq_true] at h
  · rw [Fin.ext h]
  · rw [Fin.ext h]

/-- Equality of `KECCAK` modes. -/
def kmodeEq : KeccakMode → KeccakMode → Bool
  | .cells i o c, .cells i' o' c' => i == i' && o == o' && outEq c c'
  | .window i d w, .window i' d' w' => i == i' && d == d' && kwinEq w w'
  | .place d w, .place d' w' => d == d' && kwinEq w w'
  | _, _ => false

theorem kmodeEq_eq {m m' : KeccakMode} (h : kmodeEq m m' = true) : m = m' := by
  cases m <;> cases m' <;>
    simp only [kmodeEq, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
  case cells.cells i o c i' o' c' =>
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    cases c <;> cases c' <;> first | rfl | exact absurd h Bool.false_ne_true
  case window.window => obtain ⟨⟨rfl, rfl⟩, h⟩ := h; rw [kwinEq_eq h]
  case place.place => obtain ⟨rfl, h⟩ := h; rw [kwinEq_eq h]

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
  | .keccak m0 m1 m2 m3 t b8 cap out mode, .keccak n0 n1 n2 n3 t' b8' cap' out' mode' =>
      Nat.beq m0 n0 && Nat.beq m1 n1 && Nat.beq m2 n2 && Nat.beq m3 n3 && Nat.beq t t' &&
        Nat.beq b8 b8' && Nat.beq cap cap' && Nat.beq out out' && kmodeEq mode mode'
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
words (none in `main`), and a function returning none has no bounds after (`Cert.post`): those of
one returning words each `ret` tests (`postOk`). -/
def retOk (cf : Core.Fn) (C : Cert) : Bool :=
  lastRet cf.body && retsL C.nret cf.body && (Nat.blt 0 C.nret || C.post.isEmpty) &&
    (!C.facts.fpOne || Nat.beq C.nret 0)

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

/-- A callee `f` among the signatures `ss` takes `na` arguments and returns `nr` words. -/
def sigIs (ss : List Sig) (f : FnId) (na nr : ℕ) : Bool :=
  ss.any fun s ↦ s.id == f && Nat.beq s.nargs na && Nat.beq s.nret nr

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

/-- A callee's contract that the emitter's calls establish: its bounds, bounds on memory and tagged
tuples the context's (`preOf`, `memOf`, `semOf`, which every call tests, `semCallOk`), its bounds after the
context's (`postOf`, which every call files, `filePost`), and no entry environment but a loop
callee's own pointer at `2 + n`, the callee among the loop callees (whose calls store it,
`loopOk`). -/
def calleeOk (X : Ctx) (s : Sig) : Bool :=
  preOf X s.id == s.pre && postOf X s.id == s.post && memOf X s.id == s.mem && semOf X s.id == s.sem &&
    (s.env.isEmpty || (s.env == [(2 + s.nargs, .fpg 0)] && X.loops.contains s.id))

/-- **The callees' contracts**: each of the signatures `ss` one the emitter's calls establish. -/
def calleesOk (X : Ctx) (ss : List Sig) : Bool := ss.all (calleeOk X)

/-- A cut that knows something the emitter's tests read: bounds on memory or tagged tuples. The
context lists only these (`Ctx.cuts`), so that `cutsOk` walks no other cut's statements. -/
def cutKnows (c : Check.Cut) : Bool := !(c.known.isEmpty && c.knownIf.isEmpty && c.sems.isEmpty)

/-- The emitter's state where a cut starts: no chain or tail call pending, the block's frame
addresses written, at most at the cut's offset `J`. -/
noncomputable def cutEnd (J : ℕ) (st : St) : Bool :=
  st.chain.isEmpty && !st.tail && fasOk st st.fas && Nat.ble st.pc J

/-- **The cuts' offsets**: each cut's statements before it (`start`) end, run from the entry, at
most at its offset `J`, nothing pending, so that the code from `J` on is past them, where the
emitter's tests read the cut's facts (`cutsAt`). -/
noncomputable def cutsOk (X : Ctx) (cf : Core.Fn) (A : Choices) : Bool :=
  X.cuts.all fun c ↦ cutEnd c.J
    (emitL X (locTrieFrom A.locs 0 .nil) A.fs cf.params.length (cf.body.take c.start)
      (init cf.params.length X.main A.fp0 A.sites))

theorem need_cutEnd {J : ℕ} {b : Bool} {w : ℕ} {st : St} : cutEnd J (need b w st) = true →
    st.chain.isEmpty = true ∧ (!st.tail) = true ∧ fasOk st st.fas = true := by
  cases b <;> exact fun h ↦ by
    simp only [cutEnd, Bool.and_eq_true] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

theorem need_chain {b : Bool} {w : ℕ} {st : St} : (need b w st).chain = st.chain := by cases b <;> rfl
theorem need_tail {b : Bool} {w : ℕ} {st : St} : (need b w st).tail = st.tail := by cases b <;> rfl
theorem need_fasOk {b : Bool} {w : ℕ} {st : St} : fasOk (need b w st) (need b w st).fas = fasOk st st.fas := by
  cases b <;> rfl

theorem emitL_nil' {X : Ctx} {loc : Trie ℕ} {fs np : ℕ} (st : St) :
    emitL X loc fs np [] st = need (fasOk st st.fas) 48 (need (st.chain.isEmpty && !st.tail) 45 st) := by
  simp only [emitL]

/-- **A block's run ending with nothing pending is a prefix of any longer block's run**: its end
tests pass (`cutEnd`), so the block's statements are walked as the longer block's first. -/
theorem emitL_append {X : Ctx} {loc : Trie ℕ} {fs np J : ℕ} : ∀ (a b : List Core.Stmt) (st : St),
    cutEnd J (emitL X loc fs np a st) = true → emitL X loc fs np (a ++ b) st = emitL X loc fs np b (emitL X loc fs np a st)
  | [], b, st, h => by
    rw [emitL_nil'] at h ⊢
    obtain ⟨h1, h2, h3⟩ := need_cutEnd h
    rw [need_chain] at h1
    rw [need_tail] at h2
    rw [need_fasOk] at h3
    have h12 : (st.chain.isEmpty && !st.tail) = true := by rw [h1, h2]; rfl
    rw [h12, h3]
    rfl
  | s :: a, b, st, h => by
    simp only [List.cons_append, emitL] at h ⊢
    exact emitL_append a b _ h

/-- **Freshness** of the emitted code on every path (completeness's and sharing's). -/
noncomputable def freshOk (X : Ctx) (cf : Core.Fn) (A : Choices) : Bool := Nat.beq (run X cf A).bad 0

end
end LeanVM.Guest.Emit
