/-
  LeanVM.Compiler.Complete.ApartN

  The temporaries' cells of a placed function and its calling convention's, checked in one walk of the placed body and
  one of the core body.
-/

module

public import LeanVM.Compiler.Complete.Cells
public import LeanVM.Compiler.Kernel.Prim
public import LeanVM.Compiler.PlaceTable

/-!
# Temporaries apart, by two walks

The check of `tmpsApartB` and of the cells of parameters, returned values and frame runs, for the kernel. It takes three
numbers, which need no trust:

* `T`: bit `c` says that cell `c` is a temporary's;
* `P`: bit `c` says that a temporary is read through the pointer in cell `c`;
* `I`: 32 bits a cell, the index of the value the frame runs have there.

`opsW` walks placed statements and `coreW` core ones. Both carry `M`, the temporaries' cells met, refuse a cell met
twice, and hand the last `M` to `k`; `0` is a refusal. Everything else is a test against `T`, `P` or `I` that changes no
state. The bits an instruction asks of `T` are joined before the test. A shift of `T` stays inside the term that asks
for it: as an argument of a function it would be hashed by its low bits, which are mostly `0`.
-/

namespace LeanVM.Compiler.Apart

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Compiler

@[expose] public section

/-! ## Tests of a cell -/

/-- `x` is even: no temporary's cell among those whose shifts of `T` are joined in `x`. -/
noncomputable def off (x : ℕ) : Bool := Nat.beq (Nat.land x 1) 0
noncomputable def on (x : ℕ) : Bool := Nat.beq (Nat.land x 1) 1

/-- The union of the shifts `f a`. -/
noncomputable def orL {α : Type} (f : α → ℕ) (l : List α) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ r => Nat.lor (f a) r) l

section
variable (T P I : ℕ) (t : PlaceTable)

/-- Cell `c`, a temporary's, met. -/
noncomputable def meet (c M : ℕ) (k : ℕ → ℕ) : ℕ :=
  ife (off (Nat.shiftRight M c)) (natSeqK (Nat.lor M (Nat.shiftLeft 1 c)) k) 0

/-! ## The placed body -/

/-- The shifts of `T` by the cells `l`. -/
noncomputable def cells (l : List Cell) : ℕ := orL (Nat.shiftRight T) l

/-- An instruction: a temporary's cell only as the target of a load at offset `0` through a cell of `P` that is no
temporary's, and no cell of `P` the pointer of a store of the frame pointer. -/
noncomputable def opW (o : LOp) (M : ℕ) (k : ℕ → ℕ) : ℕ :=
  LOp.rec (motive := fun _ => ℕ)
    (fun a b _ => ife (off (Nat.lor (Nat.shiftRight T a) (Nat.shiftRight T b))) (k M) 0)
    (fun _ _ _ _ => k M)
    (fun o _ => ife (off (Nat.shiftRight T o)) (k M) 0)
    (fun a b c => ife (off (Nat.lor (Nat.lor (Nat.shiftRight T a) (Nat.shiftRight T b)) (Nat.shiftRight T c))) (k M) 0)
    (fun a b c => ife (off (Nat.lor (Nat.lor (Nat.shiftRight T a) (Nat.shiftRight T b)) (Nat.shiftRight T c))) (k M) 0)
    (fun p j d m => LeanVM.Semantics.DerefMode.rec (motive := fun _ => ℕ)
      (ife (off (Nat.lor (Nat.shiftRight T p) (Nat.shiftRight T d))) (k M)
        (ife (band (Nat.beq j 0) (band (off (Nat.shiftRight T p)) (on (Nat.shiftRight P p)))) (meet d M k) 0))
      (ife (off (Nat.lor (Nat.shiftRight T p) (Nat.shiftRight T d))) (k M) 0)
      (ife (off (Nat.lor (Nat.lor (Nat.shiftRight T p) (Nat.shiftRight P p)) (Nat.shiftRight T d))) (k M) 0) m)
    (fun a b c => ife (off (Nat.lor (Nat.lor (Nat.shiftRight T a) (Nat.shiftRight T b)) (Nat.shiftRight T c))) (k M) 0)
    (fun x _ d => ife (off (Nat.lor (Nat.shiftRight T x) (Nat.shiftRight T d))) (k M) 0)
    (fun m0 m1 m2 m3 tail b8 cap out x0 x1 f =>
      ife (band (off (Nat.lor (Nat.lor (Nat.lor (Nat.shiftRight T m0) (Nat.shiftRight T m1))
          (Nat.lor (Nat.shiftRight T m2) (Nat.shiftRight T m3))) (Nat.shiftRight T b8)))
        (band (Nat.beq (Nat.land (Nat.lor (Nat.shiftRight T tail) (Nat.shiftRight T cap)) 15) 0)
          (band (Nat.beq (Nat.land (Nat.lor (Nat.shiftRight T x0) (Nat.shiftRight T x1)) 3) 0)
            (Nat.beq (Nat.mod (Nat.shiftRight T out) (Nat.shiftLeft 1 (keccakOutCount f))) 0)))) (k M) 0)
    o

/-- A statement's jump on `one` or `c` and what it sets. -/
noncomputable def five (a b c d e : ℕ) : Bool :=
  off (Nat.lor (Nat.lor (Nat.shiftRight T a) (Nat.shiftRight T b))
    (Nat.lor (Nat.lor (Nat.shiftRight T c) (Nat.shiftRight T d)) (Nat.shiftRight T e)))

/-- What a walk is: the cells met before, and what to do with those met after. -/
abbrev W : Type := ℕ → (ℕ → ℕ) → ℕ

noncomputable def wOp (_ : List LHint) (o : LOp) : W := fun M k => opW T P o M k
noncomputable def wIte (_ : List LHint) (c bd sfp : Cell) (_ : List PStmt) (els : Bool) (ed one : Cell) (_ : List PStmt)
    (z n : W) : W := fun M k =>
  ife (off (Nat.lor (Nat.lor (Nat.shiftRight T c) (Nat.shiftRight T bd)) (Nat.shiftRight T sfp)))
    (z M fun M => Bool.rec (motive := fun _ => ℕ) (k M)
      (ife (off (Nat.lor (Nat.shiftRight T ed) (Nat.shiftRight T one))) (n M k) 0) els) 0
noncomputable def wChain (_ : List LHint) (join x entry one sfp : Cell) (_ : List ℕ) (_ : List (List (List PStmt)))
    (s : W) : W := fun M k => ife (five T join x entry one sfp) (s M k) 0
/-- A call's cells, the pointer `nfp` of its frame no temporary's pointer. -/
noncomputable def wCall (_ : List LHint) (c : CallSite) : W := fun M k =>
  CallSite.rec (motive := fun _ => ℕ) (fun _ nfp entry oc args rets _ _ =>
    ife (off (Nat.lor (Nat.lor (Nat.lor (Nat.shiftRight T nfp) (Nat.shiftRight P nfp))
      (Nat.lor (Nat.shiftRight T entry) (Nat.shiftRight T oc))) (Nat.lor (cells T args) (cells T rets)))) (k M) 0) c
noncomputable def wNext (_ : List LHint) (_ : FnId) (nfp entry oc one : Cell) (args : List Cell)
    (_ : List (ℕ × ℕ × ℕ × ℕ)) : W := fun M k =>
  ife (off (Nat.lor (Nat.lor (Nat.lor (Nat.shiftRight T nfp) (Nat.shiftRight T entry))
    (Nat.lor (Nat.shiftRight T oc) (Nat.shiftRight T one))) (cells T args))) (k M) 0
noncomputable def wDisp (_ : List LHint) (_ : List FnId) (nfp join x entry one : Cell) (_ : ℕ) (args rets : List Cell) :
    W := fun M k =>
  ife (band (five T nfp join x entry one) (off (Nat.lor (Nat.shiftRight P nfp)
    (Nat.lor (cells T args) (cells T rets)))))
    (k M) 0
noncomputable def wRet (_ : List LHint) (one : Cell) : W := fun M k => ife (off (Nat.shiftRight T one)) (k M) 0
noncomputable def wHalt (_ : List LHint) (one dest : Cell) : W := fun M k =>
  ife (off (Nat.lor (Nat.shiftRight T one) (Nat.shiftRight T dest))) (k M) 0
noncomputable def wNil : W := fun M k => k M
noncomputable def wCons {α β : Type} (_ : α) (_ : β) (a b : W) : W := fun M k => a M fun M => b M k

noncomputable def stmtW (s : PStmt) : W :=
  PStmt.rec (motive_1 := fun _ => W) (motive_2 := fun _ => W) (motive_3 := fun _ => W) (motive_4 := fun _ => W)
    (wOp T P) (wIte T) (wChain T) (wCall T P) (wNext T) (wDisp T P) (wRet T) (wHalt T)
    wNil wCons wNil wCons wNil wCons s
/-- **The walk of a placed block.** -/
noncomputable def opsW (b : List PStmt) : W :=
  PStmt.rec_1 (motive_1 := fun _ => W) (motive_2 := fun _ => W) (motive_3 := fun _ => W) (motive_4 := fun _ => W)
    (wOp T P) (wIte T) (wChain T) (wCall T P) (wNext T) (wDisp T P) (wRet T) (wHalt T)
    wNil wCons wNil wCons wNil wCons b
/-- The walk of a stage's arms. -/
noncomputable def armsW (b : List (List PStmt)) : W :=
  PStmt.rec_3 (motive_1 := fun _ => W) (motive_2 := fun _ => W) (motive_3 := fun _ => W) (motive_4 := fun _ => W)
    (wOp T P) (wIte T) (wChain T) (wCall T P) (wNext T) (wDisp T P) (wRet T) (wHalt T)
    wNil wCons wNil wCons wNil wCons b
noncomputable def stagesW (b : List (List (List PStmt))) : W :=
  PStmt.rec_2 (motive_1 := fun _ => W) (motive_2 := fun _ => W) (motive_3 := fun _ => W) (motive_4 := fun _ => W)
    (wOp T P) (wIte T) (wChain T) (wCall T P) (wNext T) (wDisp T P) (wRet T) (wHalt T)
    wNil wCons wNil wCons wNil wCons b

/-! ## The core body -/

/-- The 64 codes of leaf `i`. -/
noncomputable def leaf (i : ℕ) : ℕ := Option.rec (motive := fun _ => ℕ) 0 (fun w => w) (t.get i)
/-- `t.code k`. The leaf's number is evaluated first: the kernel then finds the leaf in its cache. -/
noncomputable def codeK (k : ℕ) : ℕ :=
  natSeqK (Nat.shiftRight k 6) fun i =>
    Nat.land (Nat.shiftRight (leaf t i) (Nat.mul 40 (Nat.land k 63))) 1099511627775
noncomputable def codeV (v : V) : ℕ := V.rec (motive := fun _ => ℕ) (fun _ _ k => codeK t k) v
/-- `codeV`, `0` for a value that is no `val k`. -/
noncomputable def codeC (v : V) : ℕ :=
  V.rec (motive := fun _ => ℕ) (fun p g k => List.rec (motive := fun _ => ℕ)
    (Nat.rec (motive := fun _ => ℕ) (codeK t k) (fun _ _ => 0) g) (fun _ _ _ => 0) p) v
/-- `T` shifted by the cell of the place of `v`, `0` for a value of no place. -/
noncomputable def at_ (v : V) : ℕ := Nat.shiftRight T (Nat.land (codeV t v) 1048575)
noncomputable def vals (vs : List V) : ℕ := orL (at_ T t) vs

/-- A temporary: in a cell of `T` not met yet. -/
noncomputable def tmpW (v : V) (M : ℕ) (k : ℕ → ℕ) : ℕ :=
  natSeqK (codeC t v) fun c => ife (band (on (Nat.shiftRight T c)) (Nat.ble c 1048575)) (meet c M k) 0

/-- A value of a frame run: if in a cell, `I` has its index there. -/
noncomputable def runOk (v : V) : Bool :=
  V.rec (motive := fun _ => Bool) (fun _ _ i =>
    Nat.rec (motive := fun _ => Bool) true (fun m _ => Bool.rec (motive := fun _ => Bool) true
      (Nat.beq (Nat.land (Nat.shiftRight I (Nat.mul 32 (Nat.succ m))) 4294967295) i) (Nat.ble (Nat.succ m) 1048575))
      (codeK t i)) v
noncomputable def allB {α : Type} (p : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ r => band (p a) r) l

/-- The values are in the cells from `c` on, none a temporary's. -/
noncomputable def fromW (vs : List V) (c : ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun v _ r c =>
    band (Nat.beq (codeC t v) c) (band (off (Nat.shiftRight T c)) (band (Nat.ble c 1048575) (r (Nat.succ c))))) vs c

noncomputable def three (a b c : V) : Bool := off (Nat.lor (Nat.lor (at_ T t a) (at_ T t b)) (at_ T t c))

noncomputable def atomW (a : Atom) (M : ℕ) (k : ℕ → ℕ) : ℕ :=
  Atom.rec (motive := fun _ => ℕ)
    (fun d _ => ife (off (at_ T t d)) (k M) 0)
    (fun d a b => ife (three T t d a b) (k M) 0)
    (fun d a b => ife (three T t d a b) (k M) 0)
    (fun d s => ife (off (Nat.lor (at_ T t d) (at_ T t s))) (k M) 0)
    (fun d p _ => ife (off (Nat.lor (at_ T t d) (at_ T t p))) (k M) 0)
    (fun a b => ife (off (Nat.lor (at_ T t a) (at_ T t b))) (k M) 0)
    (fun x i p => ife (three T t x i p) (k M) 0)
    (fun x y t1 t2 z => ife (three T t x y z) (tmpW T t t1 M fun M => tmpW T t t2 M k) 0)
    (fun a b => ife (off (Nat.lor (at_ T t a) (at_ T t b))) (k M) 0)
    (fun i o _ => ife (off (Nat.lor (vals T t i) (vals T t o))) (k M) 0)
    (fun p r => ife (band (off (Nat.lor (at_ T t p) (vals T t r))) (allB (runOk I t) r)) (k M) 0)
    (fun h => ife (off (vals T t (Core.Memory.hintUses h))) (k M) 0)
    (fun x p => ife (off (at_ T t p)) (tmpW T t x M k) 0)
    a

variable (r : ℕ)

noncomputable def cAtom (a : Atom) : W := fun M k => atomW T I t a M k
noncomputable def cIte (c : V) (_ _ : List Stmt) (z n : W) : W := fun M k =>
  ife (off (at_ T t c)) (z M fun M => n M k) 0
noncomputable def cMatch (x : V) (_ : List (List Stmt)) (a : W) : W := fun M k => ife (off (at_ T t x)) (a M k) 0
noncomputable def cCall (_ : FnId) (a b : List V) : W := fun M k =>
  ife (off (Nat.lor (vals T t a) (vals T t b))) (k M) 0
noncomputable def cCallIf (c : V) (_ : FnId) (a : List V) : W := fun M k =>
  ife (off (Nat.lor (at_ T t c) (vals T t a))) (k M) 0
noncomputable def cDisp (x : V) (_ : List FnId) (a b : List V) : W := fun M k =>
  ife (off (Nat.lor (at_ T t x) (Nat.lor (vals T t a) (vals T t b)))) (k M) 0
noncomputable def cRet (vs : List V) : W := fun M k => ife (fromW T t vs r) (k M) 0

noncomputable def coreS (s : Stmt) : W :=
  Stmt.rec (motive_1 := fun _ => W) (motive_2 := fun _ => W) (motive_3 := fun _ => W)
    (cAtom T I t) (cIte T t) (cMatch T t) (cCall T t) (cCallIf T t) (cDisp T t) (cRet T t r) wNil wCons wNil wCons s
/-- **The walk of a core block**, the words of a `ret` from cell `r` on. -/
noncomputable def coreW (b : List Stmt) : W :=
  Stmt.rec_1 (motive_1 := fun _ => W) (motive_2 := fun _ => W) (motive_3 := fun _ => W)
    (cAtom T I t) (cIte T t) (cMatch T t) (cCall T t) (cCallIf T t) (cDisp T t) (cRet T t r) wNil wCons wNil wCons b
/-- The walk of a `match`'s arms. -/
noncomputable def coreA (b : List (List Stmt)) : W :=
  Stmt.rec_2 (motive_1 := fun _ => W) (motive_2 := fun _ => W) (motive_3 := fun _ => W)
    (cAtom T I t) (cIte T t) (cMatch T t) (cCall T t) (cCallIf T t) (cDisp T t) (cRet T t r) wNil wCons wNil wCons b

end

/-! ## The places -/

/-- 64 lanes of 40 bits, each `1`. -/
def lanes : ℕ := (2 ^ 2560 - 1) / (2 ^ 40 - 1)

/-- `h` or one of its shifts by `1` to `19`. -/
noncomputable def smear (h : ℕ) : ℕ :=
  natSeqK (Nat.shiftRight h 1) fun a => natSeqK (Nat.lor a (Nat.shiftRight a 1)) fun a =>
    natSeqK (Nat.lor a (Nat.shiftRight a 2)) fun a => natSeqK (Nat.lor a (Nat.shiftRight a 4)) fun a =>
      Nat.lor (Nat.lor a (Nat.shiftRight a 8)) (Nat.shiftRight a 11)

/-- No code of a leaf is a cell shifted by `g^0`: where bit 20 of a lane is `1`, one of the 19 above it is. -/
noncomputable def leafOk (w : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.land (Nat.shiftRight w 20) lanes) (smear (Nat.shiftRight w 20)))
    (Nat.land (Nat.shiftRight w 20) lanes)

noncomputable def noShiftT (t : PlaceTable) : Bool :=
  Trie.rec (motive := fun _ => Bool) true
    (fun v _ _ l r => band (Option.rec (motive := fun _ => Bool) true (fun w => leafOk w) v) (band l r)) t

/-! ## The whole check -/

/-- What is asked beside the two walks: `np` parameters, `nr` returned words. -/
noncomputable def headOk (T : ℕ) (t : PlaceTable) (ps : List V) (r nr : ℕ) : Bool :=
  band (Nat.beq (Nat.land T 3) 0) (band (off (Nat.shiftRight T (Nat.add r nr))) (band (fromW T t ps 2) (noShiftT t)))

/-- The walk goes from the cells `M` met to `M'`. -/
noncomputable def goes (w : W) (M M' : ℕ) : Bool := Nat.beq (w M Nat.succ) (Nat.succ M')

/-- `l.take n`, by the recursor. -/
noncomputable def takeR {α : Type} (l : List α) (n : ℕ) : List α :=
  List.rec (motive := fun _ => ℕ → List α) (fun _ => [])
    (fun x _ r n => Nat.rec (motive := fun _ => List α) [] (fun m _ => x :: r m) n) l n

noncomputable def len {α : Type} (l : List α) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ r => Nat.succ r) l

/-- The cell of the first returned word of a function of parameters `ps`. -/
noncomputable def retAt (ps : List V) : ℕ := Nat.add 2 (len ps)

/-- **The check of function `tf`**, its places the table `t`, its placed body `b`. -/
noncomputable def apartB (T P I : ℕ) (t : PlaceTable) (tf : TracedFn) (b : List PStmt) : Bool :=
  band (headOk T t tf.core.params (retAt tf.core.params) tf.rets)
    (band (goes (opsW T P b) 0 T) (goes (coreW T I t (retAt tf.core.params) tf.core.body) 0 T))

end
end LeanVM.Compiler.Apart
