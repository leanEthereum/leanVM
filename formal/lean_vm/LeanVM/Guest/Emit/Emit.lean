/-
  LeanVM.Guest.Emit.Emit

  The verified emitter: a core IR function and its allocation choices to symbolic bytecode, as
  the Rust compiler lowers it.
-/

module

public import LeanVM.Guest.Emit.Types

/-!
# The emitter

`emit X cf A` lowers the core function `cf` at the choices `A` (`Emit/Types.lean`) to a list of
`EInstr`, one walk over the body (`emitL`, `emitS`, `emitArms`) threading a state `St`: the next
offset, the output (last first), the sites not yet consumed, the scope, the jump-table obligations
and the freshness bookkeeping. Every statement consumes one site, in pre-order.

The lowering of each statement is the compiler's (`crates/zkdsl_compiler/src/lower.rs`,
`lower/call.rs`, after `opt.rs`), over the cells the choices give:

* atoms (`emitAtom`): `const` a `SET` (`form 1`: pooled, nothing, an identical `SET` dominating);
  `add` an `XOR a b d`, `mul` a `MUL a b d` (`form 1`: interned, nothing, an identical one
  dominating); `copy` nothing on one cell, else `MUL s one d`; `load` and `touch` a `DEREF`;
  `assertEq` nothing on one cell, else `XOR a b zero`; `assertNe` `MUL x inv p` and `SET p 1`
  (`form 1`: the other order); `rangeCheck` `DEREF x 0 t1`, `MUL y x k`, `DEREF y 0 t2`;
  `assertInK` `JUMP zero a b`; `keccak` one `KECCAK`; `frameAddr` `SET y g^e` and `MUL fp y p`;
  hints nothing (they write their destinations, for freshness).
* `ite` (`lower_if`): `SET b (pc tB)`, `JUMP c b fp`, the zero block, then, the nonzero block not
  empty, `SET e (pc tJ)`, `JUMP one e fp` and the nonzero block at `tB`; the join at `tJ` (`tB`
  when the nonzero block is empty).
* `match_` (`lower_match_dispatch`): `SET join (pc tJ)`, the slot read into `entry`,
  `JUMP one entry fp`, each arm (slot `first + j` holding its offset) ending with
  `JUMP one join fp` but the last. Chained `match`es are not lowered yet: the plan's track A.
* `call` (`lower_call`): `SET entry`, the arguments stored through the callee frame pointer `nfp`
  (hinted), `form` bit `1` (a loop callee) its own pointer stored at `2 + n`, the return
  registers written by `DEREF .fp` / `.pc`, `JUMP one entry nfp`, the returns loaded; its other
  bits ignored, since its continuation runs in this frame (only a conditional call tail-calls).
* `callIf`: `form` bit `4` a conditional call (`call` on the condition, no returns); else the loop
  tail (`lower_call`'s `tail` branch, after `opt.rs`): `SET scale g^fs`, `MUL fp scale nfp`, the
  `mid` plumbing, `SET entry`, the arguments stored into the next frame unless the cell already is
  the next frame's (`fs + 2 + k`), the frame pointer and return registers, `JUMP c entry nfp`.
* `dispatch` (`lower_dispatched_call`): the arguments stored, `DEREF nfp 1 0 .fp`, `SET join`,
  `DEREF nfp 0 join`, the slot read, `JUMP one entry nfp`, the returns loaded at the join.
* `ret` (`lower_return`): the returned values copied into the return area unless already there,
  the `mid` plumbing, `JUMP one 0 1`; `main` halts, `SET d halt`, `JUMP one d one`.

Every claim of the choices the lowering relies on (a jump's target offset, a dominating cell)
is tested where it is reached, and a failed test emits `EInstr.fail`, which matches no
instruction (`Emit/Check.lean`). Written for the kernel: raw `Nat` operations, one dispatch per
statement, the output accumulated in reverse.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

/-! ## Bitsets and scope -/

/-- Bit `c` of `w`. -/
def bit (w c : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight w c) 1) 1

/-- `w` with bit `c` set. -/
def setb (w c : ℕ) : ℕ := Nat.lor w (Nat.shiftLeft 1 c)

/-- A cell is named: `0` stands for none. -/
def has (c : ℕ) : Bool := Nat.blt 0 c

/-- Equality of immediates. -/
def Imm.beq : Imm → Imm → Bool
  | .lit a b, .lit c d => Nat.beq a c && Nat.beq b d
  | .gp a, .gp b => Nat.beq a b
  | .pc a, .pc b => Nat.beq a b
  | .entry f, .entry g => f == g
  | .halt, .halt => true
  | _, _ => false

/-- A `SET o k` dominates. -/
noncomputable def availSet (sc : Scope) (o : ℕ) (k : Imm) : Bool :=
  match getF sc.avail o with
  | some (.set o' k') => Nat.beq o o' && Imm.beq k k'
  | _ => false

/-- An `XOR` of `d, a, b` in some order, filed under `d`, dominates. -/
noncomputable def availXor (sc : Scope) (d a b : ℕ) : Bool :=
  match getF sc.avail d with
  | some (.xor x y z) => perm3 x y z a b d
  | _ => false

/-- A `MUL` writing `d = a · b` dominates. -/
noncomputable def availMul (sc : Scope) (d a b : ℕ) : Bool :=
  match getF sc.avail d with
  | some (.mul x y z) => Nat.beq z d && ((Nat.beq x a && Nat.beq y b) || (Nat.beq x b && Nat.beq y a))
  | _ => false

/-- The cell holding the frame pointer: `main`'s is the cell holding `1` (`fp = g^0`). -/
def fpOf (X : Ctx) (sc : Scope) : ℕ := bif X.main then sc.one else sc.fp

/-- The scope has the cells a jump needs: `1` and the frame pointer. -/
def ready (X : Ctx) (sc : Scope) : Bool := has sc.one && has (fpOf X sc)

/-! ## Output and freshness -/

/-- Append an instruction. -/
def push (i : EInstr) (st : St) : St := { st with pc := Nat.succ st.pc, out := i :: st.out }

/-- A test: on failure the output gets `fail why`. -/
def need (b : Bool) (why : ℕ) (st : St) : St := bif b then st else push (.fail why) st

/-- A freshness violation. -/
def bad1 (st : St) : St := { st with bad := Nat.succ st.bad }

/-- Cell `c` written on this path. -/
def wrt (c : ℕ) (st : St) : St := { st with may := setb st.may c, must := setb st.must c }

/-- Cell `c` written here for the first time on every path. -/
def freshW (c : ℕ) (st : St) : St := bif bit st.may c then bad1 st else wrt c st

/-- Cells `cs` written fresh. -/
def freshL : List ℕ → St → St := List.rec (fun st ↦ st) (fun c _ r st ↦ r (freshW c st))

/-- Cell `c` read: written on every path. -/
def rdC (c : ℕ) (st : St) : St := bif bit st.must c then st else bad1 st

/-- Cells `cs` read. -/
def rdL : List ℕ → St → St := List.rec (fun st ↦ st) (fun c _ r st ↦ r (rdC c st))

/-- An `XOR` or `MUL` over `a, b, c`: at most one unwritten, which it writes. -/
def wArith (a b c : ℕ) (st : St) : St :=
  match bit st.must a, bit st.must b, bit st.must c with
  | true, true, true => st
  | false, true, true => freshW a st
  | true, false, true => freshW b st
  | true, true, false => freshW c st
  | _, _, _ => bad1 st

/-- A `SET o k`: fresh, or an identical `SET` dominating. -/
noncomputable def wSet (o : ℕ) (k : Imm) (st : St) : St :=
  bif bit st.may o then (bif availSet st.sc o k then st else bad1 st) else wrt o st

/-- A `DEREF`'s frame side `o3`: a store when written on every path, a load when on none. -/
def wDeref (o3 : ℕ) (st : St) : St :=
  bif bit st.must o3 then st else bif bit st.may o3 then bad1 st else wrt o3 st

/-- What an instruction does to the freshness bookkeeping. -/
noncomputable def eff : EInstr → St → St
  | .xor a b c, st => wArith a b c st
  | .mul a b c, st => wArith a b c st
  | .set o k, st => wSet o k st
  | .deref o1 _ o3 .cell, st => wDeref o3 (rdC o1 st)
  | .deref o1 _ _ .fp, st => rdC o1 st
  | .deref o1 _ _ .pc, st => rdC o1 st
  | .slot x _ d, st => wDeref d (rdC x st)
  | .jump oc od of, st => rdC of (rdC od (rdC oc st))
  | .keccak m0 m1 m2 m3 t b8 cap out _ _ oc, st =>
      freshL (keccakOuts out oc.cellCount) (rdL (keccakIns m0 m1 m2 m3 t b8 cap) st)
  | .fail _, st => st

/-- Emit an instruction. -/
noncomputable def put (i : EInstr) (st : St) : St := push i (eff i st)

/-- File `i` as dominating under the cell `c` it writes. -/
noncomputable def setAvail (c : ℕ) (i : EInstr) (st : St) : St :=
  { st with sc := { st.sc with avail := setF i indexDepth st.sc.avail c } }

/-- `SET c (k0, k1)`, filed, and learnt as the scope's `1` or `0` when it has none. -/
noncomputable def setConst (c k0 k1 : ℕ) (st : St) : St :=
  match setAvail c (.set c (.lit k0 k1)) (put (.set c (.lit k0 k1)) st) with
  | ⟨pc, out, sites, ⟨one, zr, fp, av⟩, tbl, may, must, bad⟩ =>
    ⟨pc, out, sites,
      ⟨bif Nat.beq k1 0 && Nat.beq k0 1 && !has one then c else one,
        bif Nat.beq k1 0 && Nat.beq k0 0 && !has zr then c else zr, fp, av⟩,
      tbl, may, must, bad⟩

/-- One piece of plumbing. -/
noncomputable def plumb1 (p : Plumb) (st : St) : St :=
  match p with
  | .const c k0 k1 => setConst c k0 k1 st
  | .gp c e => setAvail c (.set c (.gp e)) (put (.set c (.gp e)) st)
  | .selfFp q o =>
      match put (.deref q 0 o .cell) (put (.deref q 0 0 .fp) (freshW q st)) with
      | ⟨pc, out, sites, ⟨one, zr, _, av⟩, tbl, may, must, bad⟩ =>
        ⟨pc, out, sites, ⟨one, zr, o, av⟩, tbl, may, must, bad⟩

/-- Plumbing, in order. -/
noncomputable def plumbs : List Plumb → St → St := List.rec (fun st ↦ st) (fun p _ r st ↦ r (plumb1 p st))

/-- The next site, and the state past it (the default site past the end). -/
def pop (st : St) : Site × St :=
  match st.sites with
  | [] => ({}, st)
  | s :: ss => (s, { st with sites := ss })

/-! ## Atoms -/

/-- The `KECCAK` output cells of `n` written cells. -/
def outCellsOf (n : ℕ) : Option KeccakOutputCells :=
  bif Nat.beq n 1 then some .one else bif Nat.beq n 2 then some .two else
    bif Nat.beq n 13 then some .all else none

/-- `KECCAK` over the cells of its thirteen inputs and its outputs: the tail and capacity runs and
the outputs consecutive. -/
noncomputable def emitKeccak (ins outs : List ℕ) (iO oO : Bool) (st : St) : St :=
  match ins, outs with
  | [m0, m1, m2, m3, t, _, _, _, b8, c, _, _, _], o :: os =>
      bif ins == keccakIns m0 m1 m2 m3 t b8 c && outs == keccakOuts o (Nat.succ os.length) then
        match outCellsOf (Nat.succ os.length) with
        | some oc => put (.keccak m0 m1 m2 m3 t b8 c o iO oO oc) st
        | none => push (.fail 21) st
      else push (.fail 20) st
  | _, _ => push (.fail 20) st

/-- The cells a hint's destination writes. -/
noncomputable def destW (loc : Trie ℕ) : Core.Dest → St → St
  | .stack cells, st => freshL (cellsOf loc cells) st
  | .heap _ _ _, st => st

/-- The cells a hint writes. -/
noncomputable def hintW (loc : Trie ℕ) : Core.Hint → St → St
  | .witness _ d, st => destW loc d st
  | .bits _ _ _ d, st => destW loc d st
  | .bitsExp _ _ d, st => destW loc d st
  | .digitsExp _ _ _ _ _ _ d, st => destW loc d st
  | .windowsExp _ _ _ _ d, st => destW loc d st
  | .limbs _ ds, st => freshL (cellsOf loc ds) st
  | .log2Ceil _ _ _ dst, st => freshW (cellOf loc dst) st
  | .inverse _ dst, st => freshW (cellOf loc dst) st
  | .alloc dst _, st => freshW (cellOf loc dst) st
  | .allocDyn dst _, st => freshW (cellOf loc dst) st

/-- **An atom**, at its site `s` (its plumbing already emitted). -/
noncomputable def emitAtom (X : Ctx) (loc : Trie ℕ) (s : Site) : Core.Atom → St → St
  | .const d x, st =>
      bif Nat.beq s.form 1 then need (availSet st.sc (cellOf loc d) (.lit (limbNat x 0) (limbNat x 1))) 10 st
      else setConst (cellOf loc d) (limbNat x 0) (limbNat x 1) st
  | .add d a b, st =>
      bif Nat.beq s.form 1 then need (availXor st.sc (cellOf loc d) (cellOf loc a) (cellOf loc b)) 11 st
      else setAvail (cellOf loc d) (.xor (cellOf loc a) (cellOf loc b) (cellOf loc d))
        (put (.xor (cellOf loc a) (cellOf loc b) (cellOf loc d)) st)
  | .mul d a b, st =>
      bif Nat.beq s.form 1 then need (availMul st.sc (cellOf loc d) (cellOf loc a) (cellOf loc b)) 12 st
      else setAvail (cellOf loc d) (.mul (cellOf loc a) (cellOf loc b) (cellOf loc d))
        (put (.mul (cellOf loc a) (cellOf loc b) (cellOf loc d)) st)
  | .copy d s', st =>
      bif Nat.beq (cellOf loc d) (cellOf loc s') then st
      else put (.mul (cellOf loc s') st.sc.one (cellOf loc d)) (need (has st.sc.one) 13 st)
  | .load d p off, st => put (.deref (cellOf loc p) off (cellOf loc d) .cell) st
  | .assertEq a b, st =>
      bif Nat.beq (cellOf loc a) (cellOf loc b) then st
      else put (.xor (cellOf loc a) (cellOf loc b) st.sc.zero) (need (has st.sc.zero) 14 st)
  | .assertNe x i p, st =>
      bif Nat.beq s.form 1 then
        put (.mul (cellOf loc x) (cellOf loc i) (cellOf loc p)) (put (.set (cellOf loc p) (.lit 1 0)) st)
      else put (.set (cellOf loc p) (.lit 1 0)) (put (.mul (cellOf loc x) (cellOf loc i) (cellOf loc p)) st)
  | .rangeCheck x y t1 t2 k, st =>
      put (.deref (cellOf loc y) 0 (cellOf loc t2) .cell)
        (put (.mul (cellOf loc y) (cellOf loc x) (cellOf loc k))
          (put (.deref (cellOf loc x) 0 (cellOf loc t1) .cell) st))
  | .assertInK a b, st => put (.jump st.sc.zero (cellOf loc a) (cellOf loc b)) (need (has st.sc.zero) 15 st)
  | .keccak ins outs iO oO, st => emitKeccak (cellsOf loc ins) (cellsOf loc outs) iO oO st
  | .frameAddr p run, st =>
      match s.cells, cellsOf loc run with
      | y :: _, r0 :: rs =>
          put (.mul (fpOf X st.sc) y (cellOf loc p))
            (put (.set y (.gp r0)) (need (has (fpOf X st.sc) && runCells r0 (r0 :: rs)) 16 st))
      | _, _ => push (.fail 17) st
  | .hint h, st => hintW loc h st
  | .touch t p, st => put (.deref (cellOf loc p) 0 (cellOf loc t) .cell) st

/-! ## Calls and returns -/

/-- `DEREF nfp (o + k) cs[k] .cell` for each `k`. -/
noncomputable def derefsFrom (nfp : ℕ) : ℕ → List ℕ → St → St
  | _, [], st => st
  | o, c :: cs, st => derefsFrom nfp (Nat.succ o) cs (put (.deref nfp o c .cell) st)

/-- A loop tail's arguments stored into the next frame through `nfp`, but those whose cell is
already the next frame's (`fs + o`, `opt.rs`'s Retarget). -/
noncomputable def storesNext (nfp fs : ℕ) : ℕ → List ℕ → St → St
  | _, [], st => st
  | o, a :: as, st =>
      storesNext nfp fs (Nat.succ o) as (bif Nat.beq a (Nat.add fs o) then st else put (.deref nfp o a .cell) st)

/-- **A call** of `f` on condition cell `oc` (`one` for a plain call), callee frame pointer `nfp`
(hinted) and entry cell `en`. `form` bit `1`: a loop callee; bit `2`: a tail call. -/
noncomputable def emitCall (form : ℕ) (f : String) (nfp en oc : ℕ) (args rets : List ℕ) (st : St) : St :=
  derefsFrom nfp (Nat.add 2 args.length) rets
    (put (.jump oc en nfp)
      ((fun st ↦ bif Nat.beq (Nat.land form 2) 2 then put (.deref nfp 0 0 .cell) (put (.deref nfp 1 1 .cell) st)
          else put (.deref nfp 0 0 .pc) (put (.deref nfp 1 0 .fp) st))
        ((fun st ↦ bif Nat.beq (Nat.land form 1) 1 then put (.deref nfp (Nat.add 2 args.length) nfp .cell) st else st)
          (derefsFrom nfp 2 args (freshW nfp (put (.set en (.entry f)) (need (has oc) 51 st)))))))

/-- **A loop tail**: the next frame `nfp = fp · g^fs`, the arguments, its frame pointer and the
return registers stored into it, a jump on `oc` to the entry `en`. -/
noncomputable def emitTail (X : Ctx) (fs : ℕ) (f : String) (mid : List Plumb) (scale nfp en oc : ℕ)
    (args : List ℕ) (st : St) : St :=
  put (.jump oc en nfp)
    (put (.deref nfp 0 0 .cell) (put (.deref nfp 1 1 .cell)
      ((fun st ↦ bif Nat.beq nfp (Nat.add fs (Nat.add 2 args.length)) then st
          else put (.deref nfp (Nat.add 2 args.length) nfp .cell) st)
        (storesNext nfp fs 2 args
          (put (.set en (.entry f))
            (plumbs mid
              (put (.mul (fpOf X st.sc) scale nfp)
                (put (.set scale (.gp fs)) (need (has (fpOf X st.sc) && has oc) 60 st)))))))))

/-- Slots `first + j` hold the entries of `fs`. -/
def entriesObl (first : ℕ) : List String → List (ℕ × Imm) → List (ℕ × Imm)
  | [], t => t
  | f :: fs, t => entriesObl (Nat.succ first) fs ((first, .entry f) :: t)

/-- **A fused dispatch** on the selector cell `xc` into the callees `fs` through the table at
`first`: one callee frame `nfp`, the return pc the join `tJ` (cell `jn`), the entry read into
`en`. -/
noncomputable def emitDispatch (xc : ℕ) (fs : List String) (first nfp jn en tJ : ℕ)
    (args rets : List ℕ) (st : St) : St :=
  derefsFrom nfp (Nat.add 2 args.length) rets
    ((fun st ↦ { st with tbl := entriesObl first fs st.tbl })
      ((fun st ↦ need (Nat.beq st.pc tJ) 71 st)
        (put (.jump st.sc.one en nfp) (put (.slot xc first en)
          (put (.deref nfp 0 jn .cell) (put (.set jn (.pc tJ))
            (put (.deref nfp 1 0 .fp)
              (derefsFrom nfp 2 args (freshW nfp (need (has st.sc.one) 70 st))))))))))

/-- The returned cells copied into the return area from cell `o`, unless already there. -/
noncomputable def retCopies : ℕ → List ℕ → St → St
  | _, [], st => st
  | o, c :: cs, st => retCopies (Nat.succ o) cs
      (bif Nat.beq c o then st else put (.mul c st.sc.one o) (need (has st.sc.one) 83 st))

/-! ## Branches -/

/-- A branch's entry: the scope `sc0` and the written cells of the state `ent` it forks from. -/
def fork (sc0 : Scope) (ent st : St) : St := { st with sc := sc0, may := ent.may, must := ent.must }

/-- The join of two paths, `st` the one the code goes on from: the scope `sc0` of the branch
point, a cell written on some path when on either, on every path when on both. -/
def join2 (sc0 : Scope) (other st : St) : St :=
  { st with sc := sc0, may := Nat.lor other.may st.may, must := Nat.land other.must st.must }

/-! ## Statements -/

mutual
/-- **A block.** -/
noncomputable def emitL (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) : List Core.Stmt → St → St
  | [], st => st
  | s :: ss, st => emitL X loc fs np ss (emitS X loc fs np s st)

/-- **A statement**, consuming its site. -/
noncomputable def emitS (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) : Core.Stmt → St → St
  | .atom a, st =>
      match pop st with
      | (s, st0) => emitAtom X loc s a (plumbs s.pre st0)
  | .ite c z n, st =>
      match pop st with
      | (s, st0) =>
        match s.cells, s.tgts, plumbs s.pre st0 with
        | bd :: cs, tB :: ts, st1 =>
          match put (.jump (cellOf loc c) bd (fpOf X st1.sc))
              (put (.set bd (.pc tB)) (need (ready X st1.sc) 30 st1)) with
          | st2 =>
            match emitL X loc fs np z st2, n.isEmpty, cs, ts with
            | sA, true, _, _ => join2 st1.sc st2 (need (Nat.beq sA.pc tB) 31 sA)
            | sA, false, ed :: _, tJ :: _ =>
                match put (.jump st1.sc.one ed (fpOf X st1.sc)) (put (.set ed (.pc tJ)) sA) with
                | sA' =>
                  match emitL X loc fs np n (fork st1.sc st2 (need (Nat.beq sA'.pc tB) 31 sA')) with
                  | sB => join2 st1.sc sA' (need (Nat.beq sB.pc tJ) 32 sB)
            | sA, _, _, _ => push (.fail 33) sA
        | _, _, st1 => push (.fail 34) st1
  | .match_ x arms, st =>
      match pop st with
      | (s, st0) =>
        match s.cells, s.tgts, plumbs s.pre st0 with
        | jn :: en :: _, tJ :: _, st1 =>
          match put (.jump st1.sc.one en (fpOf X st1.sc))
              (put (.slot (cellOf loc x) s.tbl en)
                (put (.set jn (.pc tJ)) (need (ready X st1.sc) 40 st1))) with
          | st2 =>
            match emitArms X loc fs np s.tbl jn st1.sc.one (fpOf X st1.sc) st1.sc st2 0 arms st2 with
            | sE => need (Nat.beq sE.pc tJ) 41 { sE with sc := st1.sc }
        | _, _, st1 => push (.fail 42) st1
  | .call f args rets, st =>
      match pop st with
      | (s, st0) =>
        match s.cells, plumbs s.pre st0 with
        | nfp :: en :: _, st1 =>
            emitCall (Nat.land s.form 1) f nfp en st1.sc.one (cellsOf loc args) (cellsOf loc rets) st1
        | _, st1 => push (.fail 50) st1
  | .callIf c f args, st =>
      match pop st with
      | (s, st0) =>
        match Nat.beq (Nat.land s.form 4) 4, s.cells, plumbs s.pre st0 with
        | true, nfp :: en :: _, st1 => emitCall s.form f nfp en (cellOf loc c) (cellsOf loc args) [] st1
        | false, scale :: nfp :: en :: _, st1 =>
            emitTail X fs f s.mid scale nfp en (cellOf loc c) (cellsOf loc args) st1
        | _, _, st1 => push (.fail 61) st1
  | .dispatch x fs' args rets, st =>
      match pop st with
      | (s, st0) =>
        match s.cells, s.tgts, plumbs s.pre st0 with
        | nfp :: jn :: en :: _, tJ :: _, st1 =>
            emitDispatch (cellOf loc x) fs' s.tbl nfp jn en tJ (cellsOf loc args) (cellsOf loc rets) st1
        | _, _, st1 => push (.fail 72) st1
  | .ret vs, st =>
      match pop st with
      | (s, st0) =>
        match X.main, s.cells, plumbs s.pre st0 with
        | true, d :: _, st1 =>
            put (.jump st1.sc.one d st1.sc.one) (put (.set d .halt) (need (has st1.sc.one) 80 st1))
        | true, [], st1 => push (.fail 81) st1
        | false, _, st1 =>
            match plumbs s.mid (retCopies (Nat.add 2 np) (cellsOf loc vs) st1) with
            | st2 => put (.jump st2.sc.one 0 1) (need (has st2.sc.one) 82 st2)

/-- **A `match`'s arms**, arm `j` on, each from the branch point's scope `sc0` and written cells
(`ent`), its offset filed for slot `first + j`, each but the last ending with a jump to the join
`jn`; the written cells joined over the arms. -/
noncomputable def emitArms (X : Ctx) (loc : Trie ℕ) (fs np first jn one fpc : ℕ) (sc0 : Scope) (ent : St) :
    ℕ → List (List Core.Stmt) → St → St
  | _, [], st => st
  | j, a :: as, st =>
      match emitL X loc fs np a
          { fork sc0 ent st with tbl := (Nat.add first j, .pc st.pc) :: st.tbl }, as.isEmpty with
      | sA, true => sA
      | sA, false =>
          match put (.jump one jn fpc) sA with
          | sJ =>
            match emitArms X loc fs np first jn one fpc sc0 ent (Nat.succ j) as sJ with
            | sR => { sR with may := Nat.lor sJ.may sR.may, must := Nat.land sJ.must sR.must }
end

/-! ## A function -/

/-- The state at a function's entry: the return registers and the parameters written (by the
caller), none in `main`. -/
def init (np : ℕ) (main : Bool) (sites : List Site) : St :=
  match bif main then 0 else Nat.sub (Nat.shiftLeft 1 (Nat.add 2 np)) 1 with
  | w => ⟨0, [], sites, {}, [], w, w, 0⟩

/-- **The emitter's run** over function `cf` at choices `A` in context `X`. -/
noncomputable def run (X : Ctx) (cf : Core.Fn) (A : Choices) : St :=
  emitL X (locTrieFrom A.locs 0 .nil) A.fs cf.params.length cf.body (init cf.params.length X.main A.sites)

/-- **The emitted code** of function `cf` at choices `A`. -/
noncomputable def emit (X : Ctx) (cf : Core.Fn) (A : Choices) : List EInstr := (run X cf A).out.reverse

end
end LeanVM.Guest.Emit
