/-
  LeanVM.Guest.Emit.Emit

  The verified emitter: a core IR function and its allocation choices to symbolic bytecode, as
  the Rust compiler lowers it.
-/

module

public import LeanVM.Guest.Emit.Types
import Mathlib.Data.Nat.Init
import Mathlib.Util.CompileInductive
import Batteries.Logic

/-!
# The emitter

`emit X cf A` lowers the core function `cf` at the choices `A` (`Emit/Types.lean`) to a list of
`EInstr`, one walk over the body (`emitL`, `emitS`, `emitArms`) threading a state `St`: the next
offset, the output (last first), the sites not yet consumed, the scope, the jump-table obligations
and the freshness bookkeeping. Every statement consumes one site, in pre-order.

The lowering of each statement is the compiler's (`crates/zkdsl_compiler/src/lower.rs` at leanVM `029b584a0d`,
`lower/call.rs`, after `opt.rs`), over the cells the choices give. A cell holding `1` (`one`),
`0` (`zero`) or the frame pointer (`fp`) is named by the site where a statement uses it and
checked there (`holds`, `fpOk`): the compiler's lazily set constant may sit in any cell a
dominating `SET` wrote, and a constant `SET` into a destination (`set_const`) is no pooled one.

* atoms (`emitAtom`): `const` a `SET` (`form 1`: pooled, nothing, an identical `SET` dominating);
  `add` an `XOR a b d`, `mul` a `MUL a b d` (`form 1`: interned, nothing, an identical one
  dominating; filed only where it writes `d` or checks its booleanity, a division's back-solve never); each of the
  three `form 4`: emitted but not filed, where no later statement reads it from the scope (`fileUnless`);
  `copy` nothing on one cell, else `MUL s one d` (`form 2`: `DEREF fpc s d`, `fpc` holding the frame
  pointer, a frame cell read through the frame's own address, `FnLower::heap_base` on an `addr()` run); `load` a `DEREF p off d` (`form 1`: shared, nothing, a `DEREF` of
  `(p, off)` into `d` dominating, `Scope::load_cells`; `form 2`: `p` a frame address `base·g^e`,
  folded into `DEREF base (e + off) d`); `touch` a `DEREF`; `assertEq` `MUL a one b`
  (`StmtKind::AssertEq` is `copy(a, b)`); `assertNe` `MUL x inv p` and `SET p 1`, the assertion, a check of the
  product (`form 1`: the other order), the `SET` filed, which the core's `const p 1` after it shares; `rangeCheck`
  `DEREF x 0 t1`, `MUL y x k`, `DEREF y 0 t2`, the `MUL` filed under `t2` for a selector's bound
  (`selOk`); `assertInK` `JUMP zero a b`; `keccak` one `KECCAK`;
  `frameAddr` nothing, `p` filed as the frame address of its run (its product is the plumbing
  `fa` of the statement that first reads it, `FnLower::materialize`, written before its block
  ends and before a `ret`, every enclosing block's too, `St.fas`, `open1`); hints nothing (they write
  their destinations, for freshness).
* `ite` (`lower_if`): `SET b (pc tB)`, `JUMP c b fp`, the zero block, then, the nonzero block not
  empty, `SET e (pc tJ)`, `JUMP one e fp` and the nonzero block at `tB`; the join at `tJ` (`tB`
  when the nonzero block is empty).
* `match_` (`lower_match_dispatch`): `SET join (pc tJ)`, the slot read into `entry`,
  `JUMP one entry fp`, each arm (slot `first + j` holding its offset) ending with
  `JUMP one join fp` but the last. Chained (`ChainNext`, back-to-back `@inline` `match`es in an
  `unroll`): `form` bit `1`, every arm ends with the next `match`'s table jump, slot read of the
  next selector `xn` at its table `nf` into `en2` (`chain = [en2, xn, nf]`) and `JUMP one en2 fp`,
  and the chain's join is checked at its last `match`; `form` bit `2`, the `match` the previous
  one enters (`ChainIn`): nothing above its arms (no `pre`: the chain's jumps land in the arms),
  its selector and table the ones the chain names, its join, `1` and `fp` the chain's. A chain must
  be entered by the very next statement.
  Every `match` (and `dispatch`) first tests its selector's bound (`selOk`: the precondition's, a
  dominating range check the site's `sel` names, a known bound on the memory it was loaded from,
  `selMem`, or one the scope gives, `bndOf`; a `match` a chain enters, `selChain`: the first three,
  the memory's bound known at the last instruction before it).
  Every call, conditional call, loop tail and dispatch arm tests its callee's precondition on its
  arguments (`semCallOk`): its bounds, filed or the function's own (`preCallOk`), and its tagged
  tuples, known at its offset, from the certificate's and the passed cuts' tuples (`semsAt`), a pair
  its condition makes differ, or a dispatch arm's.
* `call` (`lower_call`): `SET entry`, the arguments stored through the callee frame pointer `nfp`
  (hinted), `form` bit `1` (a loop callee, which a callee of `X.loops` must be, `loopOk`) its own
  pointer stored at `2 + n`, the return
  registers written by `DEREF .fp` / `.pc` (only a `callIf` may be a tail call, bit `2`, its
  registers copied), `JUMP one entry nfp`, the returns loaded, the callee's bounds after filed on
  them (`filePost`).
* `callIf`: `form` bit `4` a conditional call (`call` on the condition, no returns); else the loop
  tail (`lower_call`'s `tail` branch, after `opt.rs`): `SET scale g^fs`, `MUL fp scale nfp`, the
  `mid` plumbing, `SET entry`, the arguments stored into the next frame unless the cell already is
  the next frame's (`fs + 2 + k`), the frame pointer and return registers, `JUMP c entry nfp`.
  A tail call (the loop tail, or bit `2`), whose callee returns to this function's caller, is
  outside `main` and followed by `ret []` (`St.tail`, `chainOk`).
* `dispatch` (`lower_dispatched_call`), into callees outside `X.loops`: the arguments stored, `DEREF nfp 1 0 .fp`, `SET join`,
  `DEREF nfp 0 join`, the slot read, `JUMP one entry nfp`, the returns loaded at the join.
* `ret` (`lower_return`): the returned values copied into the return area unless already there,
  the `mid` plumbing, `JUMP one 0 1`; `main` halts, `SET d halt`, `JUMP one d one`.

A loop helper starts with its own frame pointer cell `A.fp0` (written by its caller) as the
scope's `fp`. Every claim of the choices the lowering relies on (a jump's target offset, a
dominating cell) is tested where it is reached, and a failed test emits `EInstr.fail`, which
matches no instruction (`Emit/Check.lean`). Written for the kernel: raw `Nat` operations, one
dispatch per statement, the output accumulated in reverse.
-/

/-!
# The verified emitter

`Emit.emit X cf A` (`Proofs/lean_vm/LeanVM/Guest/Emit/Emit.lean`) lowers a core IR function `cf` to
symbolic bytecode the way the Rust compiler does (`crates/zkdsl_compiler/src/lower.rs` at leanVM `029b584a0d`,
`lower/call.rs`, `opt.rs`), over the cells the choices `A` give. It is written once and proved once
(`Emit/Sound*.lean`). Each compiled function is then checked by one kernel evaluation, `decide
+kernel`, that the compiled code equals the emitted code at the choices a generator proposes. The
proofs downstream (`Sound`, `B2`, `B2Final`, `End`, the core route's assembly) read the interfaces
`RunSound`, `StaticOk`, `CplOk` and `ShareOk`, which the emitter's checks give (`Emit/Spec.lean`).

## The Lean side (`Proofs/lean_vm/LeanVM/Guest/Emit/`)

* `Types.lean`: the symbolic immediates (`Imm`) and instructions (`EInstr`), the choices
  (`Choices`), the function's context (`Ctx`) and the emitter's state (`St`). `Emit.lean`: `emit`,
  with the rule for each statement in its docstring.
* `Check.lean`: the checks, which import no program data. `emitOk` compares the code with the
  emitted code instruction by instruction (`lockstep`), up to the operand order of `XOR` and `MUL`.
  `tablesOk` checks the jump-table slots, `freshOk` the freshness walk, and `retOk`, `arityOk`,
  `entryOk`, `calleesOk`, `cutsOk` the facts the glue needs.
* `Spec.lean`: `EmitAt`, the premise the checks give for function `j`, and `RunSound`. `Glue.lean`
  and the generated `Emit/Glue/Fn*`, `Emit/All.lean` turn a pack's decided checks into `EmitAt j`,
  then into the facts of every function.
* The kernel's forms: `EmitK.lean` (the same walk with the state's fields evaluated at each
  statement), `EmitK2.lean` (a pack's whole check in one run), `EmitKH.lean` (a walk with a
  companion state beside it), `Fast.lean` with `Guest/KernelCopy.lean` (definitions replaced by
  faster ones that are equal to them). The companions are `CplK.lean` (completeness) and
  `ShareK.lean` (sharing); `emitOkK2CLS` runs both in one walk, and `CplGlue.lean` and
  `ShareKLink.lean` give `B2C.CplOk` and `B2C.ShareOk` from it.
* Soundness: `AtomSim`, `CallSim`, `CtlSim`, `RunSim`, `Sound`, `SoundGlue`, `SelOk`. The choices
  need no validity proof: memory is write-once, so a choice either gives code whose run satisfies
  the core relation or code that does not match. Filing less in the scope is sound too: a `const`,
  `add` or `mul` of site form `4` emits its instruction without filing it (`fileUnless`), where
  `gen.py` finds that no later read of the scope would find it (`emit.unread`); a filing left out
  that a test needs fails the check.
* Windows: a function of more than `MAX_FN` instructions (`sp_wots`, `main_loop2`) is checked in
  pieces, each an equation from a named state to the next, with its output compared slice by slice
  against the code (`Win.lean`, `WinC.lean`, `WinS.lean`).

## The generators (`Proofs/lean_vm/scripts/emit/`)

* `emit.py` transcribes `Emit.lean`. `gen.py` reads the choices off the compiled code. `conform.py`
  replays them through `emit.py` and compares with the code for every function. `lean_check.py` is a
  test that runs `emitOk` on the choices.
* `packs.py` writes `Pack/<pack>/Emit*.lean` (each function's choices, context and decided checks),
  `Emit/Glue/Fn*.lean` and `Emit/All.lean`, and fails if a function is not on the emitter. `win.py`
  writes the windows, with `sharek.py` and `cplk.py` for the companions. `mkk.py` copies the
  statement handlers of `Emit.lean` into the generated region of `EmitK.lean`.
* Nothing the generators write is trusted: a wrong choice fails the kernel's check.

## What the emitter checks, and what it does not

It checks the local soundness and its column layer, completeness and sharing. These are checked
outside it:

* the heap checks (`CoreMode/GenHL/*`, `HeapCSpec`), the route's semantic fields (`CoreOk.sig`,
  `.retv`, `.nzrc`, the residual families), the frame walk, the pairing and the route's structural
  checks;
* the bridge's code-shape and hint checks, the memory checks and the counts;
* the data: the certificates (`Data.certs`: cuts, contracts, `locs`), the plumbing tables, the core
  IR and the jump table. The emitter reads `certOf j`'s cells (`EmitAt` requires `A.locs = (certOf
  j).locs`).
* `main_loop2`'s chained `match`es (`B2C/Chained`).

The frame walk, the pairing and the bridge's alignment could be taken from the emitter's own run,
since its statement offsets are the pairing's positions. That is not done.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

/-! ## Bitsets and scope -/

/-- Bit `c` of `w`. -/
def bit (w c : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight w c) 1) 1

/-- `w` with bit `c` set. -/
def setb (w c : ℕ) : ℕ := Nat.lor w (Nat.shiftLeft 1 c)

/-- A cell is named: `0` stands for none. -/
def has (c : ℕ) : Bool := Nat.blt 0 c

/-- Equality of lists of numbers on `Nat.beq` (`beqN_eq`: it is `==`). -/
def beqN : List ℕ → List ℕ → Bool :=
  List.rec (motive := fun _ ↦ List ℕ → Bool) (fun l ↦ l.isEmpty)
    (fun a _ r l ↦ List.casesOn (motive := fun _ ↦ Bool) l false fun b bs ↦ Nat.beq a b && r bs)

theorem beqN_eq : ∀ (a b : List ℕ), beqN a b = (a == b)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: a, y :: b => by
    show (Nat.beq x y && beqN a b) = _
    rw [beqN_eq a b, List.cons_beq_cons]
    rfl

/-- The seventeen cells a `KECCAK` reads (`keccakIns`), listed: four message cells, the tail's run of
four, the padding cell, the capacity's run of four, the two value slots' two cells each. -/
def kIns (m0 m1 m2 m3 t b8 c x0 x1 : ℕ) : List ℕ :=
  [m0, m1, m2, m3, t, Nat.succ t, Nat.add t 2, Nat.add t 3, b8, c, Nat.succ c, Nat.add c 2, Nat.add c 3,
    x0, Nat.succ x0, x1, Nat.succ x1]

theorem kIns_eq (m0 m1 m2 m3 t b8 c x0 x1 : ℕ) :
    kIns m0 m1 m2 m3 t b8 c x0 x1 = keccakIns m0 m1 m2 m3 t b8 c x0 x1 := by
  rw [keccakIns_eq]; rfl

/-- The cells of a `KECCAK`'s output run (`Core.keccakOutCount`), on `Bool` conditions. -/
def keccakCount (f : LeanVM.Semantics.KeccakFlags) : ℕ :=
  match f.place with
  | some c => Nat.div (Nat.add (Nat.mul 2 c.val) 35) 16
  | none => bif f.two then 2 else 13

theorem keccakCount_eq (f : LeanVM.Semantics.KeccakFlags) : keccakCount f = Core.keccakOutCount f := by
  unfold keccakCount Core.keccakOutCount LeanVM.Semantics.KeccakFlagBits.written
  cases f.place with
  | some c => rfl
  | none => cases f.two <;> rfl

/-- The `n` cells a `KECCAK` writes from `out` (`keccakOuts`), listed. -/
def kOuts (out n : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → List ℕ) (fun _ ↦ []) (fun _ r o ↦ o :: r (Nat.succ o)) n out

theorem kOuts_eq (out n : ℕ) : kOuts out n = keccakOuts out n := by
  induction n generalizing out with
  | zero => simp [kOuts, keccakOuts]
  | succ n ih =>
    show out :: kOuts (Nat.succ out) n = _
    rw [ih, keccakOuts, keccakOuts, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ _ (by omega) (List.map_congr_left fun k _ ↦ ?_)
    simp only [Function.comp_apply]
    omega

/-- Equality of immediates. -/
def Imm.beq : Imm → Imm → Bool
  | .lit a b c, .lit d e f => Nat.beq a d && Nat.beq b e && Nat.beq c f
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

/-- A `DEREF` of mode `cell` of `(p, off)` with frame side `d` dominates (`Scope::load_cells`). -/
noncomputable def availLoad (sc : Scope) (d p off : ℕ) : Bool :=
  match getF sc.loads d with
  | some l => l.any fun q ↦ Nat.beq q.1 p && Nat.beq q.2 off
  | none => false

/-- A dominating `SET` put the word of limbs `(k0, 0)` in the named cell `c`. -/
noncomputable def holds (sc : Scope) (c k0 : ℕ) : Bool :=
  has c && (availSet sc c (.lit k0 0 0) || (Nat.beq k0 1 && availSet sc c (.gp 0)))

/-- The bits `k0` (one limb) are `g^e`. -/
noncomputable def gpOk (X : Ctx) (k0 e : ℕ) : Bool :=
  bif Nat.beq k0 1 then Nat.beq e 0 else
    match X.pows.find k0 with
    | some e' => Nat.beq e e'
    | none => false

/-- A dominating `SET` put `g^e` in cell `c`. -/
noncomputable def holdsGp (X : Ctx) (sc : Scope) (c e : ℕ) : Bool :=
  match getF sc.avail c with
  | some (.set o (.gp e')) => Nat.beq o c && Nat.beq e e'
  | some (.set o (.lit k0 k1 k2)) => Nat.beq o c && Nat.beq k1 0 && Nat.beq k2 0 && gpOk X k0 e
  | _ => false

/-- A dominating range check of `xc` below `n`, on the witness cells `w = [t1, y, t2, k, e]`:
`DEREF xc 0 t1` and `DEREF y 0 t2` among the scope's loads, `MUL y xc k` (either order) filed
under `t2` (`emitAtom`'s `rangeCheck`), `k` holding `g^e`, `e < n`. -/
noncomputable def selRange (X : Ctx) (sc : Scope) (xc n : ℕ) (w : List ℕ) : Bool :=
  Nat.beq w.length 5 && availLoad sc (w.getD 0 0) xc 0 && availLoad sc (w.getD 2 0) (w.getD 1 0) 0 &&
    (match getF sc.avail (w.getD 2 0) with
      | some (.mul a b c) => Nat.beq c (w.getD 3 0) &&
          ((Nat.beq a (w.getD 1 0) && Nat.beq b xc) || (Nat.beq a xc && Nat.beq b (w.getD 1 0)))
      | _ => false) &&
    holdsGp X sc (w.getD 3 0) (w.getD 4 0) && Nat.blt (w.getD 4 0) n && Nat.blt (w.getD 4 0) (2 ^ 32)

/-- The cuts a statement emitted from offset `pc` is past: those starting at or before it. -/
def cutsAt (X : Ctx) (pc : ℕ) : List Check.Cut := X.cuts.filter fun c ↦ Nat.ble c.J pc

/-- The bounds on memory known at offset `pc` (`MemIf`): the certificate's read once, and each passed
cut's known bounds read once and its bounds on words read. -/
def memsAt (X : Ctx) (pc : ℕ) : List (ℕ × ℕ × ℕ) :=
  X.mem.filter memSmall ++ (cutsAt X pc).flatMap fun c ↦ c.known.filter memSmall ++ c.knownIf

/-- The tagged tuples of cells known at offset `pc`: the certificate's and each passed cut's. -/
def semsAt (X : Ctx) (pc : ℕ) : List (ℕ × List ℕ) := X.sem ++ (cutsAt X pc).flatMap (·.sems)

/-- A bound below `n` on the word read into `xc` from a known bound on memory at offset `pc`:
`xc` loaded from `fp[p]·g^o` with `(p, o, m)` known, `m ≤ n`, or through a pointer `fp[p]` itself
loaded from `fp[p0]·g^c` with `(p0, memTwice c o, m)` known. -/
noncomputable def selMem (X : Ctx) (sc : Scope) (pc xc n : ℕ) : Bool :=
  match getF sc.loads xc with
  | some l => l.any fun q ↦ Nat.blt q.2 (2 ^ 32) &&
      ((memsAt X pc).any (fun m ↦ Nat.beq m.1 q.1 && Nat.beq m.2.1 q.2 && Nat.ble m.2.2 n) ||
        (match getF sc.loads q.1 with
          | some l' => l'.any fun r ↦ Nat.blt r.2 (2 ^ 32) &&
              (memsAt X pc).any fun m ↦ Nat.beq m.1 r.1 && Nat.beq m.2.1 (memTwice r.2 q.2) && Nat.ble m.2.2 n
          | none => false))
  | none => false

/-- `g^e` a dominating `SET` put in cell `c` (`holdsGp`): `e`. -/
noncomputable def gpOf (X : Ctx) (sc : Scope) (c : ℕ) : Option ℕ :=
  match getF sc.avail c with
  | some (.set o (.gp e)) => bif Nat.beq o c then some e else none
  | some (.set o (.lit k0 k1 k2)) =>
      bif Nat.beq o c && Nat.beq k1 0 && Nat.beq k2 0 then (bif Nat.beq k0 1 then some 0 else X.pows.find k0) else none
  | _ => none

/-- File the bound `n` on cell `c` (`Scope.bnd`). -/
noncomputable def fileBnd (c n : ℕ) (st : St) : St := { st with sc := { st.sc with bnd := setF n indexDepth st.sc.bnd c } }

/-- **A range check's bound**, filed: `x` checked against `k` holding `g^K`, `K < 2^32` (its two
`DEREF`s and its `MUL` just emitted, `selRange`'s pattern), is `g^e` with `e ≤ K`. -/
noncomputable def fileRange (X : Ctx) (x k : ℕ) (st : St) : St :=
  match gpOf X st.sc k with
  | some K => bif Nat.blt K (2 ^ 32) then fileBnd x (Nat.succ K) st else st
  | none => st

/-- **A copy's bound**, filed: `d` a copy of `s`, filed with `s`'s bound. -/
noncomputable def copyBnd (d s : ℕ) (st : St) : St :=
  match getF st.sc.bnd s with
  | some n => fileBnd d n st
  | none => st

/-- A bound below `n` on cell `c` the scope files (`Scope.bnd`). -/
noncomputable def bndOk (sc : Scope) (c n : ℕ) : Bool :=
  match getF sc.bnd c with
  | some m => Nat.ble m n
  | none => false

/-- **The bounds after a `ret`** of the cells `vs` from the return area at `2 + np`: each of the
function's bounds after (`X.post`) is on a return cell, its returned cell bounded (`bndOk`). -/
noncomputable def postOk (X : Ctx) (sc : Scope) (np : ℕ) (vs : List ℕ) : Bool :=
  X.post.all fun p ↦ Nat.ble (Nat.add 2 np) p.1 && Nat.blt (Nat.sub p.1 (Nat.add 2 np)) vs.length &&
    bndOk sc (listElementOrDefault vs (Nat.sub p.1 (Nat.add 2 np)) 0) p.2

/-- A selector's bound below `n` from the function's precondition, a bound `(xc, m)`, `m ≤ n`
(`X.pre`), or from a dominating range check on the witness cells `w` the site names (`selRange`). -/
noncomputable def selBase (X : Ctx) (sc : Scope) (xc n : ℕ) (w : List ℕ) : Bool :=
  X.pre.any (fun p ↦ Nat.beq p.1 xc && Nat.ble p.2 n) || selRange X sc xc n w

/-- `1 + g^k` in cell `q`, by a dominating `SET`: `k` (`onePlusPow`). -/
noncomputable def onePowOf (sc : Scope) (q : ℕ) : Option ℕ :=
  match getF sc.avail q with
  | some (.set o (.lit k0 k1 k2)) => bif Nat.beq o q && Nat.beq k1 0 && Nat.beq k2 0 then onePlusPow k0 else none
  | _ => none

/-- `b·(1 + g^k)` in cell `u`, by a dominating `MUL` of a boolean cell `b` (a dominating `MUL b b b`)
and a cell holding `1 + g^k` (`onePowOf`): `k`. -/
noncomputable def boolPowOf (sc : Scope) (u : ℕ) : Option ℕ :=
  match getF sc.avail u with
  | some (.mul x y z) =>
      bif Nat.beq z u then orOpt (optIf (availMul sc x x x) (onePowOf sc y)) (optIf (availMul sc y y y) (onePowOf sc x))
      else none
  | _ => none

/-- `MUL d d d` on a cell `d` nothing is filed under: `d`'s booleanity, which `boolPowOf` reads. -/
noncomputable def idemNew (sc : Scope) (d : ℕ) : EInstr → Bool
  | .mul a b c => Nat.beq a d && Nat.beq b d && Nat.beq c d && (getF sc.avail d).isNone
  | _ => false

/-- A bound below `m` on the word loaded into `c`, from a known bound on memory at offset `pc`
(`memsAt`): `c` loaded from `fp[p]·g^o` with `(p, o, m)` known. -/
noncomputable def memBndOf (X : Ctx) (sc : Scope) (pc c : ℕ) : Option ℕ :=
  match getF sc.loads c with
  | some l => l.findSome? fun q ↦ bif Nat.blt q.2 (2 ^ 32) then
      (memsAt X pc).findSome? (fun m ↦ bif Nat.beq m.1 q.1 && Nat.beq m.2.1 q.2 then some m.2.2 else none)
      else none
  | none => none

/-- The cells a dominating `SET` writes (`Scope.avail`'s). -/
noncomputable def setCells : Trie EInstr → List ℕ :=
  Trie.rec (motive := fun _ ↦ List ℕ) [] fun v _ _ al ar ↦
    (match v with
      | some (.set o _) => o :: al
      | _ => al) ++ ar

/-- The slots of the table at `fp[w]` known to hold a power of `g`, as `(i, e)`: a cell holding
`g^e` (`gpOf`) stored at `fp[w]·g^i`. -/
noncomputable def tabSlots (X : Ctx) (sc : Scope) (w : ℕ) : List (ℕ × ℕ) :=
  (setCells sc.avail).flatMap fun o ↦ match gpOf X sc o, getF sc.loads o with
    | some e, some l => (l.filter fun q ↦ Nat.beq q.1 w).map fun q ↦ (q.2, e)
    | _, _ => []

/-- `e` of slot `i` among `S` (`tabSlots`). -/
def slotAt (S : List (ℕ × ℕ)) (i : ℕ) : Option ℕ := (S.find? fun s ↦ Nat.beq s.1 i).map (·.2)

/-- Slots `o .. o + k - 1` among `S` all known (`slotAt`): the bound above their exponents. -/
def slotsBnd (S : List (ℕ × ℕ)) (o : ℕ) : ℕ → Option ℕ
  | 0 => some 0
  | Nat.succ d => match slotsBnd S o d, slotAt S (Nat.add o d) with
    | some m, some e => some (Nat.max m (Nat.succ e))
    | _, _ => none

/-- A word read from the table at `fp[w]` at `fp[x]·g^o`, `fp[x]` bounded below `k` (filed), when
slots `o .. o + k - 1` hold powers of `g` (`tabSlots`): their bound. -/
noncomputable def tabAt (X : Ctx) (sc : Scope) (w x o : ℕ) : Option ℕ :=
  match getF sc.bnd x with
  | some k => slotsBnd (tabSlots X sc w) o k
  | none => none

/-- **A word read from a table of constants** at a bounded power (`tabAt`): `c` loaded from
`fp[p]·g^o`, `fp[p] = fp[w]·fp[x]` by a dominating `MUL`. The guest dispatches on words of tables
it fills itself (`depth_odd`, `four_rem` in `verify_bus_gkr`). -/
noncomputable def tabOf (X : Ctx) (sc : Scope) (c : ℕ) : Option ℕ :=
  match getF sc.loads c with
  | some l => l.findSome? fun q ↦ match getF sc.avail q.1 with
      | some (.mul a b p) => bif Nat.beq p q.1 then orOpt (tabAt X sc a b q.2) (tabAt X sc b a q.2) else none
      | _ => none
  | none => none

/-- **A bound below `n` on cell `c`** at offset `pc`, `n` returned: filed (`Scope.bnd`); `g^e` by a
dominating `SET` (`e + 1`); a known bound on the memory it was loaded from (`memBndOf`); a word read
from a table of constants (`tabOf`); `1 + b·(1 + g^k)` with `b` boolean, by a dominating `XOR` of a
cell holding `1` and a `boolPowOf` one (`k + 1`), which is `g^0` or `g^k`; or, `fuel` deep, a
dominating `MUL` of two cells
bounded below `n₁` and `n₂` (`n₁ + n₂ - 1`). The guest dispatches on such selectors (`r_g` in
`rs_eq_run`, `shared_selector_tables`), bounded by no range check. -/
noncomputable def bndOf (X : Ctx) (sc : Scope) (pc : ℕ) : ℕ → ℕ → Option ℕ
  | fuel, c => orOpt (getF sc.bnd c) (orOpt ((gpOf X sc c).map Nat.succ) (orOpt (memBndOf X sc pc c)
      (orOpt (tabOf X sc c) (match getF sc.avail c with
        | some (.xor x y z) => bif Nat.beq z c then
            (orOpt (optIf (holds sc x 1) (boolPowOf sc y)) (optIf (holds sc y 1) (boolPowOf sc x))).map Nat.succ
            else none
        | some (.mul x y z) =>
            match fuel with
            | 0 => none
            | Nat.succ f => bif Nat.beq z c then
                (match bndOf X sc pc f x, bndOf X sc pc f y with
                  | some n₁, some n₂ => some (Nat.sub (Nat.add n₁ n₂) 1)
                  | _, _ => none)
                else none
        | _ => none))))

/-- The depth of the products `bndOf` follows at a selector. -/
def bndFuel : ℕ := 3

/-- A bound `m` found, at most `n`. -/
def boundLe : Option ℕ → ℕ → Bool
  | some m, n => Nat.ble m n
  | none, _ => false

/-- **The selector-bound test** of a `match` or a dispatch on cell `xc` into `n` arms at offset
`pc` (`Emit/SelOk.lean`): `selBase`, or a known bound on the memory it was loaded from
(`selMem`), or a bound the scope gives (`bndOf`). A `match` a chain enters tests `selChain`. -/
noncomputable def selOk (X : Ctx) (sc : Scope) (pc xc n : ℕ) (w : List ℕ) : Bool :=
  selBase X sc xc n w || selMem X sc pc xc n || boundLe (bndOf X sc pc bndFuel xc) n

/-- **The selector-bound test of a `match` a chain enters** at offset `pc`: `selBase`, or a known
bound on the memory the selector was loaded from (`selMem`) at the last instruction before the
`match`, which emits none above its arms. -/
noncomputable def selChain (X : Ctx) (sc : Scope) (pc xc n : ℕ) (w : List ℕ) : Bool :=
  selBase X sc xc n w || selMem X sc (Nat.pred pc) xc n

/-- The tagged tuples the callee `f` assumes of its frame (`Sig.sem`), from the context. -/
def semOf (X : Ctx) (f : FnId) : List (ℕ × List ℕ) := ((X.csem.find? fun p ↦ p.1 == f).map (·.2)).getD []

/-- A tuple of cells in the relation tagged `t`, among the tuples `known`: with that tag, or with
that tag conditional on a cell a dominating `SET` holds the immediate of (`impTag`). -/
noncomputable def semKnown (known : List (ℕ × List ℕ)) (sc : Scope) (t : ℕ) (cs : List ℕ) : Bool :=
  known.any fun q ↦ beqN q.2 cs && (Nat.beq q.1 t || (Nat.ble (2 ^ 32) q.1 && Nat.beq (impBase q.1) t &&
    Nat.blt t (2 ^ 31) && Nat.blt (impPos q.1) cs.length && holds sc (listElementOrDefault cs (impPos q.1) 0) (impImm q.1)))

/-- The bounds the callee `f` assumes of its frame (`Sig.pre`), from the context. -/
def preOf (X : Ctx) (f : FnId) : List (ℕ × ℕ) := ((X.cpre.find? fun p ↦ p.1 == f).map (·.2)).getD []

/-- The bounds the callee `f` gives of its frame after (`Sig.post`), from the context. -/
def postOf (X : Ctx) (f : FnId) : List (ℕ × ℕ) := ((X.cpost.find? fun p ↦ p.1 == f).map (·.2)).getD []

/-- A bound below `n` on cell `c`: filed in the scope (`bndOk`), the function's precondition's, or
a word read from a table of constants (`tabOf`). -/
noncomputable def bndKn (X : Ctx) (sc : Scope) (c n : ℕ) : Bool :=
  bndOk sc c n || X.pre.any (fun p ↦ Nat.beq p.1 c && Nat.ble p.2 n) || boundLe (tabOf X sc c) n

/-- **A call's bounds**: each bound `(o, n)` the callee `f` assumes is on an argument cell, whose
word is bounded (`bndKn`). -/
noncomputable def preCallOk (X : Ctx) (sc : Scope) (f : FnId) (args : List ℕ) : Bool :=
  (preOf X f).all fun p ↦ Nat.ble 2 p.1 && Nat.blt (p.1 - 2) args.length && bndKn X sc (frameCell args p.1) p.2

/-- The bounds on memory the callee `f` assumes (`Sig.mem`), from the context. -/
def memOf (X : Ctx) (f : FnId) : List (ℕ × ℕ × ℕ) := ((X.cmem.find? fun p ↦ p.1 == f).map (·.2)).getD []

/-- Some load the scope files satisfies `p`. -/
noncomputable def loadsAny (p : ℕ × ℕ → Bool) : Trie (List (ℕ × ℕ)) → Bool :=
  Trie.rec (motive := fun _ ↦ Bool) false fun v _ _ al ar ↦
    (match v with
      | some l => l.any p
      | none => false) || al || ar

/-- **A call's bounds on memory** at offset `pc`: each `(o, c, n)` the callee `f` assumes, the word
at `fp'[o]·g^c`, is read through an argument cell `a` (`c < 2^32`): some dominating load reads
`fp[a]·g^c`, and a bound on memory known at `pc` (`memsAt`) bounds it below `n`. -/
noncomputable def memCallOk (X : Ctx) (sc : Scope) (pc : ℕ) (f : FnId) (args : List ℕ) : Bool :=
  (memOf X f).all fun m ↦ Nat.ble 2 m.1 && Nat.blt (m.1 - 2) args.length && Nat.blt m.2.1 (2 ^ 32) &&
    loadsAny (fun q ↦ Nat.beq q.1 (frameCell args m.1) && Nat.beq q.2 m.2.1) sc.loads &&
    (memsAt X pc).any fun k ↦ Nat.beq k.1 (frameCell args m.1) && Nat.beq k.2.1 m.2.1 && Nat.ble k.2.2 m.2.2

/-- **A call's test of its callee's precondition** at offset `pc`: its bounds (`preCallOk`) and
bounds on memory (`memCallOk`), and
each tuple the callee `f` assumes, on the argument cells `args`, is known (`semKnown`), or is a
pair tagged `tagNe` that the call's condition `oc`, an `XOR` of the pair, makes differ, or, at a
dispatch's arm `sel = (xc, e)`, is known with the selector appended under the arm's tag
(`selTag`). -/
noncomputable def semCallOk (X : Ctx) (sc : Scope) (pc : ℕ) (oc : Option ℕ) (sel : Option (ℕ × ℕ)) (f : FnId)
    (args : List ℕ) : Bool :=
  preCallOk X sc f args && memCallOk X sc pc f args &&
  (semOf X f).all fun s ↦ s.2.all (fun o ↦ Nat.ble 2 o && Nat.blt (o - 2) args.length) &&
    (semKnown (semsAt X pc) sc s.1 (s.2.map (frameCell args)) ||
      (Nat.beq s.1 tagNe && (match oc, s.2.map (frameCell args) with
        | some c, [a, b] => availXor sc c a b
        | _, _ => false)) ||
      (match sel with
        | some (xc, e) => Nat.blt s.1 (2 ^ 26) && Nat.blt e 32 &&
            (semsAt X pc).any fun q ↦ Nat.beq q.1 (selTag s.1 e) && beqN q.2 (s.2.map (frameCell args) ++ [xc])
        | none => false))

/-- `semCallOk` at each arm `j` on of a dispatch on `xc` into the callees `fs`. -/
noncomputable def semDispOk (X : Ctx) (sc : Scope) (pc xc : ℕ) (args : List ℕ) : ℕ → List FnId → Bool
  | _, [] => true
  | j, f :: fs => semCallOk X sc pc none (some (xc, j)) f args && semDispOk X sc pc xc args (Nat.succ j) fs

/-- Cell `c` holds the frame pointer: the self frame pointer cell, or in `main` (`fp = g^0`) a
cell holding `1`. -/
noncomputable def fpOk (X : Ctx) (sc : Scope) (c : ℕ) : Bool :=
  has c && (Nat.beq c sc.fp || (X.main && holds sc c 1))

/-! ## Output and freshness -/

/-- Append an instruction. -/
def push (i : EInstr) (st : St) : St := { st with pc := Nat.succ st.pc, out := i :: st.out }

/-- A test: on failure the output gets `fail why`. -/
def need (b : Bool) (why : ℕ) (st : St) : St := bif b then st else push (.fail why) st

/-- A freshness violation. -/
def bad1 (st : St) : St := { st with bad := Nat.succ st.bad }

/-- Cell `c` written on this path. -/
def wrt (c : ℕ) (st : St) : St := { st with may := setb st.may c, must := setb st.must c }

/-- Cell `c` written here for the first time on every path; no cell (`0`, a hinted value the code
never reads, which the compiler places nowhere) is no write. -/
def freshW (c : ℕ) (st : St) : St :=
  bif has c then (bif bit st.may c then bad1 st else wrt c st) else st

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

/-- A `SET o k`: fresh, a check of the constant in a cell written on every path, or an identical
`SET` dominating. -/
noncomputable def wSet (o : ℕ) (k : Imm) (st : St) : St :=
  bif bit st.must o then st
  else bif bit st.may o then (bif availSet st.sc o k then st else bad1 st) else wrt o st

/-- A `DEREF`'s frame side `o3`: a store when written on every path, a load when on none. -/
def wDeref (o3 : ℕ) (st : St) : St :=
  bif bit st.must o3 then st else bif bit st.may o3 then bad1 st else wrt o3 st

/-- `KECCAK`'s outputs `cs`, each a store when written on every path: the output is a function of
the inputs, so a written output cell is a check. -/
def wDerefL : List ℕ → St → St := List.rec (fun st ↦ st) (fun c _ r st ↦ r (wDeref c st))

/-- What an instruction does to the freshness bookkeeping. -/
noncomputable def eff : EInstr → St → St
  | .xor a b c, st => wArith a b c st
  | .mul a b c, st => wArith a b c st
  | .set o k, st => wSet o k st
  | .deref o1 _ o3 .cell, st => wDeref o3 (rdC o1 st)
  | .deref o1 _ _ .fp, st => rdC o1 st
  | .deref o1 _ _ .pc, st => rdC o1 st
  | .slot x _ d, st => freshW d (rdC x st)
  | .jump oc od of, st => rdC of (rdC od (rdC oc st))
  | .keccak m0 m1 m2 m3 t b8 cap out x0 x1 f, st =>
      wDerefL (kOuts out (keccakCount f)) (rdL (kIns m0 m1 m2 m3 t b8 cap x0 x1) st)
  | .fail _, st => st

/-- File a `DEREF` of mode `cell` under its frame side (`FnLower::deref`, `Scope::load_cells`). -/
noncomputable def fileLoad : EInstr → St → St
  | .deref o1 o2 o3 .cell, st =>
      match setF ((o1, o2) :: (getF st.sc.loads o3).getD []) indexDepth st.sc.loads o3 with
      | l => { st with sc := { st.sc with loads := l } }
  | _, st => st

/-- Emit an instruction. -/
noncomputable def put (i : EInstr) (st : St) : St := fileLoad i (push i (eff i st))

/-- File `i` as dominating under the cell `c` it writes. -/
noncomputable def setAvail (c : ℕ) (i : EInstr) (st : St) : St :=
  { st with sc := { st.sc with avail := setF i indexDepth st.sc.avail c } }

/-- File `i` under `c` unless `u` (an atom of site form `4`, whose instruction no later statement reads). Filing
less is sound: a test that needs an instruction filed fails without it. -/
noncomputable def fileUnless (u : Bool) (c : ℕ) (i : EInstr) (st : St) : St := bif u then st else setAvail c i st

/-- `SET c (k0, k1, k2)`, filed unless `u`. -/
noncomputable def setConst (u : Bool) (c k0 k1 k2 : ℕ) (st : St) : St :=
  fileUnless u c (.set c (.lit k0 k1 k2)) (put (.set c (.lit k0 k1 k2)) st)

/-- `MUL src k p`, a frame address `p = base·g^e` materialized (`Plumb.fa`): `src` its base and `k`
holding `g^e`, or `src` a written address `base·g^e'` below it and `k` holding `g^(e - e')`;
filed, and `p` marked written. -/
noncomputable def emitFa (X : Ctx) (src k p : ℕ) (st : St) : St :=
  match getF st.sc.fa p with
  | some (base, e, _) =>
    match need ((Nat.beq src base && holdsGp X st.sc k e) ||
        (match getF st.sc.fa src with
          | some (b', e', w) => w && Nat.beq b' base && Nat.blt e' e && holdsGp X st.sc k (Nat.sub e e')
          | none => false)) 19 st with
    | st1 =>
      match setAvail p (.mul src k p) (put (.mul src k p) st1) with
      | st2 => { st2 with sc := { st2.sc with fa := setF (base, e, true) indexDepth st2.sc.fa p } }
  | none => push (.fail 19) st

/-- One piece of plumbing. -/
noncomputable def plumb1 (X : Ctx) (p : Plumb) (st : St) : St :=
  match p with
  | .const c k0 k1 k2 => setConst false c k0 k1 k2 st
  | .gp c e => setAvail c (.set c (.gp e)) (put (.set c (.gp e)) st)
  | .selfFp q o =>
      match put (.deref q 0 o .cell) (put (.deref q 0 0 .fp) (freshW q st)) with
      | st' => { st' with sc := { st'.sc with fp := o } }
  | .fa src k p => emitFa X src k p st

/-- Plumbing, in order. -/
noncomputable def plumbs (X : Ctx) : List Plumb → St → St :=
  List.rec (fun st ↦ st) (fun p _ r st ↦ r (plumb1 X p st))

/-- The next site, and the state past it (the default site past the end). -/
def pop (st : St) : Site × St :=
  match st.sites with
  | [] => ({}, st)
  | s :: ss => (s, { st with sites := ss })

/-- The first cell a site names, `0` if none. -/
def cell0 (s : Site) : ℕ := s.cells.headD 0

/-! ## Atoms -/

/-- `KECCAK` over the cells of its seventeen inputs and its outputs, with the flags `f`: the tail,
capacity and value slot runs and the outputs consecutive, as many outputs as `f` writes
(`keccakCount`). -/
noncomputable def emitKeccak (ins outs : List ℕ) (f : LeanVM.Semantics.KeccakFlags) (st : St) : St :=
  match ins, outs with
  | [m0, m1, m2, m3, t, _, _, _, b8, c, _, _, _, x0, _, x1, _], o :: os =>
      bif beqN ins (kIns m0 m1 m2 m3 t b8 c x0 x1) && beqN outs (kOuts o (Nat.succ os.length)) &&
          Nat.beq (Nat.succ os.length) (keccakCount f) then
        put (.keccak m0 m1 m2 m3 t b8 c o x0 x1 f) st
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

/-- `XOR` or `MUL` `i` writing `d`, filed under `d` only where it writes it fresh (a division
back-solves an operand, `LOp::Solve`, which the compiler never interns), or where it checks `d`'s
booleanity (`idemNew`), and unless `u`. -/
noncomputable def putArith (u : Bool) (d : ℕ) (i : EInstr) (st : St) : St :=
  bif bit st.must d && !idemNew st.sc d i then put i st else fileUnless u d i (put i st)

/-- `p` the frame address of the run from `r0`, at the frame pointer `fpc` (`stack_addr`), kept
if the scope already has it there (`Scope::mat_cells`); filed elsewhere, a failure (test 53): the
first frame address there would never be materialized. -/
noncomputable def fileFa (p fpc r0 : ℕ) (st : St) : St :=
  match getF st.sc.fa p with
  | some (b, e, _) => need (Nat.beq b fpc && Nat.beq e r0) 53 st
  | none => { st with sc := { st.sc with fa := setF (fpc, r0, false) indexDepth st.sc.fa p }, fas := p :: st.fas }

/-- The frame addresses `ps` are written. -/
noncomputable def fasOk (st : St) (ps : List ℕ) : Bool :=
  ps.all fun p ↦ match getF st.sc.fa p with
    | some (_, _, w) => w
    | none => false

/-- A statement other than an atom: its plumbing, then the block's frame addresses written (test
54): each is materialized by then, in an earlier statement's plumbing or this one's. -/
noncomputable def plumbsS (X : Ctx) (ps : List Plumb) (st : St) : St :=
  match plumbs X ps st with
  | st' => need (fasOk st' st'.fas) 54 st'

/-- **An atom**, at its site `s` (its plumbing already emitted). -/
noncomputable def emitAtom (X : Ctx) (loc : Trie ℕ) (s : Site) : Core.Atom → St → St
  | .const d x, st =>
      bif Nat.beq s.form 1 then need (availSet st.sc (cellOf loc d) (.lit (limbNat x 0) (limbNat x 1) (limbNat x 2))) 10 st
      else setConst (Nat.beq s.form 4) (cellOf loc d) (limbNat x 0) (limbNat x 1) (limbNat x 2) st
  | .add d a b, st =>
      bif Nat.beq s.form 1 then need (availXor st.sc (cellOf loc d) (cellOf loc a) (cellOf loc b)) 11 st
      else putArith (Nat.beq s.form 4) (cellOf loc d) (.xor (cellOf loc a) (cellOf loc b) (cellOf loc d)) st
  | .mul d a b, st =>
      bif Nat.beq s.form 1 then need (availMul st.sc (cellOf loc d) (cellOf loc a) (cellOf loc b)) 12 st
      else putArith (Nat.beq s.form 4) (cellOf loc d) (.mul (cellOf loc a) (cellOf loc b) (cellOf loc d)) st
  | .copy d s', st =>
      bif Nat.beq (cellOf loc d) (cellOf loc s') then st
      else copyBnd (cellOf loc d) (cellOf loc s')
        (bif Nat.beq s.form 2 then
          put (.deref (cell0 s) (cellOf loc s') (cellOf loc d) .cell) (need (fpOk X st.sc (cell0 s)) 55 st)
        else put (.mul (cellOf loc s') (cell0 s) (cellOf loc d)) (need (holds st.sc (cell0 s) 1) 13 st))
  | .load d p off, st =>
      bif Nat.beq s.form 1 then need (availLoad st.sc (cellOf loc d) (cellOf loc p) off) 18 st
      else bif Nat.beq s.form 2 then
        (match getF st.sc.fa (cellOf loc p) with
          | some (b, e, _) => put (.deref b (Nat.add e off) (cellOf loc d) .cell) st
          | none => push (.fail 17) st)
      else put (.deref (cellOf loc p) off (cellOf loc d) .cell) st
  | .assertEq a b, st =>
      put (.mul (cellOf loc a) (cell0 s) (cellOf loc b)) (need (holds st.sc (cell0 s) 1) 14 st)
  | .assertNe x i p, st =>
      setAvail (cellOf loc p) (.set (cellOf loc p) (.lit 1 0 0))
        (bif Nat.beq s.form 1 then
          put (.mul (cellOf loc x) (cellOf loc i) (cellOf loc p)) (put (.set (cellOf loc p) (.lit 1 0 0)) st)
        else push (.set (cellOf loc p) (.lit 1 0 0)) (put (.mul (cellOf loc x) (cellOf loc i) (cellOf loc p)) st))
  | .rangeCheck x y t1 t2 k, st =>
      fileRange X (cellOf loc x) (cellOf loc k)
        (setAvail (cellOf loc t2) (.mul (cellOf loc y) (cellOf loc x) (cellOf loc k))
          (put (.deref (cellOf loc y) 0 (cellOf loc t2) .cell)
            (put (.mul (cellOf loc y) (cellOf loc x) (cellOf loc k))
              (put (.deref (cellOf loc x) 0 (cellOf loc t1) .cell) st))))
  | .assertInK a b, st =>
      put (.jump (cell0 s) (cellOf loc a) (cellOf loc b)) (need (holds st.sc (cell0 s) 0) 15 st)
  | .keccak ins outs f, st => emitKeccak (cellsOf loc ins) (cellsOf loc outs) f st
  | .frameAddr p run, st =>
      match cellsOf loc run with
      | r0 :: rs =>
          bif fpOk X st.sc (cell0 s) && runCells r0 (r0 :: rs) then fileFa (cellOf loc p) (cell0 s) r0 st
          else push (.fail 16) st
      | [] => push (.fail 16) st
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

/-- A call of `f` with site form `form` stores a loop callee's own pointer (bit `1`). -/
def loopOk (X : Ctx) (f : FnId) (form : ℕ) : Bool := !X.loops.contains f || Nat.beq (Nat.land form 1) 1

/-- A dispatch's callees are no loop callees. -/
def noLoops (X : Ctx) (fs : List FnId) : Bool := fs.all fun f ↦ !X.loops.contains f

/-- **A call** of `f` on condition cell `oc` (`one` for a plain call), callee frame pointer `nfp`
(hinted) and entry cell `en`. `form` bit `1`: a loop callee; bit `2`: a tail call. -/
noncomputable def emitCall (form : ℕ) (f : FnId) (nfp en oc : ℕ) (args rets : List ℕ) (st : St) : St :=
  derefsFrom nfp (Nat.add 2 args.length) rets
    (put (.jump oc en nfp)
      ((fun st ↦ bif Nat.beq (Nat.land form 2) 2 then put (.deref nfp 0 0 .cell) (put (.deref nfp 1 1 .cell) st)
          else put (.deref nfp 0 0 .pc) (put (.deref nfp 1 0 .fp) st))
        ((fun st ↦ bif Nat.beq (Nat.land form 1) 1 then put (.deref nfp (Nat.add 2 args.length) nfp .cell) st else st)
          (derefsFrom nfp 2 args (freshW nfp (put (.set en (.entry f)) (need (has oc) 51 st)))))))

/-- **A callee's bounds after**, filed: each `(o, n)` of `ps` on a return cell, `o` from the
return area at `r`, files `n` on the cell `cs[o - r]` the call loaded it into. -/
noncomputable def filePost (r : ℕ) (cs : List ℕ) : List (ℕ × ℕ) → St → St :=
  List.rec (fun st ↦ st) fun p _ k st ↦
    k (bif Nat.ble r p.1 && Nat.blt (p.1 - r) cs.length then fileBnd (listElementOrDefault cs (p.1 - r) 0) p.2 st
      else st)

theorem filePost_cons (r : ℕ) (cs : List ℕ) (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) (st : St) :
    filePost r cs (p :: ps) st = filePost r cs ps (bif Nat.ble r p.1 && Nat.blt (p.1 - r) cs.length then
      fileBnd (listElementOrDefault cs (p.1 - r) 0) p.2 st else st) := rfl

theorem filePost_pc (r : ℕ) (cs : List ℕ) : ∀ (ps : List (ℕ × ℕ)) (st : St), (filePost r cs ps st).pc = st.pc
  | [], _ => rfl
  | p :: ps, st => by
    rw [filePost_cons, filePost_pc]
    cases Nat.ble r p.1 && Nat.blt (p.1 - r) cs.length <;> rfl

/-- **A loop tail**: the next frame `nfp = fp · g^fs` (`fpc` the frame pointer cell), the
arguments, its frame pointer and the return registers stored into it, a jump on `oc` to the
entry `en`. -/
noncomputable def emitTail (X : Ctx) (fs : ℕ) (f : FnId) (mid : List Plumb) (scale nfp en fpc oc : ℕ)
    (args : List ℕ) (st : St) : St :=
  put (.jump oc en nfp)
    (put (.deref nfp 0 0 .cell) (put (.deref nfp 1 1 .cell)
      ((fun st ↦ bif Nat.beq nfp (Nat.add fs (Nat.add 2 args.length)) then st
          else put (.deref nfp (Nat.add 2 args.length) nfp .cell) st)
        (storesNext nfp fs 2 args
          (put (.set en (.entry f))
            (plumbs X mid
              (put (.mul fpc scale nfp)
                (put (.set scale (.gp fs)) (need (fpOk X st.sc fpc && has oc) 60 st)))))))))

/-- Slots `first + j` hold the entries of `fs`. -/
def entriesObl (first : ℕ) : List FnId → List (ℕ × Imm) → List (ℕ × Imm)
  | [], t => t
  | f :: fs, t => entriesObl (Nat.succ first) fs ((first, .entry f) :: t)

/-- **A fused dispatch** on the selector cell `xc` into the callees `fs` through the table at
`first`: one callee frame `nfp`, the return pc the join `tJ` (cell `jn`), the entry read into
`en`, `one` holding `1`. -/
noncomputable def emitDispatch (xc : ℕ) (fs : List FnId) (first nfp jn en one tJ : ℕ)
    (args rets : List ℕ) (st : St) : St :=
  derefsFrom nfp (Nat.add 2 args.length) rets
    ((fun st ↦ { st with tbl := entriesObl first fs st.tbl })
      ((fun st ↦ need (Nat.beq st.pc tJ) 71 st)
        (put (.jump one en nfp) (put (.slot xc first en)
          (put (.deref nfp 0 jn .cell) (put (.set jn (.pc tJ))
            (put (.deref nfp 1 0 .fp)
              (derefsFrom nfp 2 args (freshW nfp (need (holds st.sc one 1) 70 st))))))))))

/-- The returned cells copied into the return area from cell `o` by `one`, unless already there. -/
noncomputable def retCopies (one : ℕ) : ℕ → List ℕ → St → St
  | _, [], st => st
  | o, c :: cs, st => retCopies one (Nat.succ o) cs
      (bif Nat.beq c o then st else put (.mul c one o) (need (holds st.sc one 1) 83 st))

/-! ## Branches -/

/-- A branch's entry: the scope `sc0` and the written cells of the state `ent` it forks from. -/
def fork (sc0 : Scope) (ent st : St) : St := { st with sc := sc0, may := ent.may, must := ent.must }

/-- The join of two paths, `st` the one the code goes on from: the scope `sc0` of the branch
point, a cell written on some path when on either, on every path when on both. -/
def join2 (sc0 : Scope) (other st : St) : St :=
  { st with sc := sc0, may := Nat.lor other.may st.may, must := Nat.land other.must st.must }

/-! ## Statements -/

/-- A nested block (a branch's, an arm's) starts with none of its own frame addresses (`St.fas`),
checked at its end (`emitL`), the enclosing blocks' stacked for a `ret` (`St.fasOut`). -/
def open1 (st : St) : St := { st with fas := [], fasOut := st.fas ++ st.fasOut }

/-- Past a nested block, the enclosing block's frame addresses again. -/
def nest (outer st : St) : St := { st with fas := outer.fas, fasOut := outer.fasOut }

/-- A pending chain is entered by a `match` next, never by another statement or a block's end; a
tail call is followed by `ret []`, never by another statement or a block's end. -/
def chainOk : Core.Stmt → St → St
  | .match_ _ _, st => need (!st.tail) 46 st
  | .ret [], st => need st.chain.isEmpty 45 { st with tail := false }
  | _, st => need (st.chain.isEmpty && !st.tail) 45 st

mutual
/-- **A block.** -/
noncomputable def emitL (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) : List Core.Stmt → St → St
  | [], st => need (fasOk st st.fas) 48 (need (st.chain.isEmpty && !st.tail) 45 st)
  | s :: ss, st => emitL X loc fs np ss (emitS X loc fs np s (chainOk s st))


/-- **A statement**, consuming its site. -/
noncomputable def emitS (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) : Core.Stmt → St → St
  | .atom a, st =>
      match pop st with
      | (s, st0) => emitAtom X loc s a (plumbs X s.pre st0)
  | .ite c z n, st =>
      match pop st with
      | (s, st0) =>
        match s.cells, s.tgts, plumbsS X s.pre st0 with
        | bd :: fp :: cs, tB :: ts, st1 =>
          match put (.jump (cellOf loc c) bd fp)
              (put (.set bd (.pc tB)) (need (fpOk X st1.sc fp) 30 st1)) with
          | st2 =>
            match nest st2 (emitL X loc fs np z (open1 st2)), n.isEmpty, cs, ts with
            | sA, true, _, _ => join2 st1.sc st2 (need (Nat.beq sA.pc tB) 31 sA)
            | sA, false, ed :: one :: _, tJ :: _ =>
                match put (.jump one ed fp) (put (.set ed (.pc tJ)) (need (holds st1.sc one 1) 35 sA)) with
                | sA' =>
                  match fork st1.sc st2 (need (Nat.beq sA'.pc tB) 31 sA') with
                  | sF =>
                  match nest sF (emitL X loc fs np n (open1 sF)) with
                  | sB => join2 st1.sc sA' (need (Nat.beq sB.pc tJ) 32 sB)
            | sA, _, _, _ => push (.fail 33) sA
        | _, _, st1 => push (.fail 34) st1
  | .match_ x arms, st =>
      match pop st with
      | (s, st0) =>
        match plumbsS X s.pre st0 with
        | st1 =>
          match (bif Nat.beq (Nat.land s.form 2) 2 then
              (match st1.chain with
                | [jn, fp, one, tJ, xc, nf] =>
                    some (jn, fp, one, tJ,
                      need (selChain X st1.sc st1.pc xc arms.length s.sel) 46 (need s.pre.isEmpty 47
                        (need (Nat.beq (cellOf loc x) xc && Nat.beq s.tbl nf) 43 { st1 with chain := [] })))
                | _ => none)
            else
              (match s.cells, s.tgts with
                | jn :: en :: fp :: one :: _, tJ :: _ =>
                    some (jn, fp, one, tJ, put (.jump one en fp) (put (.slot (cellOf loc x) s.tbl en)
                      (put (.set jn (.pc tJ))
                        (need (selOk X st1.sc st1.pc (cellOf loc x) arms.length s.sel) 46
                          (need (fpOk X st1.sc fp && holds st1.sc one 1 && st1.chain.isEmpty) 40 st1)))))
                | _, _ => none)) with
          | some (jn, fp, one, tJ, st2) =>
            match Nat.beq (Nat.land s.form 1) 1, s.chain with
            | false, _ =>
              match emitArms X loc fs np s.tbl jn one fp [] st1.sc st2 0 arms st2 with
              | sE => need (Nat.beq sE.pc tJ) 41 { sE with sc := st1.sc }
            | true, nx@(_ :: xn :: nf :: _) =>
              match emitArms X loc fs np s.tbl jn one fp nx st1.sc st2 0 arms st2 with
              | sE => { sE with sc := st1.sc, chain := [jn, fp, one, tJ, xn, nf] }
            | true, _ => push (.fail 44) st2
          | none => push (.fail 42) st1
  | .call f args rets, st =>
      match pop st with
      | (s, st0) =>
        match s.cells, plumbsS X s.pre st0 with
        | nfp :: en :: one :: _, st1 =>
            filePost (Nat.add 2 args.length) (cellsOf loc rets) (postOf X f)
              (emitCall (Nat.land s.form 1) f nfp en one (cellsOf loc args) (cellsOf loc rets)
                (need (holds st1.sc one 1 && loopOk X f s.form &&
                  semCallOk X st1.sc st1.pc (some one) none f (cellsOf loc args)) 52 st1))
        | _, st1 => push (.fail 50) st1
  | .callIf c f args, st =>
      match pop st with
      | (s, st0) =>
        match Nat.beq (Nat.land s.form 4) 4, s.cells, plumbsS X s.pre st0 with
        | true, nfp :: en :: _, st1 =>
            bif Nat.beq (Nat.land s.form 2) 2 then
              { emitCall s.form f nfp en (cellOf loc c) (cellsOf loc args) []
                  (need (!X.main && loopOk X f s.form &&
                    semCallOk X st1.sc st1.pc (some (cellOf loc c)) none f (cellsOf loc args)) 62 st1) with
                tail := true }
            else emitCall s.form f nfp en (cellOf loc c) (cellsOf loc args) [] (need (loopOk X f s.form &&
              semCallOk X st1.sc st1.pc (some (cellOf loc c)) none f (cellsOf loc args)) 63 st1)
        | false, scale :: nfp :: en :: fpc :: _, st1 =>
            { emitTail X fs f s.mid scale nfp en fpc (cellOf loc c) (cellsOf loc args)
              (need (!X.main && semCallOk X st1.sc st1.pc (some (cellOf loc c)) none f (cellsOf loc args)) 62 st1) with
              tail := true }
        | _, _, st1 => push (.fail 61) st1
  | .dispatch x fs' args rets, st =>
      match pop st with
      | (s, st0) =>
        match s.cells, s.tgts, plumbsS X s.pre st0 with
        | nfp :: jn :: en :: one :: _, tJ :: _, st1 =>
            emitDispatch (cellOf loc x) fs' s.tbl nfp jn en one tJ (cellsOf loc args) (cellsOf loc rets)
              (need (selOk X st1.sc st1.pc (cellOf loc x) fs'.length s.sel && noLoops X fs' &&
                semDispOk X st1.sc st1.pc (cellOf loc x) (cellsOf loc args) 0 fs') 73 st1)
        | _, _, st1 => push (.fail 72) st1
  | .ret vs, st =>
      match pop st with
      | (s, st0) =>
        match X.main, s.cells,
            (match plumbsS X s.pre st0 with | st' => need (fasOk st' (st'.fas ++ st'.fasOut)) 49 st') with
        | true, d :: one :: _, st1 =>
            put (.jump one d one) (put (.set d .halt) (need (holds st1.sc one 1) 80 st1))
        | true, _, st1 => push (.fail 81) st1
        | false, _, st1 =>
            match plumbs X s.mid (retCopies (cell0 s) (Nat.add 2 np) (cellsOf loc vs)
                (need (postOk X st1.sc np (cellsOf loc vs)) 84 st1)) with
            | st2 => put (.jump (cell0 s) 0 1) (need (holds st2.sc (cell0 s) 1) 82 st2)

/-- **A `match`'s arms**, arm `j` on, each from the branch point's scope `sc0` and written cells
(`ent`), its offset filed for slot `first + j`, each but the last ending with a jump to the join
`jn`, or, chained (`nx = [en2, xn, nf]`), each ending with the next `match`'s table jump; the
written cells joined over the arms. -/
noncomputable def emitArms (X : Ctx) (loc : Trie ℕ) (fs np first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope)
    (ent : St) : ℕ → List (List Core.Stmt) → St → St
  | _, [], st => st
  | j, a :: as, st =>
      match { fork sc0 ent st with tbl := (Nat.add first j, .pc st.pc) :: st.tbl } with
      | sF =>
      match nest sF (emitL X loc fs np a (open1 sF)) with
      | sA =>
        match (match nx, as.isEmpty with
            | en2 :: xn :: nf :: _, _ => put (.jump one en2 fpc) (put (.slot xn nf en2) sA)
            | _, true => sA
            | _, false => put (.jump one jn fpc) sA) with
        | sJ =>
          bif as.isEmpty then sJ else
            match emitArms X loc fs np first jn one fpc nx sc0 ent (Nat.succ j) as sJ with
            | sR => { sR with may := Nat.lor sJ.may sR.may, must := Nat.land sJ.must sR.must }
end

/-! ## A function -/

/-- The state at a function's entry: the return registers and the parameters written (by the
caller), none in `main`; a loop helper's own frame pointer cell `fp0` written and the scope's `fp`. -/
def init (np : ℕ) (main : Bool) (fp0 : ℕ) (sites : List Site) : St :=
  match bif main then 0 else Nat.sub (Nat.shiftLeft 1 (Nat.add 2 np)) 1 with
  | w =>
    match bif has fp0 then setb w fp0 else w with
    | w' => ⟨0, [], sites, { fp := fp0 }, [], w', w', 0, [], false, [], []⟩

/-- **The emitter's run** over function `cf` at choices `A` in context `X`. -/
noncomputable def run (X : Ctx) (cf : Core.Fn) (A : Choices) : St :=
  emitL X (locTrieFrom A.locs 0 .nil) A.fs cf.params.length cf.body (init cf.params.length X.main A.fp0 A.sites)

/-- **The emitted code** of function `cf` at choices `A`. -/
noncomputable def emit (X : Ctx) (cf : Core.Fn) (A : Choices) : List EInstr := (run X cf A).out.reverse

end
end LeanVM.Guest.Emit
