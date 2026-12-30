/-
  LeanVM.Compiler.LoopCheck

  The loop-shape check of a placed function (`loopB`): the reservations of a placed function's calls are
  static facts of the program, the loop counts its call sites carry those of the loop helpers'
  runs.
-/

module

public import LeanVM.Compiler.Place
public import LeanVM.Core.Memory.Static
public import LeanVM.Core.Memory.Alloc

/-!
# The loop-shape check

A placed call site reserves its callee's frames at once: one frame for a callee that is no loop
helper, and for a loop helper's run its frames and the phantom's (`CallSite.loop`). The count is
placement data (`loopCount`: the loop table's exit bound, the start `g^lo` read off the constant
of the call's first argument), so `loopB` checks it against the program:

* a loop helper (`Fn.loop`) has main's loop shape (`Memory.loopShape`: `pre ++ [callIf c f (i' ::
  rest), ret []]`, `i' = i·g`, `c = i·g + end`, no `ret` in `pre`), its end the loop table's
  constant exit bound `g^hi`, or its second parameter when the table has none;
* a placed call site carries a loop count exactly when its callee is named a loop helper; a
  constant count `n` is `hi + 1 - st` for the table's `hi`, at least two; a bound count reads the
  end from the call's second argument cell; the start `g^st` is a constant every core call of that
  callee in the function passes as its first argument, defined before the call on every path to
  it (`startL`);
* an untaken conditional call of a loop helper reserves the phantom's frame only (`skipL`): for a
  constant count the function makes no conditional call of the callee, for a bound count each
  conditional call's guard is the sum of its start and its end (`guardOk`), so it is untaken only
  when the end is the start;
* a fused dispatch calls no loop helper and has at most `maxCells` callees.

`Complete/LoopRes.lean` proves that on a valid run of a program whose functions pass the check,
every call site's reservation is its callee's run (`LoopRes`).
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory

@[expose] public section

mutual
/-- The call sites of a placed block. -/
def callSites : List PStmt → List CallSite
  | [] => []
  | .call _ c :: ss => c :: callSites ss
  | .ite _ _ _ _ zero _ _ _ nonzero :: ss => callSites zero ++ callSites nonzero ++ callSites ss
  | .chain _ _ _ _ _ _ _ stages :: ss => callSitesStages stages ++ callSites ss
  | _ :: ss => callSites ss

/-- The call sites of a chain's stages. -/
def callSitesStages : List (List (List PStmt)) → List CallSite
  | [] => []
  | st :: sts => callSitesArms st ++ callSitesStages sts

/-- The call sites of a stage's arms. -/
def callSitesArms : List (List PStmt) → List CallSite
  | [] => []
  | a :: as => callSites a ++ callSitesArms as
end

mutual
/-- The callees of a placed block's loop helper closing calls. -/
def loopNexts : List PStmt → List FnId
  | [] => []
  | .loopNext _ callee _ _ _ _ _ _ :: ss => callee :: loopNexts ss
  | .ite _ _ _ _ zero _ _ _ nonzero :: ss => loopNexts zero ++ loopNexts nonzero ++ loopNexts ss
  | .chain _ _ _ _ _ _ _ stages :: ss => loopNextsStages stages ++ loopNexts ss
  | _ :: ss => loopNexts ss

/-- The loop helper closing calls' callees of a chain's stages. -/
def loopNextsStages : List (List (List PStmt)) → List FnId
  | [] => []
  | st :: sts => loopNextsArms st ++ loopNextsStages sts

/-- The loop helper closing calls' callees of a stage's arms. -/
def loopNextsArms : List (List PStmt) → List FnId
  | [] => []
  | a :: as => loopNexts a ++ loopNextsArms as
end

mutual
/-- The fused dispatches of a placed block: callees, frame pointer cell, selector cell. -/
def dispatchSites : List PStmt → List (List FnId × Cell × Cell)
  | [] => []
  | .dispatch _ callees nfp _ x _ _ _ _ _ _ :: ss => (callees, nfp, x) :: dispatchSites ss
  | .ite _ _ _ _ zero _ _ _ nonzero :: ss => dispatchSites zero ++ dispatchSites nonzero ++ dispatchSites ss
  | .chain _ _ _ _ _ _ _ stages :: ss => dispatchSitesStages stages ++ dispatchSites ss
  | _ :: ss => dispatchSites ss

/-- The dispatches of a chain's stages. -/
def dispatchSitesStages : List (List (List PStmt)) → List (List FnId × Cell × Cell)
  | [] => []
  | st :: sts => dispatchSitesArms st ++ dispatchSitesStages sts

/-- The dispatches of a stage's arms. -/
def dispatchSitesArms : List (List PStmt) → List (List FnId × Cell × Cell)
  | [] => []
  | a :: as => dispatchSites a ++ dispatchSitesArms as
end

/-- The first argument of a call is the constant `g^st` of the constants `env` defined before
it. -/
def startArg (st : ℕ) (env : List (V × E)) (args : List V) : Bool :=
  match args.head? with
  | some a => (lookupV a env).any fun w => constOk w st
  | none => false

/-- The constants a statement adds to those defined before what follows it: its own, if it is a
constant atom. -/
def envAfter (env : List (V × E)) : Stmt → List (V × E)
  | .atom (.const x w) => (x, w) :: env
  | _ => env

mutual
/-- **The start of `f`'s calls**: every call of `f` the statement makes (a call, a conditional
call, a dispatch naming it) passes as its first argument the constant `g^st`, one of the
constants `env` defined before it on every path to it (earlier in its block or in an enclosing
one). -/
def startS (f : FnId) (st : ℕ) (env : List (V × E)) : Stmt → Bool
  | .ite _ z n => startL f st env z && startL f st env n
  | .match_ _ arms => startA f st env arms
  | .call g args _ => g != f || startArg st env args
  | .callIf _ g args => g != f || startArg st env args
  | .dispatch _ gs args _ => !gs.contains f || startArg st env args
  | _ => true

/-- `startS` of a block, each statement after the constants of those before it. -/
def startL (f : FnId) (st : ℕ) (env : List (V × E)) : List Stmt → Bool
  | [] => true
  | s :: ss => startS f st env s && startL f st (envAfter env s) ss

/-- `startL` of a `match`'s arms. -/
def startA (f : FnId) (st : ℕ) (env : List (V × E)) : List (List Stmt) → Bool
  | [] => true
  | a :: as => startL f st env a && startA f st env as
end

/-- The `add` atoms a statement adds to those defined before what follows it: its own, if it is
one, `d = a + b` as `(d, a, b)`. -/
def addsAfter (ads : List (V × V × V)) : Stmt → List (V × V × V)
  | .atom (.add d a b) => (d, a, b) :: ads
  | _ => ads

/-- Two words are equal, compared limb by limb (the kernel reduces `K`'s equality, not `E`'s). -/
def sameW (w w' : E) : Bool :=
  decide (w.limb 0 = w'.limb 0) && decide (w.limb 1 = w'.limb 1) && decide (w.limb 2 = w'.limb 2)

/-- Two values are equal wherever the constants `env` hold: the same value, or two constants of
one word. -/
def sameV (env : List (V × E)) (a b : V) : Bool :=
  (Nat.beq a.idx b.idx && decide (a = b)) ||
    match lookupV a env, lookupV b env with
    | some w, some w' => sameW w w'
    | _, _ => false

/-- The guard `cv` of a conditional call with arguments `a0 :: a1 :: _` is one of the `add` atoms
`ads`, `cv = x + y`, of the values `a0` and `a1` (in either order): zero exactly when they are
equal. -/
def guardOk (env : List (V × E)) (ads : List (V × V × V)) (cv : V) (args : List V) : Bool :=
  match args, lookupV cv ads with
  | a0 :: a1 :: _, some (x, y) =>
      (sameV env x a0 && sameV env y a1) || (sameV env x a1 && sameV env y a0)
  | _, _ => false

mutual
/-- **The untaken calls of `f`**: for `st = some s`, every conditional call of `f` the statement
makes passes as its first argument the constant `g^s` and is guarded by the sum of its first two
arguments (`guardOk`), the constants `env` and the `add` atoms `ads` defined before it on every
path to it; for `st = none`, the statement makes no conditional call of `f`. -/
def skipS (f : FnId) (st : Option ℕ) (env : List (V × E)) (ads : List (V × V × V)) :
    Stmt → Bool
  | .ite _ z n => skipL f st env ads z && skipL f st env ads n
  | .match_ _ arms => skipA f st env ads arms
  | .callIf cv g args => g != f || match st with
      | some s => startArg s env args && guardOk env ads cv args
      | none => false
  | _ => true

/-- `skipS` of a block, each statement after the constants and `add` atoms of those before it. -/
def skipL (f : FnId) (st : Option ℕ) (env : List (V × E)) (ads : List (V × V × V)) :
    List Stmt → Bool
  | [] => true
  | s :: ss => skipS f st env ads s && skipL f st (envAfter env s) (addsAfter ads s) ss

/-- `skipL` of a `match`'s arms. -/
def skipA (f : FnId) (st : Option ℕ) (env : List (V × E)) (ads : List (V × V × V)) :
    List (List Stmt) → Bool
  | [] => true
  | a :: as => skipL f st env ads a && skipA f st env ads as
end

/-- **A call site's loop count is its callee's run**, in a function of body `body`, for the loop
table `lps`: none exactly for a callee not named a loop helper; a constant count `n = hi + 1 -
st ≥ 2` for the table's exit bound `hi`, the callee called unconditionally only, a bound count for
a loop without one, its end in the call's second argument cell, its conditional calls untaken only
at the end `g^st`; the start `g^st` the first argument of every call of the callee. -/
def siteOk (lps : Loops) (body : List Stmt) (cs : CallSite) : Bool :=
  match cs.loop with
  | none => !lps.contains cs.callee
  | some cnt => lps.contains cs.callee &&
      match (lps[cs.callee]?).map (·.hi), cnt with
      | some (some hi), .constant n =>
          Nat.ble 2 n && Nat.ble n (hi + 1) && Nat.blt hi (2 ^ 64 - 1) &&
            startL cs.callee (hi + 1 - n) [] body && skipL cs.callee none [] [] body
      | some none, .bound cell st => cs.args[1]? == some cell && startL cs.callee st [] body &&
          skipL cs.callee (some st) [] [] body
      | _, _ => false

/-- A fused dispatch calls no loop helper, through at most `maxCells` slots. -/
def dispatchOk (lps : Loops) (d : List FnId × Cell × Cell) : Bool :=
  d.1.all (fun f => !lps.contains f) && Nat.ble d.1.length (2 ^ 28)

/-- **A loop helper's shape**: for the loop table `lps`, a loop helper `tf` has the loop shape
(`loopShape`) at the table's exit bound. -/
def loopFnB (lps : Loops) (tf : TracedFn) : Bool :=
  !tf.core.loop || match lps[tf.core.id]? with
    | some li => (loopShape tf.core li.hi).isSome
    | none => false

/-- **The loop counts of a placement** `pf` of `tf`, for the loop table `lps`: its call sites'
counts are their callees' runs (`siteOk`), its dispatches call no loop helper (`dispatchOk`), no
call site or dispatch names the function itself (a loop helper's closing call is no call site),
and a loop helper's closing call (`loopNext`, whose callee frame is the next one, reserved with
the loop's block) is only a loop helper's, to itself. -/
def loopB (lps : Loops) (tf : TracedFn) (pf : Placed) : Bool :=
  (callSites pf.fn.body).all (fun cs => siteOk lps tf.core.body cs && cs.callee != tf.core.id) &&
    (dispatchSites pf.fn.body).all (fun d => dispatchOk lps d && !d.1.contains tf.core.id) &&
    (loopNexts pf.fn.body).all (fun g => g == tf.core.id && tf.core.loop)

end
end LeanVM.Compiler.Complete
