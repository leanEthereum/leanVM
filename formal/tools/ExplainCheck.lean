/-
  The engine of `tools/explain-check.py`: `#explain_check NAME : STMT` evaluates a `decide +kernel`
  check by the kernel and, when it is false, steps the checker's head reduction itself, forcing every
  test, recursor major premise and matcher discriminant by the kernel, down to the first test that
  fails. Test-only: the script prepends this text to a copy of the module it explains, outside the build.
-/
open Lean Meta Elab Command

namespace ExplainCheck

/-- The kernel's weak head normal form. -/
def kwhnf (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) {} e with
  | .ok w => pure w
  | .error _ => throwError "explain-check: the kernel's weak head normal form failed"

def isFail (v : Expr) : Bool :=
  v.isConstOf ``Bool.false || v.isAppOfArity ``Option.none 1
def isOk (v : Expr) : Bool :=
  v.isConstOf ``Bool.true || v.isAppOfArity ``Option.some 2

/-- A number for the report: decimal below `2^64`, else hex with its bit length. -/
def showNat (n : Nat) : String :=
  if n < 2 ^ 64 then toString n
  else if n.log2 < 8192 then s!"0x{String.ofList (Nat.toDigits 16 n)} ({n.log2 + 1} bits)"
  else s!"<{n.log2 + 1}-bit number>"

/-- A term for the report: its large literals elided, cut to `w` characters. -/
def showE (e : Expr) (w : Nat := 400) : MetaM String := do
  let e := e.replace fun x => match x with
    | .lit (.natVal n) => if n ≥ 2 ^ 512 then some (mkConst (Name.mkSimple s!"⟨{n.log2 + 1}-bit⟩")) else none
    | _ => none
  let s := toString (← withOptions (fun o => o.set `pp.deepTerms.threshold (8 : Nat) |>.set `pp.proofs false) (ppExpr e))
  let s := s.replace "\n" " "
  return if s.length > w then (s.take w).toString ++ " …" else s

structure St where
  steps : Nat := 0
  /-- per descent: the walks' element counters, by the recursor's minor premises -/
  elems : Array (String × Nat) := #[]
  last : Option Name := none

abbrev M := StateRefT St MetaM

def say (s : String) : M Unit := IO.println s

def maxSteps : Nat := 5000000

/-- The values of a test's operands. -/
def leaf (e : Expr) (why : String) : M Unit := do
  say s!"LEAF {why}: {← showE e 600}"
  for a in e.getAppArgs do
    let ty ← inferType a
    if (← isDefEq ty (mkConst ``Nat)) then
      let v ← kwhnf a
      if let .lit (.natVal n) := v then
        if !a.isLit then say s!"  ARG {← showE a 200} = {showNat n}"
    else if (← isDefEq ty (mkConst ``Bool)) then
      let v ← kwhnf a
      say s!"  ARG {← showE a 200} = {v}"

/-- Definitions that only force or read, not named as a walk's owner. -/
def helpers : List String :=
  ["natSeq", "optSeq", "seqN", "bindO", "bseq", "seq", "getF", "cur", "lane", "fld", "leafAt", "natSeqL", "listSeq"]

def primTests : List Name :=
  [``Nat.beq, ``Nat.ble, ``Nat.blt, ``Nat.decEq, ``Nat.decLe, ``Nat.decLt, ``Decidable.decide, ``BEq.beq,
   ``bne, ``List.elem, ``List.contains]

/-- The leftmost test of a conjunction holds. -/
partial def guardHolds (e : Expr) : MetaM Bool := do
  let e := e.headBeta
  if e.isAppOfArity ``and 2 then guardHolds e.appFn!.appArg!
  else if e.isAppOfArity ``or 2 then return false
  else return (← kwhnf e).isConstOf ``Bool.true

/-- Report a descent into a test that fails. -/
def descend (e : Expr) (why : String) : M Unit := do
  let s ← get
  for (k, i) in s.elems do say s!"  ELEM {k} {i}"
  say s!"DESCEND {why} {← showE e}"
  let mut vals := #[]
  for a in e.getAppArgs do
    if a.isLit then continue
    if (← isDefEq (← inferType a) (mkConst ``Nat)) then
      if let .lit (.natVal n) ← kwhnf a then vals := vals.push (showNat n)
  unless vals.isEmpty do say s!"  WITH {", ".intercalate vals.toList}"
  set { s with elems := #[] }

/-- `e` evaluates to `false` or `none`: find why. -/
partial def blame (e0 : Expr) : M Unit := do
  let mut e := e0
  repeat
    modify fun s => { s with steps := s.steps + 1 }
    if (← get).steps > maxSteps then say "STOP the step limit"; return
    e := e.headBeta
    let f := e.getAppFn
    let args := e.getAppArgs
    if isFail e then
      say s!"LEAF the checker's {e} itself, at {(← get).last.getD `none}"; return
    match f with
    | .const n _ =>
      if n == ``and && args.size == 2 then
        if isFail (← kwhnf args[0]!) then descend args[0]! "&& left"; e := args[0]!
        else e := args[1]!
        continue
      if n == ``or && args.size == 2 then
        -- both sides false (`||` nests to the left): follow the right alternative if its guard (its leftmost
        -- test) holds, else the left ones
        if (← guardHolds args[1]!) then descend args[1]! "|| the alternative whose guard holds"; e := args[1]!
        else e := args[0]!
        continue
      if n == ``not && args.size == 1 then leaf e "negation of a true test"; return
      if n == ``cond && args.size == 4 then
        let c := args[1]!
        let cv ← kwhnf c
        let br := if cv.isConstOf ``Bool.true then args[2]! else args[3]!
        if isFail br.headBeta then
          if isFail cv then descend c "test false"; e := c; continue
          else leaf c "test true"; return
        e := br; continue
      if (n == ``ite || n == ``dite) && args.size == 5 then
        let iv ← kwhnf args[2]!
        let tk := iv.isAppOf ``Decidable.isTrue
        let br := if tk then args[3]! else args[4]!
        let br := if n == ``dite then mkApp br iv.appArg! else br
        if isFail br.headBeta then leaf args[1]! s!"condition {tk}"; return
        e := br; continue
      if primTests.contains n then leaf e "test false"; return
      let env ← getEnv
      -- a recursor or a matcher: force its major premises by the kernel, then one step
      if let some (.recInfo rv) := env.find? n then
        let mi := rv.getMajorIdx
        if h : mi < args.size then
          let w ← kwhnf args[mi]
          if n == ``List.rec && w.isAppOf ``List.cons then
            let key := s!"{(← get).last.getD `walk}"
            modify fun s =>
              let i := (s.elems.findIdx? (·.1 == key))
              match i with
              | some j => { s with elems := s.elems.modify j fun (k, c) => (k, c + 1) }
              | none => { s with elems := s.elems.push (key, 0) }
          let e' := mkAppN f (args.set! mi w)
          match ← reduceRecMatcher? e' with
          | some r =>
            -- a failure passed on from a major premise that failed (`Option.rec none k o`, `o` none)
            if isFail r.headBeta && isFail w then descend args[mi] "major premise fails"; e := args[mi]
            else e := r
            continue
          | none => leaf e "stuck recursor"; return
      if let some mi ← getMatcherInfo? n then
        let mut a := args
        let mut failed : Option Expr := none
        for k in [mi.getFirstDiscrPos:mi.getFirstDiscrPos + mi.numDiscrs] do
          if h : k < a.size then
            let w ← kwhnf a[k]
            if isFail w && failed.isNone then failed := some a[k]
            a := a.set k w
        match ← reduceMatcher? (mkAppN f a) with
        | .reduced r =>
          -- the match's failure is its discriminant's (`match walk … with | none => false`)
          match failed with
          | some d => if isFail r.headBeta then descend d "discriminant fails"; e := d else e := r
          | none => e := r
          continue
        | _ => leaf e "stuck match"; return
      match ← unfoldDefinition? e with
      | some e' =>
        if (`LeanVM).isPrefixOf n && !helpers.contains n.getString! then modify fun s => { s with last := n }
        e := e'; continue
      | none => leaf e "opaque"; return
    | .proj _ _ s =>
      let w ← kwhnf s
      match ← Meta.reduceProj? (e.updateProj! w) with
      | some r => e := mkAppN r args; continue
      | none => leaf e "stuck projection"; return
    | .letE _ _ v b _ => e := mkAppN (b.instantiate1 v) args; continue
    | .mdata _ b => e := mkAppN b args; continue
    | .lam .. => e := f.beta args; continue
    | _ => leaf e s!"stuck {f.ctorName}"; return

/-- Whether the kernel finds the two sides of an equality equal. -/
def kernelEq (a b : Expr) : M Bool := do
  match Kernel.isDefEq (← getEnv) (← getLCtx) a b with
  | .ok r => return r
  | .error _ => return false

/-- Both sides' values. -/
def sides (p : Expr) : M Unit := do
  for s in [p.appFn!.appArg!, p.appArg!] do
    let w ← kwhnf s
    say s!"  SIDE {← showE s 200} = {← showE w 600}"

/-- The check `stmt`: `lhs = true` is blamed on `lhs`, a conjunction part by part, any other
decidable statement reported with both sides' values. -/
partial def explainProp (p : Expr) : M Unit := do
  let p ← instantiateMVars p
  if p.isAppOfArity ``And 2 then
    explainProp p.appFn!.appArg!; explainProp p.appArg!; return
  if p.isAppOfArity ``Eq 3 && p.appArg!.isConstOf ``Bool.true then
    let l := p.appFn!.appArg!
    let v ← kwhnf l
    if v.isConstOf ``Bool.true then say "OK"; return
    say s!"FALSE {← showE l}"
    blame l; return
  -- `kernel_rfl` proves an equality of data by comparing its sides, `Decidable` or not.
  if p.isAppOfArity ``Eq 3 then
    if ← kernelEq p.appFn!.appArg! p.appArg! then say "OK"; return
    say s!"FALSE {← showE p}"
    sides p; return
  let d ← mkDecide p
  let v ← kwhnf d
  if v.isConstOf ``Bool.true then say "OK"; return
  say s!"FALSE {← showE p}"

syntax (name := explainCheck) "#explain_check " ident " : " term : command

@[command_elab explainCheck] def elabExplain : CommandElab := fun stx => do
  liftTermElabM do
    let p ← Term.elabType stx[3]
    Term.synthesizeSyntheticMVarsNoPostponing
    IO.println s!"CHECK {stx[1].getId}"
    let ((), _) ← (explainProp p).run {}
    IO.println "END"

end ExplainCheck
