import LeanVM.Guest.Hints
import Spec.Guest.Prover
import LeanVM.Prover.Fast.Guest
import LeanVM.Guest.Limits
import LeanVM.Guest.Interp
import LeanVM.Guest.Renumber
import LeanVM.Guest.Expand
import LeanVM.Guest.Data.Source
import LeanVM.Guest.Data.Functions
import LeanVM.Guest.Code
import LeanVM.Guest.B1.Da.DualMath
import LeanVM.Cli.Common
import LeanVM.Cli.GuestCase

-- The statement's definitions and the executable's own code that calls them, compiled with the copies.
fast_copy_modules Spec Security LeanVM.Cli LeanVM.Guest.Word LeanVM.Guest.AcceptableChild
  LeanVM.Guest.Hints Common.LeanDa.WithHash

/-!
# `guest-diff`: the guest's mirror and hint generator against Rust executions

`lake exe guest-diff <case>...` reads cases written by the exporter's ignored test `guest_diff`
(`scripts/guest-export/src/export/guest_diff.rs`, format `leanvm-guest-diff 6`): a real
aggregation's statement `s`, iv, node witness `w`, the streams `aggregate` installed (captured
through the test-only `FORGE` hook, `crates/aggregation/src/hints.rs`) and its public input. For
each case it checks

* that `w` holds `s` (`NodeRelation`'s computable parts: every child's proof verifies, every raw
  signature verifies and every signature claim is a raw signature's or a child's, every raw leanPCS
  statement is that of its claims with their openings accepted and every listed statement is a raw
  one or a child's, the DA digest is that of the claim the directly checked matrix opens, else zero or
  a child's, the batching closes, the shapes) and within the deployed limits (`Limits`' parts);
* (i) that the statement's witness streams (`LeanVM.Guest.guestStreams`, `Spec/Guest/Prover.lean`)
  are the Rust streams, stream by stream and entry by entry;
* (iii) that the public input is `statementDigest iv s`;
* (ii) that the interpreter accepts the guest's core IR (`coreProgram`: the renumbered expansion
  of the source, which `guest-core --check` keeps equal to the data) on `main`, with the honest
  streams and that public input, and consumes every stream.

While a case's raw leanPCS statements are pending (`Case.pcsStreamsPending`), (i) leaves out their
streams (`pcsStreams`) and (ii) runs the guest on the Rust's streams, both reported.

It prints the first divergence of each check and exits with `1` if any check fails.
-/

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Guest
open LeanVM.Guest.Hints LeanVM.Guest.Coverage LeanVM.Guest.Interp LeanVM.Cli LeanVM.Cli.GuestCase

namespace GuestDiff

/-! ## The checks -/

/-- The bytecode the verifier reads the length of: `2^23` words, those of `logSize = 19`. -/
def bytecode : List K := List.replicate (2 ^ (Data.logSize + busBits)) 0

/-- `MatrixWitness.Opens`, its dot products computed and its commitment computed level by level as
the crate does (`LeanDa.commitCodewords`, on codewords of `2^14` symbols the statement's
`commitCells` of the matrix they form: `LeanDa.commitCodewords_eq_commitCells`), the dual codeword
of `z` as `dualAt` (`LeanDa.dualCodewordAt`: `Guest.B1.Da.dualAt_eq`). -/
def daOpens (root : Digest256) (z : E) (w : LeanVM.Da.MatrixWitness) : Bool :=
  let dual := (List.range (2 ^ LeanDa.logM)).map (LeanVM.Guest.B1.Da.dualAt z)
  1 ≤ w.rows.length && w.rows.length ≤ LeanDa.maxRows &&
    w.rows.all (·.length == 2 ^ LeanDa.logM) &&
    (LeanDa.commitCodewords keccakF1600 w.rows).toList == (LeanVM.Protocol.Digest256.toBytes root).toList &&
    w.rows.all fun row => (dual.zip row).foldl (fun acc (v, x) => acc + v * x.toE) 0 == 0

/-- Every raw signature of a kind verifies, and every claim of the kind is held as often as it is
declared, by raw signatures or in the children's lists (the sub-multiset, by counts), each by name. -/
def held {α W : Type} [BEq α] (children : List Child) (kind : String) (claims : List α)
    (raws : List (α × W)) (verifies : α → W → Bool) (listOf : Child → List α) :
    List (String × Bool) :=
  raws.zipIdx.map (fun ((claim, σ), i) => (s!"{kind} raw signature {i} verifies", verifies claim σ)) ++
    claims.zipIdx.map fun (claim, i) => (s!"{kind} claim {i} held as often as declared",
      claims.count claim ≤ (raws.map (·.1)).count claim +
        (children.map fun ch => (listOf ch).count claim).sum)

def digestEq (a b : Digest256) : Bool := a.toList == b.toList

/-- `NodeRelation`'s computable parts, each by name. -/
def nodeRel (c : Case) : List (String × Bool) :=
  let s := c.statement
  let w := c.witness
  let shaped := fun (d : BytecodeClaim) => d.bytecodePoint.length == Nat.log2 bytecode.length
  [("the statement's deferred claim is shaped", shaped s.deferredClaim)] ++
  w.children.zipIdx.flatMap (fun (ch, i) =>
    [(s!"child {i}'s deferred claim is shaped", shaped ch.statement.deferredClaim),
      (s!"child {i}'s proof verifies", verifyDeferred bytecode c.iv (statementDigest c.iv ch.statement)
        ch.freshClaim ch.proof)]) ++
  held w.children "leanXMSS" s.claims.xmss w.xmssSignatures (fun cl σ
      => LeanXmss.verify cl.1 cl.2 σ)
    (·.statement.claims.xmss) ++
  held w.children "leanSPHINCS" s.claims.sphincs w.sphincsSignatures (fun cl σ
      => Sphincs.verify cl.1 cl.2 σ)
    (·.statement.claims.sphincs) ++
  held w.children "leanPCS" s.claims.pcs w.pcsStatements (fun statement openings =>
      LeanPcs.statement (openings.map (·.1)) == some statement &&
        openings.all fun (claim, proof) => LeanPcs.verify claim proof)
    (·.statement.claims.pcs) ++
  (match w.daMatrix with
    | some (cl, m) =>
      [("the DA digest is the directly checked claim's", digestEq s.claims.daDigest
          (daClaimDigest cl)),
        ("the directly checked matrix opens its claim", daOpens cl.daRoot cl.membershipChallenge m)]
    | none =>
      [("the DA digest is zero or a child's", digestEq s.claims.daDigest zeroDigest ||
        w.children.any fun ch => digestEq ch.statement.claims.daDigest s.claims.daDigest)]) ++
  [if w.children = [] then
      ("the leaf defers the bytecode at zero", s.deferredClaim.bytecodePoint.all (· == 0))
    else ("the batching defers the statement's claim",
      (Batch.batch (Nat.log2 bytecode.length) (w.childClaims c.iv) w.batchingHints).map
        BytecodeClaim.toWords == some s.deferredClaim.toWords)]

/-- `Limits`' parts, each by name. -/
def limits (c : Case) : List (String × Bool) :=
  let w := c.witness
  w.children.zipIdx.flatMap (fun (ch, i) => ([(s!"child {i}'s stack log is at least {minChildStackLog}",
        match announcedLayoutAndRate bytecode ch.proof with
        | some (layout, _) => decide (minChildStackLog ≤ layout.stackLog)
        | none => true),
      (s!"child {i}'s stream is at most {childStreamCap} scalars",
        ((childRead bytecode c.iv ch).map (·.scalars.length)).getD 0 ≤ childStreamCap)] :
      List (String × Bool))) ++
  ([(s!"at most {Batch.maxRecursions} children", w.children.length ≤ Batch.maxRecursions),
    ("within the size budget",
      nodeWeight w.children.length ((w.daMatrix.map fun p => p.2.rows.length).getD 0)
        w.xmssSignatures.length w.sphincsSignatures.length (w.pcsStatements.map (·.2.length)).sum
        (w.children.map fun ch => ch.statement.claims.xmss.length +
          ch.statement.claims.sphincs.length + ch.statement.claims.pcs.length).sum ≤ nodeBudget)] :
    List (String × Bool))

def showLimbs (x : E) : String :=
  let (c0, c1, c2) := limbsOf x
  s!"({c0}, {c1}, {c2})"

/-- The first difference of two streams, if any. -/
def entryDiff (a b : List Entry) : Option String :=
  if a.length != b.length then some s!"{a.length} entries, Rust {b.length}" else
  (a.zip b).zipIdx.findSome? fun ((x, y), i) =>
    if x.length != y.length then some s!"entry {i}: {x.length} values, Rust {y.length}" else
    (x.zip y).zipIdx.findSome? fun ((u, v), j) =>
      if u == v then none else some s!"entry {i}, value {j}: {showLimbs u}, Rust {showLimbs v}"

/-- (i): every stream, against Rust's; and the streams' order of first push. -/
def streamDiffs (lean rust : Streams) : List String :=
  let names := (lean.map (·.1) ++ rust.map (·.1)).eraseDups
  let diffs := names.filterMap fun n =>
    match lean.lookup n, rust.lookup n with
    | some a, some b => (entryDiff a b).map (s!"stream `{n}`: " ++ ·)
    | some a, none => some s!"stream `{n}`: {a.length} entries, none in Rust"
    | none, some b => some s!"stream `{n}`: none, {b.length} entries in Rust"
    | none, none => none
  if diffs.isEmpty && lean.map (·.1) != rust.map (·.1) then
    [s!"the streams' order: {lean.map (·.1)}, Rust {rust.map (·.1)}"]
  else diffs

/-- The interpreter's discrete logarithm: a table below `2^16`, else Pohlig-Hellman. -/
def dlogOf (t : DlogTables) (small : Std.HashMap Nat Nat) (a : K) : Option Nat :=
  match small[keyOf a]? with
  | some n => some n
  | none => dlogWith t a

/-- `g^i ↦ i` below `2^16`. -/
def smallLogs : Std.HashMap Nat Nat := Id.run do
  let mut m : Std.HashMap Nat Nat := {}
  let mut x : K := 1
  for i in List.range (2 ^ 16) do
    m := m.insert (keyOf x) i
    x := x * g
  return m

/-- (ii): run `main` of the core IR; the error, or the streams left unread. -/
def runGuest (program : Core.Program) (c : Case) (streams : Streams) (pi : List E) :
    Option String :=
  let tables := DlogTables.build
  let small := smallLogs
  let cfg : Cfg := {
    program
    initMem := fun a => if a == gpowK 0 then pi[0]? else if a == gpowK 1 then pi[1]? else none
    logMem := c.logMemory
    dlog := dlogOf tables small
    streams }
  match run cfg 1 [] with  -- `main`, the expansion's first function (`FnId` `1`)
  | .error e => some e
  | .ok (_, st) =>
    match st.streams.filter (·.2 != []) with
    | [] => none
    | left => some s!"streams left unread: {left.map fun (n, es) => s!"`{n}` ({es.length})"}"

end GuestDiff

open GuestDiff

/-- A value and the milliseconds it took. -/
def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let start ← IO.monoMsNow
  let a ← IO.lazyPure f
  return (a, (← IO.monoMsNow) - start)

/-- The driver: `guest-diff [--no-rel] [--no-run] <case>...`; the flags skip the witness check and
the run. -/
def main (args : List String) : IO UInt32 := do
  let (flags, paths) := args.partition (·.startsWith "--")
  if paths.isEmpty || flags.any (· ∉ ["--no-rel", "--no-run"]) then
    IO.eprintln "usage: guest-diff [--no-rel] [--no-run] <case>..."
    return 2
  let program ← match Expand.expandProgram Data.guest with
    | .ok fns => pure (fns.map Core.Fn.renumber)
    | .error e => throw (IO.userError s!"expansion: {e}")
  let mut failed := false
  for path in paths do
    let start ← IO.monoMsNow
    let c ← readCase path
    IO.println s!"case {c.name} ({path}): {c.witness.children.length} children, \
      {c.statement.claims.xmss.length} leanXMSS, {c.statement.claims.sphincs.length} leanSPHINCS, \
      {c.statement.claims.pcs.length} leanPCS ({c.witness.pcsStatements.length} raw), \
      {if c.witness.daMatrix.isSome then "a blob matrix" else "no blob matrix"}, DA digest \
      {if c.statement.claims.daDigest == zeroDigest then "zero" else "nonzero"}, read in {(← IO.monoMsNow) - start} ms"
    let report := fun (what : String) (problem : Option String) (time : Nat) => do
      match problem with
      | none => IO.println s!"  {what}: ok ({time} ms)"
      | some p => IO.println s!"  {what}: FAILED ({time} ms): {p}"
      (← IO.getStdout).flush
      return problem.isSome
    if "--no-rel" ∉ flags then
      let (bad, time) ← timed fun _ => ((nodeRel c).find? (!·.2)).map (·.1 ++ " fails")
      failed := (← report "the witness holds the statement" bad time) || failed
      let (badL, timeL) ← timed fun _ => ((limits c).find? (!·.2)).map (·.1 ++ " fails")
      failed := (← report "the witness is within the limits" badL timeL) || failed
    let (streams, time) ← timed fun _ => LeanVM.Guest.guestStreams bytecode c.iv c.statement c.witness
    let (diff, time') ← timed fun _ => (streamDiffs (c.compared streams) (c.compared c.streams)).head?
    failed := (← report "(i) the honest streams are Rust's" diff (time + time')) || failed
    if c.pcsStreamsPending then
      IO.println "  (i) the raw leanPCS statements' streams: SKIPPED (pending `honestPushes`)"
    let pi := publicInput c.iv c.statement
    failed := (← report "(iii) the public input is the statement's digest"
      (if pi == c.publicInput then none
        else some s!"{pi.map showLimbs}, Rust {c.publicInput.map showLimbs}") 0) || failed
    if "--no-run" ∉ flags then
      -- while pending, the honest streams do not run the guest: the Rust's do
      let run := if c.pcsStreamsPending then c.streams else streams
      let (problem, time) ← timed fun _ => runGuest program c run pi
      let what := if c.pcsStreamsPending then "(ii) the interpreter runs main on the Rust's streams \
        (the honest ones SKIPPED)" else "(ii) the interpreter runs main"
      failed := (← report what problem time) || failed
  return if failed then 1 else 0
