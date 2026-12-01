module

public import X86Bridge.WitRun

/-!
# The batching: the model's `F.batch` on `formal/`'s shape

`BatchPin F` is the on-shape equation (audit 6 M3): where the model's arguments (the table's words, the children's
statement digests, the claims, the claims' sums) read as `formal/`'s `aggregateDeferredClaims` arguments, `F.batch`
returns, read as `E`, what `formal/` returns: the hints' streams and the reduced claim, or nothing. It restricts the
model only on that shape (`BatchADPost.post_formal` is its memory-level counterpart); off it the Rust still returns
something and nothing is asked. `batch_of` reads `RunTrace`'s batching call through it.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 X86.Model LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Guest.Prover
open LeanVM.FvEntry.Batch (aggregateDeferredClaims)
open X86.Pilot.NodeAggModel (Fns Defer)
open X86Bridge.BatchAD (vE)

/-- The batching's arguments as `formal/`'s: the children's claims and sums. -/
structure BatchShape (children : List ChildClaims) (sums : List (Array E))
    (pis : List (List V)) (claims : List Defer) (ss : List V) : Prop where
  pis : pis.map eV = children.map fun c => digestCells c.publicInput
  claims : claims.map (fun d => (d.1.map vE, vE d.2)) =
    children.flatMap fun c => [(c.freshClaim.bytecodePoint, c.freshClaim.bytecodeValue),
      (c.carriedClaim.bytecodePoint, c.carriedClaim.bytecodeValue)]
  sums : ss.map vE = sums.flatMap Array.toList

/-- **The model's batching is `formal/`'s on the shape.** -/
def BatchPin (F : Fns) : Prop :=
  ∀ (table : Array K) (children : List ChildClaims) (sums : List (Array E)) (pis : List (List V))
    (claims : List Defer) (ss : List V),
    BatchShape children sums pis claims ss →
    (F.batch (table.toList.map (·.toBitVec)) pis claims ss).map
        (fun r => (strmE r.1, r.2.1.map vE, vE r.2.2)) =
      (aggregateDeferredClaims table children sums).map
        fun r => (pushStrm (batchPushes r.1), r.2.bytecodePoint, r.2.bytecodeValue)

/-- **The batching call's result** where it has the shape and `formal/` returns `(hints, reduced)`: its streams are
`batchPushes hints`' and its claim is `reduced`. -/
theorem batch_of {F : Fns} (hp : BatchPin F) {table : Array K} {children : List ChildClaims}
    {sums : List (Array E)} {pis : List (List V)} {claims : List Defer} {ss : List V}
    (hs : BatchShape children sums pis claims ss) {bh : List X86.Pilot.ADCallees.Strm}
    {defer : Defer} (hb : F.batch (table.toList.map (·.toBitVec)) pis claims ss = some (bh, defer))
    {hints : BatchingHints} {reduced : DeferredBytecodeClaim}
    (hf : aggregateDeferredClaims table children sums = some (hints, reduced)) :
    strmE bh = pushStrm (batchPushes hints) ∧ defer.1.map vE = reduced.bytecodePoint ∧
      vE defer.2 = reduced.bytecodeValue := by
  have e := hp table children sums pis claims ss hs
  rw [hb, hf] at e
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
  exact e

/-- **The batching is `formal/`'s failing too**: where `formal/` returns nothing, so does the model. -/
theorem batch_none {F : Fns} (hp : BatchPin F) {table : Array K} {children : List ChildClaims}
    {sums : List (Array E)} {pis : List (List V)} {claims : List Defer} {ss : List V}
    (hs : BatchShape children sums pis claims ss)
    (hf : aggregateDeferredClaims table children sums = none) :
    F.batch (table.toList.map (·.toBitVec)) pis claims ss = none := by
  have e := hp table children sums pis claims ss hs
  rw [hf, Option.map_none] at e
  exact Option.map_eq_none_iff.mp e

end X86Bridge.Wit

end
