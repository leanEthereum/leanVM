module

public import LeanVM.Pcs.Zk.Hybrids

/-!
# The logged random oracles of the Merkle-lazy world

`loggedBase` is `plainBase` with a log of what the bad events of the Merkle-lazy step read:
each query of `H`, each planted tree, each programmed point. `lazyWorldLogged` is the
Merkle-lazy world on the honest table with that log, and `M1` and `M2` are the bad events.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script findNonceM stackWordFast)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-- **What the logged random oracles record**: a query of `H`, the leaves of a planted tree, and a
point where `H` is programmed, the bytes of an opened leaf. -/
inductive LazyEvent where
  | hashed (data : Bytes)
  | planted (leaves : List Bytes)
  | opened (data : Bytes)

/-- The leaves an event plants. -/
def LazyEvent.leaves : LazyEvent → List Bytes
  | .planted leaves => leaves
  | _ => []

/-- The query of `H` in a query of the two random oracles, if it is one. -/
def hashedEvent : HFSpec.Domain → List LazyEvent
  | .inr (.inl data) => [.hashed data]
  | _ => []

/-- **The two random oracles, logged**: `plainBase` with each query of `H`, each planted tree
(`note`) and each programmed point appended to a log, oldest first. -/
noncomputable def loggedBase : RomBase (StateT (RomCache × List LazyEvent) ProbComp) where
  oracle t := StateT.mk fun s ↦
    (fun r ↦ (r.1, (r.2, s.2 ++ hashedEvent t))) <$> (HFS.romImpl t).run s.1
  program data digest := modify fun s ↦
    (s.1.cacheQuery (.inl data) digest, s.2 ++ [.opened data])
  note leaves := modify fun s ↦ (s.1, s.2 ++ [.planted leaves])

/-- **The Merkle-lazy world on the honest table with its log**: the bit, and the events in
order. -/
noncomputable def lazyWorldLogged (distinguisher : ZeroKnowledgeDistinguisher) :
    ProbComp (Bool × List LazyEvent) :=
  (fun r ↦ (r.1, r.2.2)) <$>
    ((simulateQ (lazyImpl loggedBase) (lazyGame false realPick distinguisher)).run'
      (Common.SimState.init Common.SState.zero)).run (∅, [])

/-- **Bad event `M1`**: `H` is queried at the bytes of a leaf of a planted tree, planted before
or after the query, and not after that leaf was opened. -/
def M1 (log : List LazyEvent) : Prop :=
  ∃ data before after, log = before ++ LazyEvent.hashed data :: after ∧
    LazyEvent.opened data ∉ before ∧ ∃ event ∈ log, data ∈ event.leaves

/-- **Bad event `M2`**: two leaves among those of all the planted trees have the same bytes. -/
def M2 (log : List LazyEvent) : Prop := ¬ (log.flatMap LazyEvent.leaves).Nodup

end LeanPcs.Zk

end
