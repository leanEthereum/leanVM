module

public import LeanVM.Pcs.Zk.Hybrids

/-!
# The Merkle-lazy step: its bad events and its parts

`rom_close_lazy_of`: the Merkle-lazy step `RomCloseLazy` from three parts, each a statement here.

* `MerkleUntilBad`: hybrid `H1` (`romWorld`) and the Merkle-lazy world on the honest table are one
  run until `H` is asked at the bytes of a planted leaf that is not opened (`M1`) or two planted
  leaves have the same bytes (`M2`), events of the log of `lazyWorldLogged`.
* `M1Le`, `M2Le`: the two events are rare.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-- **What the logged random oracles record**: a query of `H`, with its input, the leaves of a
planted tree, and a point where `H` is programmed, the bytes of an opened leaf. -/
inductive LazyEvent where
  | hashed (input : Bytes)
  | planted (leaves : List Bytes)
  | opened (data : Bytes)

/-- The leaves an event plants. -/
def LazyEvent.leaves : LazyEvent → List Bytes
  | .planted leaves => leaves
  | _ => []

/-- The query of `H` in a query of the two random oracles, if it is one. -/
def hashedEvent : HFSpec.Domain → List LazyEvent
  | .inr (.inl input) => [.hashed input]
  | _ => []

/-- **The two random oracles, logged**: `plainBase` with each query of `H`, each planted tree and
each programmed point appended to a log, oldest first. -/
noncomputable def loggedBase : RomBase (StateT (RomCache × List LazyEvent) ProbComp) where
  oracle t := StateT.mk fun s ↦
    (fun r ↦ (r.1, (r.2, s.2 ++ hashedEvent t))) <$> (HFS.romImpl t).run s.1
  program data digest := modify fun s ↦
    (s.1.cacheQuery (.inl (hKey data)) digest, s.2 ++ [.opened data])
  note leaves := modify fun s ↦ (s.1, s.2 ++ [.planted leaves])

/-- **The Merkle-lazy world on the honest table with its log**: the bit, and the events in
order. -/
noncomputable def lazyWorldLogged (distinguisher : ZeroKnowledgeDistinguisher) :
    ProbComp (Bool × List LazyEvent) :=
  (fun r ↦ (r.1, r.2.2)) <$>
    ((simulateQ (lazyImpl loggedBase) (lazyGame false realPick distinguisher)).run'
      (Common.SimState.init Common.KState320.zero)).run (∅, [])

/-- **Bad event `M1`**: `H` is queried at the input of the hash for the bytes of a leaf of a
planted tree (`hKey`), planted before or after the query, and not after that leaf was opened. -/
def M1 (log : List LazyEvent) : Prop :=
  ∃ data before after, log = before ++ LazyEvent.hashed (hKey data) :: after ∧
    LazyEvent.opened data ∉ before ∧ ∃ event ∈ log, data ∈ event.leaves

/-- **Bad event `M2`**: two leaves among those of all the planted trees have the same bytes. -/
def M2 (log : List LazyEvent) : Prop := ¬ (log.flatMap LazyEvent.leaves).Nodup

/-- **`H1` and the Merkle-lazy world on the honest table are one run until `M1` or `M2`.** -/
def MerkleUntilBad : Prop :=
  ∀ distinguisher : ZeroKnowledgeDistinguisher,
    Pr{let b ← romWorld distinguisher}[b = true] ≤
        Pr{let b ← lazyWorld false realPick distinguisher}[b = true] +
          Pr{let z ← lazyWorldLogged distinguisher}[M1 z.2 ∨ M2 z.2] ∧
      Pr{let b ← lazyWorld false realPick distinguisher}[b = true] ≤
        Pr{let b ← romWorld distinguisher}[b = true] +
          Pr{let z ← lazyWorldLogged distinguisher}[M1 z.2 ∨ M2 z.2]

/-- **`M1` is rare.** -/
def M1Le : Prop :=
  ∀ (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat), distinguisher.CallsAtMost Q →
    Pr{let z ← lazyWorldLogged distinguisher}[M1 z.2] ≤ ENNReal.ofReal (m1Error Q)

/-- **`M2` is rare.** -/
def M2Le : Prop :=
  ∀ distinguisher : ZeroKnowledgeDistinguisher,
    Pr{let z ← lazyWorldLogged distinguisher}[M2 z.2] ≤ ENNReal.ofReal m2Error

/-- **The Merkle-lazy step from its parts.** -/
theorem rom_close_lazy_of (huntil : MerkleUntilBad) (hm1 : M1Le) (hm2 : M2Le) :
    RomCloseLazy := by
  intro distinguisher Q hD
  have hbad : Pr{let z ← lazyWorldLogged distinguisher}[M1 z.2 ∨ M2 z.2] ≤
      ENNReal.ofReal (lazyError Q) := by
    refine (prEvent_or_le _ _ _).trans ?_
    refine (add_le_add (hm1 distinguisher Q hD) (hm2 distinguisher)).trans ?_
    rw [← ENNReal.ofReal_add
      (by unfold m1Error leafBadError foldInKError; push_cast; positivity)
      (by unfold m2Error; positivity)]
    exact ENNReal.ofReal_le_ofReal (by unfold lazyError; push_cast; exact le_rfl)
  obtain ⟨h1, h2⟩ := huntil distinguisher
  exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩

end LeanPcs.Zk

end
