module

public import X86Bridge.WitRelC
public import X86Bridge.WitNodeRel

/-!
# `Prove_2`'s obligations, named

`ProveObl F G` splits what `WitNodeRel.ProveRel` asks of the prover model into the parts of `Prove_2`: the executor's
refusal (`exec`: `Execute_execute_scalars`), the proof being defined, a grind finding a nonce (`defined`), the proof's
stream and Merkle openings being `formal/`'s (`stream`, `openings`: the phases' words), and the proof's paths being
well formed (`shape`). Each is over the prover model `F.prove` on the hints `guestStreams` and the statement digest of a
node.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM.Node LeanVM.Prover LeanVM.Guest LeanVM.Guest.Prover
open X86.Pilot.NodeAggModel (Fns Guest Out ProofV)
open X86Bridge.Wire (openingOf)
open X86Bridge.Hash (eOf)

/-- **The hints and statement digest of a node `(s, w)`**: the model's `prove` is given `guestStreams` and the digest
of `s`, as elements. -/
def Honest (hints : List X86.Pilot.ADCallees.Strm) (pi : List X86.Model.V) (s : NodeStatement) (w : NodeWitness) :
    Prop :=
  strmE hints = (LeanVM.Guest.guestStreams (bytecodeWords guestProgram) (deployedSeed guestProgram) s w).map
      (fun p => (X86.Pilot.NewCall0XModel.nm p.1, p.2)) ∧
    eV pi = digestCells (statementDigest (deployedSeed guestProgram) s)

/-- **`formal/`'s proof of an execution** of the guest on the node's digest. -/
abbrev guestProof (s : NodeStatement) (t : Execution guestProgram) (rate : ℕ) : Option Proof :=
  Id.run (prove (m := Id) keccakF1600 guestProgram
    (PublicInput.ofDigest (statementDigest (deployedSeed guestProgram) s)) t rate (2 ^ 64 - 1))

/-- **`Prove_2`'s obligations** on the prover model, over a node's honest hints. -/
structure ProveObl (F : Fns) (G : Guest) : Prop where
  /-- The executor (`Execute_execute_scalars`, with the hint decoding) refuses where `formal/`'s `Exec.execute` does. -/
  exec : ∀ hints pi rate s w, Honest hints pi s w → ∀ e, guestExecution guestProgram s w = .error e →
    F.prove G hints pi rate = none
  /-- On an execution `formal/` makes, the proof is defined exactly where `formal/`'s is (every grind finds a
  nonce). -/
  defined : ∀ hints pi rate s w t, Honest hints pi s w → guestExecution guestProgram s w = .ok t →
    ((F.prove G hints pi rate).isSome = (guestProof s t rate).isSome)
  /-- The proof's stream is `formal/`'s: the announce, commit, out-of-domain, bus, table, public-input, Keccak, ring
  and opening phases' words. -/
  stream : ∀ hints pi rate s w t pv p, Honest hints pi s w → guestExecution guestProgram s w = .ok t →
    F.prove G hints pi rate = some pv → guestProof s t rate = some p →
    pv.stream.map (fun e => eOf e.1 e.2) = p.stream
  /-- The proof's Merkle openings, phase by phase, are `formal/`'s. -/
  openings : ∀ hints pi rate s w t pv p, Honest hints pi s w → guestExecution guestProgram s w = .ok t →
    F.prove G hints pi rate = some pv → guestProof s t rate = some p →
    pv.phases.map (·.map openingOf) = p.openings
  /-- Within a phase every path has the first path's height, and its siblings are 32 bytes. -/
  shape : ∀ hints pi rate pv, F.prove G hints pi rate = some pv →
    (∀ ph ∈ pv.phases, ∀ q ∈ ph, (ph.head?.map fun r => r.sibs.length).getD 0 ≤ q.sibs.length) ∧
      ∀ ph ∈ pv.phases, ∀ q ∈ ph, ∀ s ∈ q.sibs, s.length = 32

/-- `guestProve` by the executor's result. -/
theorem guestProve_eq (s : NodeStatement) (w : NodeWitness) (rate : ℕ) :
    Id.run (guestProve (m := Id) keccakF1600 guestProgram s w rate (2 ^ 64 - 1)) =
      match guestExecution guestProgram s w with
      | .ok t => guestProof s t rate
      | .error _ => none := by
  unfold guestProve
  cases guestExecution guestProgram s w <;> rfl

/-- **The obligations give `ProveRel`.** -/
theorem proveRel_of {F : Fns} {G : Guest} (h : ProveObl F G) : ProveRel F G := by
  intro hints pi rate s w hs hp
  have hH : Honest hints pi s w := ⟨hs, hp⟩
  rw [guestProve_eq]
  cases hx : guestExecution guestProgram s w with
  | error e =>
    dsimp only
    have := h.exec hints pi rate s w hH e hx
    refine ⟨by rw [this]; rfl, fun pv hpv => by rw [this] at hpv; cases hpv⟩
  | ok t =>
    dsimp only
    refine ⟨h.defined hints pi rate s w t hH hx, fun pv hpv => ?_⟩
    have hd := h.defined hints pi rate s w t hH hx
    rw [hpv] at hd
    cases hg : guestProof s t rate with
    | none => rw [hg] at hd; simp at hd
    | some p =>
      obtain ⟨h1, h2⟩ := h.shape hints pi rate pv hpv
      exact ⟨p, rfl, ⟨h.stream hints pi rate s w t pv p hH hx hpv hg,
        h.openings hints pi rate s w t pv p hH hx hpv hg, h1, h2⟩⟩

end X86Bridge.Wit

end
