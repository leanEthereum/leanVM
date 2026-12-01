module

public import X86Bridge.WitMatchIn7

/-!
# The children's pool tasks (`witC`)

`WitCPin F`: the model's child task (`replay_unchecked` and `gen_verify`) is `formal/`'s: it returns exactly where
`childOf` accepts the child (`acc`, `ret`), with the fresh point and the hints `childHints` pushes (`ret`). A choice of
the model, as `CountOk` is, and true of the Rust's task, which `childOf` transcribes (`Replay.replayUnchecked`,
`fitsGuestCaps`); the x86 side of it is `Witness`'s replay and `gen_verify`'s proofs. `witc_fields` reads the pool's
results through it, and `hv_of` is `allHints_honest`'s `hv`.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Pilot.NodeAggModel (Fns In Region Defer item kbc)
open X86.Pilot.FvPModel (nodeIn proofV)
open X86Bridge.BatchAD (vE)

/-- **A child's statement as `childOf` builds it**, before any of its checks: the child's claims, the DA digest of
its root, and the carried claim at its proof's point. -/
def childStmt (table : Array K) (ch : AggregateClaims × AggregateProof) : NodeStatement :=
  ⟨⟨ch.1.leanXmss, ch.1.leanSphincs, daDigest ch.1.daCommitment⟩,
    Batch.claimFromSums ch.2.bytecodePoint (Batch.bytecodeSums table ch.2.bytecodePoint)⟩

/-- **The model's child task is `formal/`'s**, given the child's statement's digest as elements: on a child `aggregate`
builds (`childOf`) from a proof whose Merkle siblings are 32 bytes each (`SibsW`, as the decoder reads them), the
task returns the fresh point and the hints `childHints` (`ret`); on a child whose point has the
table's variables, it returns only where `childOf` accepts the child (`acc`). -/
structure WitCPin (F : Fns) (bytecode : List K) (table : Array K) (seed : Digest) (nT : ℕ) (iv : List UInt8)
    (kb : ℕ) : Prop where
  ret : ∀ (cl : AggregateClaims) (q : X86.Pilot.FvPModel.ProofW) (pi : List X86.Model.V)
    (x : Child × Array E × Array E), SibsW (proofV q) →
    childOf bytecode table seed (cl, (EndDecode.proofOf q).toProof) = .ok x →
    eV pi = digestCells (statementDigest seed x.1.statement) →
    ∃ pt hs, F.witC nT iv kb pi (proofV q) = some (pt, hs) ∧ pt.map vE = x.1.freshClaim.bytecodePoint ∧
      pt.length = Nat.log2 table.size ∧ strmE hs = pushStrm (LeanVM.Guest.Prover.childHints bytecode x.1)
  acc : ∀ (cl : AggregateClaims) (q : X86.Pilot.FvPModel.ProofW) (pi : List X86.Model.V),
    (EndDecode.proofOf q).toProof.bytecodePoint.length = Nat.log2 table.size →
    eV pi = digestCells (statementDigest seed (childStmt table (cl, (EndDecode.proofOf q).toProof))) →
    (F.witC nT iv kb pi (proofV q)).isSome →
    ∃ x, childOf bytecode table seed (cl, (EndDecode.proofOf q).toProof) = .ok x

/-- **The pool's child results**: child `k`'s fresh point and hints are `formal/`'s. -/
theorem witc_fields {F : Fns} {c : X86.Pilot.FvPModel.CompiledV} {i : X86.Pilot.FvPModel.InputW} {table : Array K}
    {seed : Digest} {chs : List (Child × Array E × Array E)}
    (hW : WitCPin F table.toList table seed (nodeIn (X86.Pilot.FvPModel.progOf c) i).nTable
      (nodeIn (X86.Pilot.FvPModel.progOf c) i).iv (kbc (nodeIn (X86.Pilot.FvPModel.progOf c) i)))
    (R : ChRel (nodeIn (X86.Pilot.FvPModel.progOf c) i) (EndDecode.inputOf i).toInput table seed chs)
    {rx rs : Region} {pis : List (List X86.Model.V)} {ws : List (List X86.Model.V × List X86.Pilot.ADCallees.Strm)}
    (hws : (List.range ((nodeIn (X86.Pilot.FvPModel.progOf c) i).children.length + rx.rawOrder.length +
      rs.rawOrder.length)).mapM (item F (nodeIn (X86.Pilot.FvPModel.progOf c) i) rx rs pis) = some ws)
    (hpis : ∀ k (hk : k < chs.length), eV (pis.getD k []) = digestCells (statementDigest seed chs[k].1.statement)) :
    ∀ k (hk : k < chs.length), ((ws.getD k ([], [])).1.map vE = chs[k].1.freshClaim.bytecodePoint ∧
      (ws.getD k ([], [])).1.length = Nat.log2 table.size ∧
      strmE (ws.getD k ([], [])).2 = pushStrm (LeanVM.Guest.Prover.childHints table.toList chs[k].1)) := by
  intro k hk
  obtain ⟨hl1, hl2⟩ := chs_length R
  have hkI : k < (nodeIn (X86.Pilot.FvPModel.progOf c) i).children.length := by omega
  have hki : k < i.children.length := by simpa [nodeIn] using hkI
  have h2 := mapM_forall₂ hws
  have hlen := h2.length_eq
  simp only [List.length_range] at hlen
  have a := (List.forall₂_iff_get.mp h2).2 k (by simp only [List.length_range]; omega) (by omega)
  simp only [List.get_eq_getElem, List.getElem_range] at a
  have hco := (List.forall₂_iff_get.mp R.fa).2 k (by omega) hk
  simp only [List.get_eq_getElem] at hco
  have hd : (EndDecode.inputOf i).toInput.children[k]'(by omega) =
      ((EndDecode.claimsOf i.children[k].1).toClaims, (EndDecode.proofOf i.children[k].2).toProof) := by
    simp [EndDecode.inputOf, Decode.InputW.toInput, Decode.toChild, EndDecode.childOf]
  rw [hd] at hco
  unfold item at a
  have hlt : k < (nodeIn (X86.Pilot.FvPModel.progOf c) i).children.length := hkI
  simp only [hlt, ↓reduceIte] at a
  have hpr : (nodeIn (X86.Pilot.FvPModel.progOf c) i).proofs.getD k ⟨[], []⟩ = proofV i.children[k].2 := by
    simp [nodeIn, List.getD_eq_getElem?_getD, hki]
  rw [hpr] at a
  have hsb : SibsW (proofV i.children[k].2) := hpr ▸ R.sibs k
  obtain ⟨pt, hs, hw, hp, hlp, hh⟩ := hW.ret _ _ _ _ hsb hco (hpis k hk)
  rw [hw] at a
  have e := Option.some.inj a
  rw [List.getD_eq_getElem _ _ (by omega), ← e]
  exact ⟨hp, hlp, hh⟩

end X86Bridge.Wit

end
