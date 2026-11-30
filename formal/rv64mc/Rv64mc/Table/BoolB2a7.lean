/-
  Rv64mc.Table.BoolB2a7

  `MainSpecB`'s second contracts of wave 8's track B2a, batch 7, at the image:

  * `merkleRowsB`, `merkleRowsW`: `Transcript::merkle` with no abort, its rows' shape (`MerkleRowsB.RowsOk`, stated
    as `MidG.RowsOkL` for `verify_whir`), its heap use.
  * `digestFromHalvesW`: `Digest::from_halves` (total, no stop) with no heap use.
  * `verifyWhirB`, `verifyWhirW`: `verify_whir::<verify_stacked_opening::{closure#1}>` (function 74) with no abort
    from `VerifyWhirB.PreB`, its heap use `vwBudget`, at every `e₀.lowerHeap h` (`derive_config`'s value,
    `BoolB2a.deriveConfigBFW`, holds there, from `e₀`'s heap end `0x78000000`); `vwBudget_lt` bounds the budget below
    `2^23` with at most `512` stacked claims.
  * `verifyStackedOpeningB`, `verifyStackedOpeningW`: `verify_stacked_opening` (function 66) with no abort from
    `VerifyStackedOpeningB.PreB`, its heap use `svBudget`, at every `e₀.lowerHeap h`; `svBudget_lt` bounds the budget
    below `2^24` with at most `512` claims.

  Left as hypotheses: the environment facts (the allocator's `NEXT`, the carry-less multiplication table,
  `keccak_f`'s tables, the WHIR query tables, `merkle`'s and `sample_queries`' tables, `from_elem`'s and
  `Scaled::new`'s static words) and, for `derive_config`'s value, `e₀`'s heap end.

  ## Main results

  * the theorems above
-/

import Rv64mc.Proof.Whir.VerifyWhirB
import Rv64mc.Proof.Whir.VerifyStackedOpeningB
import Rv64mc.Table.BoolB1b
import Rv64mc.Proof.Transcript.MerkleRowsB
import Rv64mc.Table.BoolB0
import Rv64mc.Table.BoolB1a
import Rv64mc.Table.BoolB1a2
import Rv64mc.Table.BoolB1a3
import Rv64mc.Table.BoolB1b3
import Rv64mc.Table.BoolB1bI
import Rv64mc.Table.BoolB1c
import Rv64mc.Table.BoolB1c3
import Rv64mc.Table.BoolB1c4
import Rv64mc.Table.BoolB2a
import Rv64mc.Table.BoolB2a3
import Rv64mc.Table.BoolB2a4
import Rv64mc.Table.BoolB2a5
import Rv64mc.Table.BoolB2b2
import Rv64mc.Table.DigestT
import Rv64mc.Table.RuntimeT
import Rv64mc.Proof.Runtime.RaiseB

namespace Rv64mc.Table.BoolB2a7

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Proof.Whir

section

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hd : HashT.KeccakTables env)
include hnext hd

theorem merkleRowsB
    (hdat : DataRef.InData env (Transcript.MerkleT.tables Verifier.Transcript.Transcript.Merkle.link)) :
    Transcript.MerkleRowsB.specR env (liftProg fns) Idx.Verifier.Transcript.Transcript.Merkle
      Needs.Verifier.Transcript.Transcript.Merkle :=
  Transcript.MerkleRowsB.totalR env _ _ _ Verifier.Transcript.Transcript.Merkle.tmpl_eq
    Verifier.Transcript.Transcript.Merkle.wf hdat
    (needR := Needs.Verifier.Merkle.MerklePath.Root) (needC := Needs.Memcmp)
    (needA := Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc) (needH := Needs.Alloc.RawVec.HandleError)
    (by decide) (by decide) (by decide) (by decide)
    (BoolB1c2.rootW env hd hnext) (BoolB1c3.memcmpW env) (BoolB1a.allocW env hnext) (RuntimeT.handleError env)

theorem merkleRowsW
    (hdat : DataRef.InData env (Transcript.MerkleT.tables Verifier.Transcript.Transcript.Merkle.link)) :
    VerifyWhirB.MkW env (liftProg fns) Idx.Verifier.Transcript.Transcript.Merkle
      Needs.Verifier.Transcript.Transcript.Merkle := by
  have h := Transcript.MerkleRowsB.withinR (merkleRowsB env hnext hd hdat)
    fun hE => merkleRowsB (env.lowerHeap hE) hnext hd hdat
  refine Isa.TContract.mono h (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => ?_) fun _ _ _ _ _ _ _ h => h
  have hq := h.1.2.2.2
  exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, ⟨hq.1.1, fun he => ⟨congrArg BitVec.toNat (hq.1.2 he).1,
    fun j hj => (hq.1.2 he).2 j hj⟩⟩, hq.2⟩, h.2⟩

end

/-- `Digest::from_halves` with no heap use: `DigestFromHalvesT.total` (no stop) with `HoldsT.within` at budget `0`
    (the digest's bytes are owned, so `Placed`). -/
theorem digestFromHalvesW (env : Env) :
    VerifyWhirB.FhW env (liftProg fns) Idx.Verifier.Hash.Digest.FromHalves Needs.Verifier.Hash.Digest.FromHalves :=
  HoldsT.within (Pre := Hash.DigestFromHalvesT.PreT) (B := fun _ _ => 0) (DigestT.digestFromHalves env)
    (fun hE => DigestT.digestFromHalves (env.lowerHeap hE)) fun hE ret top regs m h hle => by
    obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨hO, hw⟩, -⟩, -⟩ := h
    have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
    refine ⟨hO, Runtime.WinB.InWin.lower hw ?_ hn (by omega)⟩
    have e := toNat_alignToDword (regs .x10)
    rcases hO.1 with h1 | h1
    · exact .inl (by simp only [Layouts.Digest.byteSize] at h1 ⊢; omega)
    · exact .inr (by omega)

section

variable (e₀ : Env) (hc : FieldT.ClmulTable e₀) (hk : HashT.KeccakTables e₀)
  (hq : DataRef.InData e₀ (Verifier.Whir.WhirQueries.tables Verifier.Whir.WhirQueries.link))
  (hmt : DataRef.InData e₀ (Transcript.MerkleT.tables Verifier.Transcript.Transcript.Merkle.link))
  (hst : DataRef.InData e₀ (SampleQueriesT.tables Verifier.Whir.SampleQueries.link))
  (hfe : DataRef.InData e₀ [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
    Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)])
  (hdiv : DataRef.InData e₀ [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
    Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = e₀.nextAddr)
  (hend : e₀.heapEnd = 0x78000000#64)
include hc hk hq hmt hst hfe hdiv hnext hend

/-- **`verify_whir::<verify_stacked_opening::{closure#1}>` with no abort** (function 74), at every
    `e₀.lowerHeap h`. -/
theorem verifyWhirB (h : Word) :
    VerifyWhirB.specB (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1
      Needs.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 :=
  VerifyWhirB.total (e₀.lowerHeap h) _ _ _ Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.tmpl_eq
    Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.wf (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (BoolB2a.deriveConfigBFW e₀ h hq hnext hend) (BoolB1a.allocW _ hnext) (RuntimeT.handleError _)
    (BoolB2b2.nextScalarsWE _ hk hnext) (BoolB1c.grindCheckW _ hk) (RuntimeT.panicBoundsCheck _)
    (BoolB1c.sampleW _ hk) (BoolB1c4.eMulW _ hc) (BoolB1a2.growOneEW _ hnext) (BoolB2a.subspaceNewW _ hc hnext)
    (digestFromHalvesW _) (BoolB2a5.readOodW _ hnext hk) (BoolB2a.sampleQueriesW _ hk hst hnext)
    (BoolB1b3.powersW _ hnext hc) (merkleRowsW _ hnext hk hmt) (BoolB2a.subspaceAtW _ hc hnext)
    (BoolB2a.novelEvalW _ hc hnext) (BoolB1a.baseMulW _ hc) (BoolB2a.extRowW _ hnext) (BoolB1a.reserveEW _ hnext)
    (BoolB0.foldRowW _ hc) (BoolB1a2.growOneGluedClaimW _ hnext) (BoolB1a.memcpyN _) (BoolB2a4.lanesOfW _ hnext)
    (BoolB1a3.fromElemOptionEW _ hnext hfe) (BoolB1c4.sumcheckW _ hk hnext hc) (BoolB1b3.concatSliceEW _ hnext)
    (RuntimeT.sliceIndexFail _) (BoolB2a4.evaluateBasisW _ hnext hc) (BoolB2a3.gluedWeightEvaluateW _ hc hnext)
    (BoolB1bI.multilinearEvalEW _ hnext hdiv hc)

/-- **`verify_whir`'s heap use** at every `e₀.lowerHeap h`: `NEXT` at most `vwBudget` higher. -/
theorem verifyWhirW (h : Word) :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1
      Needs.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (VerifyWhirB.PreB (e₀.lowerHeap h))
      (fun regs m r' m' => VerifyWhirT.PostT (e₀.lowerHeap h) regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + VerifyWhirB.vwBudget regs m)
      VerifyWhirT.Out :=
  VerifyWhirB.within (verifyWhirB e₀ hc hk hq hmt hst hfe hdiv hnext hend h) fun hE => by
    rw [Env.lowerHeap_lowerHeap]
    exact verifyWhirB e₀ hc hk hq hmt hst hfe hdiv hnext hend _

/-- **`verify_stacked_opening` with no abort** (function 66), at every `e₀.lowerHeap h`. -/
theorem verifyStackedOpeningB (h : Word) :
    VerifyStackedOpeningB.specB (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.VerifyStackedOpening
      Needs.Verifier.VerifyStackedOpening :=
  VerifyStackedOpeningB.total (e₀.lowerHeap h) _ _ _ Verifier.VerifyStackedOpening.tmpl_eq
    Verifier.VerifyStackedOpening.wf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (BoolB1a.allocW _ hnext) (BoolB1a.reserveEW _ hnext) (RuntimeT.handleError _) (BoolB1c.sampleW _ hk)
    (BoolB1b3.powersW _ hnext hc) (BoolB1b.dotSliceW _ hc) (verifyWhirB e₀ hc hk hq hmt hst hfe hdiv hnext hend h)

/-- **`verify_stacked_opening`'s heap use** at every `e₀.lowerHeap h`: `NEXT` at most `svBudget` higher. -/
theorem verifyStackedOpeningW (h : Word) :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.VerifyStackedOpening Needs.Verifier.VerifyStackedOpening
      (VerifyStackedOpeningB.PreB (e₀.lowerHeap h))
      (fun regs m r' m' => VerifyStackedOpeningT.PostT (e₀.lowerHeap h) regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + VerifyStackedOpeningB.svBudget regs m)
      VerifyStackedOpeningT.Out :=
  VerifyStackedOpeningB.within (verifyStackedOpeningB e₀ hc hk hq hmt hst hfe hdiv hnext hend h) fun hE => by
    rw [Env.lowerHeap_lowerHeap]
    exact verifyStackedOpeningB e₀ hc hk hq hmt hst hfe hdiv hnext hend _

end

end Rv64mc.Table.BoolB2a7

/-- info: 'Rv64mc.Table.BoolB2a7.merkleRowsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a7.merkleRowsW

/-- info: 'Rv64mc.Table.BoolB2a7.digestFromHalvesW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a7.digestFromHalvesW

/-- info: 'Rv64mc.Table.BoolB2a7.verifyWhirB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a7.verifyWhirB

/-- info: 'Rv64mc.Table.BoolB2a7.verifyWhirW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a7.verifyWhirW

/-- info: 'Rv64mc.Table.BoolB2a7.verifyStackedOpeningB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a7.verifyStackedOpeningB

/-- info: 'Rv64mc.Table.BoolB2a7.verifyStackedOpeningW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2a7.verifyStackedOpeningW

/-- info: 'Rv64mc.Proof.Whir.VerifyWhirB.vwBudget_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.VerifyWhirB.vwBudget_lt

/-- info: 'Rv64mc.Proof.Whir.VerifyStackedOpeningB.svBudget_lt' depends on axioms: [propext, Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Whir.VerifyStackedOpeningB.svBudget_lt
