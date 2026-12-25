/-
  LeanVM.Guest.B1.Main.SoundVX

  `main`, soundly, its witness decoded from the frame map, for any reader of the leanXMSS
  signature off `main_loop3`'s frames whose segment statement holds.
-/

module

public import LeanVM.Guest.B1.Main.Aggregate
public import LeanVM.Guest.B1.Da.Verify
public import LeanVM.Guest.B1.VerifySub.Interface
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.Data.ValNames.main_loop3
import LeanVM.Guest.Data.ValNames.main_loop4
import LeanVM.Guest.Data.ValNames.verify_lean_pcs_statement
import LeanVM.Guest.B1.Main.Holders
import LeanVM.Guest.Batch.Node
import LeanVM.Facts.NodeRelation
import LeanVM.Guest.B1.Bits.Tables
public import LeanVM.Guest.B1.Main.World
import LeanVM.Guest.B1.Main.Decode
import LeanVM.Guest.B1.Main.Basic
import LeanVM.Guest.B1.Common.Find
import LeanVM.Core.Value.Bits
import LeanVM.Protocol.Verifier.DeferredShape

/-!
# `main`, its witness decoded from the frame map, the signature readers parameters

`decWitVX clOf sigOf spSigOf layersOf σ rd V piOf pcsOf` is `decWit` with the claim and the
signature of raw leanXMSS iteration `j` read off `main_loop3`'s frame at its arguments
(`V "main_loop3" args []`: the check is inline in `main_loop3`), a raw leanSPHINCS iteration's off
`main_loop4`'s and the layer valuations `layersOf` reads, a raw leanPCS statement's claims and
openings off its `verify_lean_pcs_statement` frame (`pcsOf`). `main_sound_VX`: given the two checks'
statements (`Sig.verify_lean_xmss_sound_Spec`, `Sig.verify_lean_sphincs_sound_Spec`), the layer
reader's (`LayersOfV`), the claim lists' statements, `verify_sub`'s (`SubSoundW`) and
`verify_lean_pcs_statement`'s (`Pcs.PcsSoundW`), a run of `main`'s body whose `sp_layer` calls are
in its relation (`LayerAt`) gives the statement of the public input's digest, held by the decoded
witness.
`main_rawPcsCapped_VX`: such a run's raw leanPCS openings are at most `PCS_MAX_OPENINGS`.
-/

/-!
# `main`, soundly

`main_sound_C`: on a memory image whose public input cells hold `D`, under a call relation `C` that
unfolds and lies below `coreProgram.Rel`, given the callees' contracts on `C`'s calls with witness
functions (`CalleesWC`) and the claim lists' statements, a run of `main`'s body gives
the decoded IV and statement of digest `D` (`own_digest`), and `NodeRelation` of the decoded witness:
every raw signature verifying and every declared signature claim held (`signatures_held`), every
raw leanPCS statement the statement of its claims with its openings accepted and every declared
statement held (`pcs_held`), the DA digest the direct DA check's, zeros or a child's (`da_rel`),
every child's proof accepted by the deferring verifier for the child's decoded statement
(`kid_sub`, `kid_digest`), and the
deferred claim the leaf's zero point or the batching of the
children's claims (`aggregate_claims`' contract). `exponent_tables` is B1-a's
(`exponent_tables_holds`); every other deterministic callee is this family's.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Value.Keccak LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

variable {C : CallRel}

theorem deferOfCells_of {d : BytecodeClaim} (hl : d.bytecodePoint.length = bytecodeVars) :
    deferOfCells d.toWords = d := by
  have hb : bytecodeVars = 23 := rfl
  unfold deferOfCells BytecodeClaim.toWords
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]
  simp


theorem length_readCells (rd : Reader) (p : E) (n : ℕ) : (readCells rd p n).length = n := by
  rw [readCells_eq_memRun, length_memRun]

theorem log2_bytecode {bytecode : List K} (h : bytecode.length = 2 ^ bytecodeVars) :
    Nat.log2 bytecode.length = bytecodeVars := by
  rw [h, Nat.log2_two_pow]

variable {rd : Reader} {σ : Val} {Kr : ℕ → KidRec}

instance : Nonempty KidRec :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fun _ => 0, [], fun _ => 0, [], fun _ => 0, [], [], false,
    false, false⟩⟩

/-- **A child's proof**: its fresh claim at `child_fresh · g^(24c)`, and the deferring verifier
accepts its proof for the decoded child's statement under the decoded IV. -/
theorem kid_sub {bytecode : List K} {wX : List E → LeanXmssClaim × LeanXmss.Signature}
    {wS : List E → LeanSphincsClaim × Sphincs.Signature}
    {wP : List E → List E → List (Bytes × Proof)}
    {wD : List E → List E → LeanVM.Da.MatrixWitness} {wV : List E → Proof} {wA : List E → BatchingHints}
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) (MF : MainFacts C rd σ)
    (hK : ∀ c < lg σ 9, KidOk C rd σ c (Kr c))
    {rx rs rp : ℕ → ℕ} (hR : RawSlots rd σ wX wS wP rx rs rp) (hW : MainWriters rd σ Kr rx rs rp)
    (hpad : PcsPadZero rd σ) {c : ℕ} (hc : c < lg σ 9) :
    (decKid rd σ wV c).freshClaim.bytecodePoint.length = bytecodeVars ∧
      ReadsAt rd (σ (.n (val% «main» "child_fresh")) * gen ^ (24 * c)) (BytecodeClaim.toWords (decKid rd σ wV c).freshClaim) ∧
      verifyDeferred bytecode (decIv σ) (statementDigest (decIv σ) (kidStmt rd σ c))
        (decKid rd σ wV c).freshClaim (decKid rd σ wV c).proof = true := by
  have k := hK c hc
  obtain ⟨pi0, pi1, s0, s1, gsq, out, hargs, iv, pi, fresh, hs, hp, hfl, hfr, hvd⟩ :=
    cw.sub _ _ _ _ _ _ k.sub ⟨MF.exp, MF.win, MF.split⟩
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hargs
  have hiv : decIv σ = iv := by
    unfold decIv; rw [show σ (.n (val% «main» "fiat_shamir_iv[0]")) = (digestHalves iv).1 by rw [← hs],
      show σ (.n (val% «main» "fiat_shamir_iv[1]")) = (digestHalves iv).2 by rw [← hs], digestOfCells_scalars]
  have hpi : pi = statementDigest (decIv σ) (kidStmt rd σ c) := by
    apply digestCells_inj
    rw [← kid_digest MF hK hR hW hpad hc, digestCells, ← hp]
  have hlen : (BytecodeClaim.toWords fresh).length = 24 := by
    simp [BytecodeClaim.toWords, hfl, bytecodeVars]
  have hfresh : (decKid rd σ wV c).freshClaim = fresh := by
    show fixedOfCells (readCells rd (σ (.n (val% «main» "child_fresh")) * gen ^ (24 * c)) 24) = fresh
    rw [readCells_of_readsAt hfr hlen, fixedOfCells_cells hfl]
  have hargs : subArgs rd σ c = [(Kr c).p0, (Kr c).p1, σ (.n (val% «main» "fiat_shamir_iv[0]")), σ (.n (val% «main» "fiat_shamir_iv[1]")), σ (.n (val% «main» "g_squares")),
      σ (.n (val% «main» "child_fresh")) * gen ^ (24 * c)] := by
    unfold subArgs
    rw [cellAt_eq_memAt, memAt_of_load k.pi0, memAt_of_load k.pi1]
  rw [← hargs] at hvd
  refine ⟨by rw [hfresh]; exact hfl, by rw [hfresh]; exact hfr, ?_⟩
  rw [hfresh, ← hpi, hiv]
  exact hvd

/-- **Every child's `verify_sub` call**, the exponent tables its precondition asks holding. -/
theorem kids_called (hm : MemOk rd)
    (hCu : Unfolds rd C) (hle : CallRel.Le C (coreProgram.Rel rd))
    (hcld : Digest.claim_list_digest_sound_Spec) (hccl : Digest.child_claim_list_digest_sound_Spec)
    (hX : ∀ args, C fn_idx% «main_loop3» args [] → ∃ cl sig, RawXOut C rd args cl sig)
    (hS : ∀ args, C fn_idx% «main_loop4» args [] → ∃ cl sig, RawSOut C rd args cl sig)
    (hb : Stmt.HoldsList C rd σ (fn% «main»).body False (fun rs => rs = [])) {c : ℕ}
    (hc : c < nKids σ) :
    C fn_idx% «verify_sub» (subArgs rd σ c) [] ∧ ExpTables rd (σ (.n (val% «main» "g_squares"))) ∧
      ExpWinTab rd (σ (.n (val% «main» "g_squares"))) ∧
      ExpSplitTab rd (σ (.n (val% «main» "g_squares"))) := by
  have MF := main_facts hCu hle hm exponent_tables_holds hcld hX hS (σ := σ) hb
  rw [nKids_eq] at hc
  obtain ⟨k, hk⟩ := kid_rec hm hccl MF c hc
  refine ⟨?_, MF.exp, MF.win, MF.split⟩
  unfold subArgs
  rw [cellAt_eq_memAt, memAt_of_load hk.pi0, memAt_of_load hk.pi1]
  exact hk.sub

/-- **What `main_sound_C` reads of a run of `main`'s body**: its facts, the children's records, the raw
checks' windows and the claim tables' writers. -/
theorem main_world {bytecode : List K} {wX : List E → LeanXmssClaim × LeanXmss.Signature}
    {wS : List E → LeanSphincsClaim × Sphincs.Signature} {wP : List E → List E → List (Bytes × Proof)}
    {wD : List E → List E → LeanVM.Da.MatrixWitness} {wV : List E → Proof} {wA : List E → BatchingHints}
    (hm : MemOk rd) (hCu : Unfolds rd C) (hle : CallRel.Le C (coreProgram.Rel rd))
    (hcld : Digest.claim_list_digest_sound_Spec) (hccl : Digest.child_claim_list_digest_sound_Spec)
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA)
    (hb : Stmt.HoldsList C rd σ (fn% «main»).body False (fun rs => rs = [])) :
    ∃ (_ : MainFacts C rd σ) (Kr : ℕ → KidRec) (rx rs rp : ℕ → ℕ),
      (∀ c < lg σ 9, KidOk C rd σ c (Kr c)) ∧ RawSlots rd σ wX wS wP rx rs rp ∧
        MainWriters rd σ Kr rx rs rp := by
  have MF := main_facts hCu hle hm exponent_tables_holds hcld (fun _ h => ⟨_, _, cw.xmss _ h⟩)
    (fun _ h => ⟨_, _, cw.sphincs _ h⟩) (σ := σ) hb
  obtain ⟨Kr, hK⟩ : ∃ Kr : ℕ → KidRec, ∀ c < lg σ 9, KidOk C rd σ c (Kr c) := by
    have hex : ∀ c, c < lg σ 9 → ∃ k : KidRec, KidOk C rd σ c k := kid_rec hm hccl MF
    choose! Kr hK using hex
    exact ⟨Kr, hK⟩
  obtain ⟨rx, rs, rp, hR⟩ := raw_slots hm MF cw.xmss cw.sphincs cw.pcs
  exact ⟨MF, Kr, rx, rs, rp, hK, hR, writers MF hK hR⟩

/-- **`DaDigestHeld` by the two cases of the witness's matrix**: with a matrix, its claim's digest
and its opening; without, zero or a child's digest. Stated for any witness, so that the kernel
splits a variable's matrix, not a decoded one. -/
theorem daDigestHeld_of_cases {s : NodeStatement} {w : NodeWitness}
    (h : (∀ c m, w.daMatrix = some (c, m) →
        s.claims.daDigest = daClaimDigest c ∧ m.Opens c.daRoot c.membershipChallenge) ∧
      (w.daMatrix = none → s.claims.daDigest = zeroDigest ∨
        ∃ c ∈ w.children, c.statement.claims.daDigest = s.claims.daDigest)) :
    DaDigestHeld s w := by
  obtain ⟨hsome, hnone⟩ := h
  unfold DaDigestHeld
  cases hd : w.daMatrix with
  | none => exact hnone hd
  | some p => exact hsome p.1 p.2 hd

/-- **The decoded DA digest is held** (`DaDigestHeld`, from `da_rel`). -/
theorem da_held {bytecode : List K} {wX : List E → LeanXmssClaim × LeanXmss.Signature} {wS : List E → LeanSphincsClaim × Sphincs.Signature}
    {wP : List E → List E → List (Bytes × Proof)}
    {wD : List E → List E → LeanVM.Da.MatrixWitness} {wV : List E → Proof} {wA : List E → BatchingHints}
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) (MF : MainFacts C rd σ) :
    DaDigestHeld (decStmt σ rd) (decWit σ rd wX wS wP wD wV wA) :=
  daDigestHeld_of_cases (da_rel MF cw)

/-- **Every decoded child is proven** (`ChildrenProven`, from `kid_sub`). -/
theorem children_proven {bytecode : List K} {wX : List E → LeanXmssClaim × LeanXmss.Signature} {wS : List E → LeanSphincsClaim × Sphincs.Signature}
    {wP : List E → List E → List (Bytes × Proof)}
    {wD : List E → List E → LeanVM.Da.MatrixWitness} {wV : List E → Proof} {wA : List E → BatchingHints}
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) (MF : MainFacts C rd σ)
    (hK : ∀ c < lg σ 9, KidOk C rd σ c (Kr c)) {rx rs rp : ℕ → ℕ}
    (hR : RawSlots rd σ wX wS wP rx rs rp) (hW : MainWriters rd σ Kr rx rs rp)
    (hpad : PcsPadZero rd σ) :
    ChildrenProven bytecode (decIv σ) (decWit σ rd wX wS wP wD wV wA) := by
  intro ch hch
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hch
  rw [List.mem_range, nKids_eq] at hc
  rw [decKid_statement]
  exact (kid_sub cw MF hK hR hW hpad hc).2.2

/-- **The decoded deferred claim batches the decoded children's** (`DeferredClaimBatched`): the
leaf's zero point, or the batching of the children's claims (`aggregate_claims`' contract). -/
theorem deferred_batched {bytecode : List K} (hbl : bytecode.length = 2 ^ bytecodeVars)
    {wX : List E → LeanXmssClaim × LeanXmss.Signature} {wS : List E → LeanSphincsClaim × Sphincs.Signature}
    {wP : List E → List E → List (Bytes × Proof)}
    {wD : List E → List E → LeanVM.Da.MatrixWitness} {wV : List E → Proof} {wA : List E → BatchingHints}
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) (MF : MainFacts C rd σ)
    (hK : ∀ c < lg σ 9, KidOk C rd σ c (Kr c)) {rx rs rp : ℕ → ℕ}
    (hR : RawSlots rd σ wX wS wP rx rs rp) (hW : MainWriters rd σ Kr rx rs rp)
    (hpad : PcsPadZero rd σ) :
    DeferredClaimBatched bytecode (decIv σ) (decStmt σ rd) (decWit σ rd wX wS wP wD wV wA) := by
  have hlog := log2_bytecode hbl
  rw [deferredClaimBatched_iff]
  by_cases h6 : lg σ 9 = 0
  · have hnil : (decWit σ rd wX wS wP wD wV wA).children = [] := by
      show (List.range (nKids σ)).map _ = []
      rw [nKids_eq, h6]; rfl
    rw [ite_pos' hnil]
    show (deferOfCells (readCells rd (σ (.n (val% «main» "defer_stmt"))) 24)).bytecodePoint = _
    rw [hlog]
    unfold deferOfCells
    simp only
    apply List.ext_getElem (by simp [length_readCells, bytecodeVars])
    intro i h1 h2
    simp only [List.getElem_take, List.getElem_replicate]
    simp only [List.length_replicate] at h2
    simp only [readCells, List.getElem_map, List.getElem_range]
    exact memAt_of_load (MF.leaf h6 i (by simp [bytecodeVars] at h2; omega))
  · have hne : (decWit σ rd wX wS wP wD wV wA).children ≠ [] := by
      show (List.range (nKids σ)).map _ ≠ []
      rw [nKids_eq]
      simp only [ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
      exact h6
    rw [ite_neg' hne]
    obtain ⟨out, hol, hor, hb⟩ := cw.agg _ _ _ _ _ (MF.agg h6) (lg σ 9) (by omega) MF.kids.2 MF.kids.1
    have hdef : (decStmt σ rd).deferredClaim = out := by
      show deferOfCells (readCells rd (σ (.n (val% «main» "defer_stmt"))) 24) = out
      rw [readCells_of_readsAt hor (by simp [BytecodeClaim.toWords, hol, bytecodeVars]),
        deferOfCells_of hol]
    have hch : (decWit σ rd wX wS wP wD wV wA).children = (List.range (lg σ 9)).map (decKid rd σ wV) := by
      show (List.range (nKids σ)).map _ = _
      rw [nKids_eq]
    rw [hdef]
    have hcs : (decWit σ rd wX wS wP wD wV wA).childClaims (decIv σ) =
        ((List.range (lg σ 9)).map (decKid rd σ wV)).map fun c ↦
          ⟨statementDigest (decIv σ) c.statement, c.freshClaim, c.statement.deferredClaim⟩ := by
      unfold NodeWitness.childClaims
      rw [hch]
    have hcore : Batch.batchCore ((decWit σ rd wX wS wP wD wV wA).childClaims (decIv σ))
        (decWit σ rd wX wS wP wD wV wA).batchingHints = some out := by
      rw [hcs]
      refine hb _ (by simp) fun c hc => ?_
      simp only [List.length_map, List.length_range] at hc
      simp only [List.getElem_map, List.getElem_range]
      obtain ⟨hfl, hfr, -⟩ := kid_sub cw MF hK hR hW hpad hc
      have k := hK c hc
      have hkd := kid_digest MF hK hR hW hpad hc
      simp only [digestCells, List.cons.injEq, and_true] at hkd
      refine ⟨hfl, ?_, ?_, ?_, hfr, ?_⟩
      · show (deferOfCells (readCells rd (σ (.n (val% «main» "child_carried")) * gen ^ (24 * c)) 24)).bytecodePoint.length = _
        exact deferOfCells_point (length_readCells _ _ _)
      · show LoadHolds rd (σ (.n (val% «main» "child_pi"))) (2 * c)
          (digestHalves (statementDigest (decIv σ) (kidStmt rd σ c))).1
        rw [← hkd.1]; exact k.pi0
      · show LoadHolds rd (σ (.n (val% «main» "child_pi"))) (2 * c + 1)
          (digestHalves (statementDigest (decIv σ) (kidStmt rd σ c))).2
        rw [← hkd.2]; exact k.pi1
      · show ReadsAt rd _ (deferOfCells (readCells rd (σ (.n (val% «main» "child_carried")) * gen ^ (24 * c)) 24)).toWords
        rw [readCells_of_readsAt k.defreads k.deflen, deferOfCells_cells k.deflen]
        exact k.defreads
    refine ⟨⟨?_, ?_, ?_⟩, hcore⟩
    · rw [hcs]
      simp only [List.length_map, List.length_range]
      exact MF.kids.2
    · rw [hlog, ← Batch.batch_point_length hcore, hol]
    · rw [hcs]
      intro c hc
      obtain ⟨ch, hch', rfl⟩ := List.mem_map.mp hc
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hch'
      rw [List.mem_range] at hi
      have hv := (kid_sub cw MF hK hR hW hpad hi).2.2
      refine ⟨verifyDeferred_shaped hv, ?_⟩
      show (deferOfCells (readCells rd (σ (.n (val% «main» "child_carried")) * gen ^ (24 * i)) 24)).bytecodePoint.length = _
      rw [deferOfCells_point (length_readCells _ _ _), hlog]

/-- **`main`, soundly, its witness decoded, under a call relation `C`** that unfolds and lies
below `coreProgram.Rel`, given the callees' contracts on `C`'s calls: the witness holds the
statement, given the claim lists' statements. -/
theorem main_sound_C {bytecode : List K}
    (hbl : bytecode.length = 2 ^ bytecodeVars) (hm : MemOk rd)
    (hCu : Unfolds rd C) (hle : CallRel.Le C (coreProgram.Rel rd))
    (hcld : Digest.claim_list_digest_sound_Spec) (hccl : Digest.child_claim_list_digest_sound_Spec)
    {wX : List E → LeanXmssClaim × LeanXmss.Signature} {wS : List E → LeanSphincsClaim × Sphincs.Signature}
    {wP : List E → List E → List (Bytes × Proof)}
    {wD : List E → List E → LeanVM.Da.MatrixWitness} {wV : List E → Proof} {wA : List E → BatchingHints}
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA) {D : Digest256}
    (hp0 : LoadHolds rd 1 0 (digestHalves D).1) (hp1 : LoadHolds rd 1 1 (digestHalves D).2)
    (hb : Stmt.HoldsList C rd σ (fn% «main»).body False (fun rs => rs = [])) :
    statementDigest (decIv σ) (decStmt σ rd) = D ∧
      NodeRelation bytecode (decIv σ) (decStmt σ rd) (decWit σ rd wX wS wP wD wV wA) := by
  obtain ⟨MF, Kr, rx, rs, rp, hK, hR, hW⟩ := main_world hm hCu hle hcld hccl cw (σ := σ) hb
  have hpad := pcsPadZero MF
  have hown := own_digest MF hpad
  -- the statement's digest
  have hdig : statementDigest (decIv σ) (decStmt σ rd) = D := by
    apply digestCells_inj
    rw [← hown, loadHolds_unique MF.pub.1 hp0, loadHolds_unique MF.pub.2 hp1]
    rfl
  exact ⟨hdig, NodeRelation.intro (signatures_held MF hK hW hm hR cw) (pcs_held MF hK hW hR)
    (da_held cw MF) (children_proven cw MF hK hR hW hpad) (deferred_batched hbl cw MF hK hR hW hpad)⟩

/-- **`main` caps the node's raw leanPCS openings**: the claims of the decoded witness's raw
statements are together at most `PCS_MAX_OPENINGS`, under `main_sound_C`'s hypotheses on the
run. -/
theorem main_rawPcsCapped_C {bytecode : List K} (hm : MemOk rd)
    (hCu : Unfolds rd C) (hle : CallRel.Le C (coreProgram.Rel rd))
    (hcld : Digest.claim_list_digest_sound_Spec) (hccl : Digest.child_claim_list_digest_sound_Spec)
    {wX : List E → LeanXmssClaim × LeanXmss.Signature} {wS : List E → LeanSphincsClaim × Sphincs.Signature}
    {wP : List E → List E → List (Bytes × Proof)}
    {wD : List E → List E → LeanVM.Da.MatrixWitness} {wV : List E → Proof} {wA : List E → BatchingHints}
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA)
    (hb : Stmt.HoldsList C rd σ (fn% «main»).body False (fun rs => rs = [])) :
    RawPcsCapped pcsMaxOpenings (decWit σ rd wX wS wP wD wV wA) := by
  obtain ⟨MF, Kr, rx, rs, rp, hK, hR, hW⟩ := main_world hm hCu hle hcld hccl cw (σ := σ) hb
  exact raw_pcs_capped MF hK hW hR

/-- **The chain of the raw leanPCS statements' claims holds small powers of `g`**: each cell of
`pcs_opened`, up to the raw statements' count, holds `g^A` with `A ≤ PCS_MAX_OPENINGS`, under
`main_sound_C`'s hypotheses on the run. -/
theorem main_pcsOpened_C {bytecode : List K} (hm : MemOk rd)
    (hCu : Unfolds rd C) (hle : CallRel.Le C (coreProgram.Rel rd))
    (hcld : Digest.claim_list_digest_sound_Spec) (hccl : Digest.child_claim_list_digest_sound_Spec)
    {wX : List E → LeanXmssClaim × LeanXmss.Signature} {wS : List E → LeanSphincsClaim × Sphincs.Signature}
    {wP : List E → List E → List (Bytes × Proof)}
    {wD : List E → List E → LeanVM.Da.MatrixWitness} {wV : List E → Proof} {wA : List E → BatchingHints}
    (cw : CalleesWC bytecode C rd (tabsW σ) wX wS wP wD wV wA)
    (hb : Stmt.HoldsList C rd σ (fn% «main»).body False (fun rs => rs = [])) :
    ∀ j ≤ lg σ 8, ∃ A ≤ pcsMaxOpenings, LoadHolds rd (pcsOpened σ) j (gen ^ A) := by
  obtain ⟨MF, Kr, rx, rs, rp, hK, hR, hW⟩ := main_world hm hCu hle hcld hccl cw (σ := σ) hb
  intro j hj
  obtain ⟨A, hA, hl⟩ := opened_pow MF hK hW hR j hj
  exact ⟨A, opened_le MF hK hW hR (lg σ 8 - j) j (by omega) A hA hl, hl⟩

end
end LeanVM.Guest.B1.Main

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Value.Keccak LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

/-- **`sp_layer`'s calls of `C` are in its relation** on the reader `rd` (`Sig.spLayerR`). -/
def LayerAt (C : CallRel) (rd : Reader) : Prop :=
  ∀ args rets, C fn_idx% «sp_layer» args rets → Sig.spLayerR rd args rets

/-- **`main`'s witness, decoded from the frame map `V`**: a raw leanXMSS check's claim `clOf` and
signature `sigOf` off its `main_loop3` valuation, a raw leanSPHINCS check's claim the
one its signer's five words hold, its signature `spSigOf` off its `main_loop4` valuation `τ` at the
layer valuations `layersOf τ V`, a raw leanPCS statement's claims and openings `pcsOf` off its
`verify_lean_pcs_statement` valuation. -/
noncomputable def decWitVX (clOf : Val → LeanXmssClaim)
    (sigOf : Val → LeanXmss.Signature)
    (spSigOf : Val → (ℕ → Sig.LName → E) → Sphincs.Signature)
    (layersOf : Val → FrameMap → ℕ → Sig.LName → E) (σ : Val) (rd : Reader)
    (V : FrameMap) (piOf : Reader → Val → FrameMap → Proof)
    (pcsOf : Reader → Val → FrameMap → List (Bytes × Proof)) : NodeWitness :=
  decWit σ rd (fun args => (clOf (V fn_idx% «main_loop3» args []),
      sigOf (V fn_idx% «main_loop3» args [])))
    (fun args => (LeanSphincsClaim.ofCells
        (readCells rd (V fn_idx% «main_loop4» args [] (.n (val% «main_loop4» "slot"))) 5),
      spSigOf (V fn_idx% «main_loop4» args []) (layersOf (V fn_idx% «main_loop4» args []) V)))
    (fun args rets => pcsOf rd (V fn_idx% «verify_lean_pcs_statement» args rets) V)
    (fun args rets => Da.dvWit (V fn_idx% «da_verify» args rets) V)
    (fun args => piOf rd (V fn_idx% «verify_sub» args []) V)
    (fun args => aggHints rd (V fn_idx% «aggregate_claims» args []))

/-- **The layer valuations `layersOf` reads are the leanSPHINCS check's** (`Layers`) wherever its
statements hold under a call relation that unfolds at `V`. -/
def LayersOfV (Layers : Reader → Val → (ℕ → Sig.LName → E) → Prop)
    (layersOf : Val → FrameMap → ℕ → Sig.LName → E) : Prop :=
  ∀ (rd : Reader) (C : CallRel) (V : FrameMap) (σ : Val) (rest : List Stmt) (next : Prop)
    (kret : List E → Prop), UnfoldsV rd C V → Stmt.HoldsList C rd σ (rawSSeg ++ rest) next kret →
      Layers rd σ (layersOf σ V)

theorem find_verify_sub : coreProgram.find? fn_idx% «verify_sub» = some fn% «verify_sub» :=
  find% «verify_sub»

theorem find_verify_lean_pcs_statement :
    coreProgram.find? fn_idx% «verify_lean_pcs_statement» = some fn% «verify_lean_pcs_statement» :=
  find% «verify_lean_pcs_statement»

/-- Child `c`'s `verify_sub` valuation, off the frame map. -/
noncomputable def kidFrame (rd : Reader) (σ : Val) (V : FrameMap) (c : ℕ) : Val :=
  V fn_idx% «verify_sub» (subArgs rd σ c) []

section Decoded

variable {clOf : Val → LeanXmssClaim}
  {sigOf : Val → LeanXmss.Signature} {Layers : Reader → Val → (ℕ → Sig.LName → E) → Prop}
  {spSigOf : Val → (ℕ → Sig.LName → E) → Sphincs.Signature}
  {layersOf : Val → FrameMap → ℕ → Sig.LName → E}

/-- A raw leanXMSS iteration's `RawXOut`, off the frame map. -/
theorem rawXOut_ofV (hx : Sig.verify_lean_xmss_sound_Spec rawXSeg (.n (val% «main_loop3» "slot")) clOf sigOf)
    {rd : Reader}
    {C : CallRel} {V : FrameMap} (hV : UnfoldsV rd C V)
    {args : List E} (h : C fn_idx% «main_loop3» args []) :
    RawXOut C rd args (clOf (V fn_idx% «main_loop3» args []))
      (sigOf (V fn_idx% «main_loop3» args [])) := by
  obtain ⟨hp, hbx⟩ := body_ofV hV (find% «main_loop3») h
  exact rawXOut_of_body hx hp hbx

/-- A raw leanSPHINCS iteration's `RawSOut`, off the frame map of a memory
image. -/
theorem rawSOut_ofV (hs : Sig.verify_lean_sphincs_sound_Spec rawSSeg (.n (val% «main_loop4» "slot")) (.n (val% «main_loop4» "tabs"))
      fn_idx% «sp_layer» Sig.spLayerR Layers spSigOf)
    (hly : LayersOfV Layers layersOf)
    {rd : Reader} {C : CallRel} {V : FrameMap} (hV : UnfoldsV rd C V)
    (hlay : LayerAt C rd) {args : List E} (h : C fn_idx% «main_loop4» args []) :
    RawSOut C rd args (LeanSphincsClaim.ofCells
        (readCells rd (V fn_idx% «main_loop4» args [] (.n (val% «main_loop4» "slot"))) 5))
      (spSigOf (V fn_idx% «main_loop4» args []) (layersOf (V fn_idx% «main_loop4» args []) V)) := by
  obtain ⟨hp, hbx⟩ := body_ofV hV (find% «main_loop4») h
  exact rawSOut_of_body hs hlay hp hbx fun _ _ _ hh => hly rd C V _ _ _ _ hV hh

/-- **What every child's `verify_sub` frame gives**: a property `Q` that a run of `verify_sub`'s
body under its precondition has holds at each child's frame of a run of `main`'s body. -/
theorem kids_of_sub {Q : Reader → Val → FrameMap → Prop}
    (hx : Sig.verify_lean_xmss_sound_Spec rawXSeg (.n (val% «main_loop3» "slot")) clOf sigOf)
    (hs : Sig.verify_lean_sphincs_sound_Spec rawSSeg (.n (val% «main_loop4» "slot")) (.n (val% «main_loop4» "tabs"))
      fn_idx% «sp_layer» Sig.spLayerR Layers spSigOf) (hly : LayersOfV Layers layersOf)
    (hcld : Digest.claim_list_digest_sound_Spec) (hccl : Digest.child_claim_list_digest_sound_Spec)
    (hq : ∀ {κ : ℕ} (L : MemoryImage κ), κ ≤ 32 → ∀ (rd : Reader), rd = L.read → ∀ (C : CallRel) (V : FrameMap),
      UnfoldsV rd C V → CallRel.Le C (coreProgram.Rel rd) → ∀ (σ : Val) (rets : List E),
        Stmt.HoldsList C rd σ (Fn.body fn% «verify_sub») False (fun rs ↦ rs = rets) →
        VerifySub.VerifySubPre rd ((fn% «verify_sub»).params.map σ) → Q rd σ V)
    (rd : Reader) (hm : MemOk rd) (C : CallRel)
    (V : FrameMap) (hV : UnfoldsV rd C V) (hlay : LayerAt C rd)
    (hle : CallRel.Le C (coreProgram.Rel rd)) (σ : Val)
    (hb : Stmt.HoldsList C rd σ (fn% «main»).body False (fun rs ↦ rs = [])) {c : ℕ}
    (hc : c < nKids σ) : Q rd (kidFrame rd σ V c) V := by
  obtain ⟨hcall, hexp, hwin, hsplit⟩ := kids_called hm (unfolds_of_V hV) hle hcld hccl
    (fun _ h ↦ ⟨_, _, rawXOut_ofV hx hV h⟩)
    (fun _ h ↦ ⟨_, _, rawSOut_ofV hs hly hV hlay h⟩) hb hc
  obtain ⟨κ, -, hκ, L, hL⟩ := id hm
  obtain ⟨hp, hbv⟩ := body_ofV hV find_verify_sub hcall
  exact hq L hκ rd hL C V hV hle _ _ hbv (by unfold kidFrame; rw [hp]; exact ⟨hexp, hwin, hsplit⟩)

/-- **A raw leanPCS statement's check, off the frame map**: `CalleesWC.pcs` at the claims and openings its
frame holds (`pcsOf`), given `verify_lean_pcs_statement`'s statement. -/
theorem pcsOut_ofV {pcsOf : Reader → Val → FrameMap → List (Bytes × Proof)} (hpcs : Pcs.PcsSoundW pcsOf)
    {rd : Reader} (hm : MemOk rd) {C : CallRel} {V : FrameMap} (hV : UnfoldsV rd C V)
    (hle : CallRel.Le C (coreProgram.Rel rd)) {slot bb0 : E} {rets : List E}
    (h : C fn_idx% «verify_lean_pcs_statement» [slot, bb0] rets) (hpre : Pcs.PcsPre rd [slot, bb0]) :
    rets = Pcs.pcsRets (pcsOf rd (V fn_idx% «verify_lean_pcs_statement» [slot, bb0] rets) V) ∧
      Pcs.PcsStatementOut rd slot (pcsOf rd (V fn_idx% «verify_lean_pcs_statement» [slot, bb0] rets) V) := by
  obtain ⟨κ, -, hκ, L, hL⟩ := id hm
  obtain ⟨hp, hbd⟩ := body_ofV hV find_verify_lean_pcs_statement h
  have e : (fn% «verify_lean_pcs_statement»).params.map
        (V fn_idx% «verify_lean_pcs_statement» [slot, bb0] rets) =
      [V fn_idx% «verify_lean_pcs_statement» [slot, bb0] rets
          (.n (val% «verify_lean_pcs_statement» "slot")),
        V fn_idx% «verify_lean_pcs_statement» [slot, bb0] rets (.n 1)] := rfl
  have hslot : V fn_idx% «verify_lean_pcs_statement» [slot, bb0] rets
      (.n (val% «verify_lean_pcs_statement» "slot")) = slot := by
    rw [e] at hp
    exact (List.cons.inj hp).1
  have := hpcs L hκ rd hL C V hV hle _ _ hbd (by rw [hp]; exact hpre)
  rwa [hslot] at this

/-- **The callees' contracts off the frame map**: the witness functions `decWitVX` reads satisfy
`CalleesWC`, given the checks' statements. -/
theorem calleesWC_ofV {bytecode : List K} {piOf : Reader → Val → FrameMap → Proof}
    {pcsOf : Reader → Val → FrameMap → List (Bytes × Proof)}
    (hx : Sig.verify_lean_xmss_sound_Spec rawXSeg (.n (val% «main_loop3» "slot")) clOf sigOf)
    (hs : Sig.verify_lean_sphincs_sound_Spec rawSSeg (.n (val% «main_loop4» "slot")) (.n (val% «main_loop4» "tabs"))
      fn_idx% «sp_layer» Sig.spLayerR Layers spSigOf) (hly : LayersOfV Layers layersOf)
    (hv : SubSoundW bytecode piOf) (hpcs : Pcs.PcsSoundW pcsOf)
    (hbl : bytecode.length = 2 ^ bytecodeVars) {rd : Reader} (hm : MemOk rd) {C : CallRel}
    {V : FrameMap} (hV : UnfoldsV rd C V) (hlay : LayerAt C rd)
    (hle : CallRel.Le C (coreProgram.Rel rd)) (bb0 : E) :
    CalleesWC bytecode C rd bb0
      (fun args => (clOf (V fn_idx% «main_loop3» args []), sigOf (V fn_idx% «main_loop3» args [])))
      (fun args => (LeanSphincsClaim.ofCells
          (readCells rd (V fn_idx% «main_loop4» args [] (.n (val% «main_loop4» "slot"))) 5),
        spSigOf (V fn_idx% «main_loop4» args []) (layersOf (V fn_idx% «main_loop4» args []) V)))
      (fun args rets => pcsOf rd (V fn_idx% «verify_lean_pcs_statement» args rets) V)
      (fun args rets => Da.dvWit (V fn_idx% «da_verify» args rets) V)
      (fun args => piOf rd (V fn_idx% «verify_sub» args []) V)
      (fun args => aggHints rd (V fn_idx% «aggregate_claims» args [])) := by
  obtain ⟨κ, -, hκ, L, hL⟩ := id hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro args h
    exact rawXOut_ofV hx hV h
  · intro args h
    exact rawSOut_ofV hs hly hV hlay h
  · intro slot rets h hpre
    exact pcsOut_ofV hpcs hm hV hle h hpre
  · intro rets h hcw
    obtain ⟨hp, hbd⟩ := body_ofV hV Da.find_da_verify h
    have hp0 : V fn_idx% «da_verify» [bb0] rets (.n 0) = bb0 := by
      have e : (fn% «da_verify»).params.map (V fn_idx% «da_verify» [bb0] rets) =
          [V fn_idx% «da_verify» [bb0] rets (.n 0)] := rfl
      rw [e] at hp
      simpa using hp
    exact Da.da_verify_sound_w hV hle hm (by rw [hp0]; exact hcw) hbd
  · intro pi0 pi1 s0 s1 gsq out h hexp
    obtain ⟨hp, hbv⟩ := body_ofV hV find_verify_sub h
    obtain ⟨-, ho⟩ := hv hbl L hκ rd hL C V hV hle _ _ hbv (by rw [hp]; exact hexp)
    rw [hp] at ho
    exact ho
  · intro ncg cpi cfresh ccarried dst h m hm1 hm32 hN
    obtain ⟨hp, hba⟩ := body_ofV hV find_aggregate_claims h
    exact (aggregate_claims_val hm hle hp hba m hm1 hm32 hN).2

/-- **`main` is sound, its witness decoded from the frame map** (`decWitVX`), given the leanXMSS
and leanSPHINCS checks' statements, the layer valuations' reader (`LayersOfV`), the claim lists',
`verify_sub`'s with its proof named and `verify_lean_pcs_statement`'s with its claims named, at a
run whose `sp_layer` calls are in its relation (`LayerAt`). -/
theorem main_sound_VX {bytecode : List K} {piOf : Reader → Val → FrameMap → Proof}
    {pcsOf : Reader → Val → FrameMap → List (Bytes × Proof)}
    (hx : Sig.verify_lean_xmss_sound_Spec rawXSeg (.n (val% «main_loop3» "slot")) clOf sigOf)
    (hs : Sig.verify_lean_sphincs_sound_Spec rawSSeg (.n (val% «main_loop4» "slot")) (.n (val% «main_loop4» "tabs"))
      fn_idx% «sp_layer» Sig.spLayerR Layers spSigOf) (hly : LayersOfV Layers layersOf)
    (hcld : Digest.claim_list_digest_sound_Spec) (hccl : Digest.child_claim_list_digest_sound_Spec)
    (hv : SubSoundW bytecode piOf) (hpcs : Pcs.PcsSoundW pcsOf) :
    bytecode.length = 2 ^ bytecodeVars → ∀ (rd : Reader), MemOk rd → ∀ (C : CallRel) (V : FrameMap), UnfoldsV rd C V →
      LayerAt C rd → CallRel.Le C (coreProgram.Rel rd) →
      ∀ (D : Digest256) (σ : Val),
        LoadHolds rd 1 0 (digestHalves D).1 → LoadHolds rd 1 1 (digestHalves D).2 →
        Stmt.HoldsList C rd σ (fn% «main»).body False (fun rs ↦ rs = []) →
          statementDigest (decIv σ) (decStmt σ rd) = D ∧
            NodeRelation bytecode (decIv σ) (decStmt σ rd)
              (decWitVX clOf sigOf spSigOf layersOf σ rd V piOf pcsOf) := by
  intro hbl rd hm C V hV hlay hle D σ hp0 hp1 hb
  exact main_sound_C hbl hm (unfolds_of_V hV) hle hcld hccl
    (calleesWC_ofV hx hs hly hv hpcs hbl hm hV hlay hle _) hp0 hp1 hb

/-- **`main` caps the node's raw leanPCS openings, its witness decoded from the frame map**: the
claims of `decWitVX`'s raw statements are together at most `PCS_MAX_OPENINGS`. -/
theorem main_rawPcsCapped_VX {bytecode : List K} {piOf : Reader → Val → FrameMap → Proof}
    {pcsOf : Reader → Val → FrameMap → List (Bytes × Proof)}
    (hx : Sig.verify_lean_xmss_sound_Spec rawXSeg (.n (val% «main_loop3» "slot")) clOf sigOf)
    (hs : Sig.verify_lean_sphincs_sound_Spec rawSSeg (.n (val% «main_loop4» "slot")) (.n (val% «main_loop4» "tabs"))
      fn_idx% «sp_layer» Sig.spLayerR Layers spSigOf) (hly : LayersOfV Layers layersOf)
    (hcld : Digest.claim_list_digest_sound_Spec) (hccl : Digest.child_claim_list_digest_sound_Spec)
    (hv : SubSoundW bytecode piOf) (hpcs : Pcs.PcsSoundW pcsOf) :
    bytecode.length = 2 ^ bytecodeVars → ∀ (rd : Reader), MemOk rd → ∀ (C : CallRel) (V : FrameMap), UnfoldsV rd C V →
      LayerAt C rd → CallRel.Le C (coreProgram.Rel rd) → ∀ (σ : Val),
        Stmt.HoldsList C rd σ (fn% «main»).body False (fun rs ↦ rs = []) →
          RawPcsCapped pcsMaxOpenings (decWitVX clOf sigOf spSigOf layersOf σ rd V piOf pcsOf) := by
  intro hbl rd hm C V hV hlay hle σ hb
  exact main_rawPcsCapped_C hm (unfolds_of_V hV) hle hcld hccl
    (calleesWC_ofV hx hs hly hv hpcs hbl hm hV hlay hle _) hb

/-- **The chain of the raw leanPCS statements' claims holds small powers of `g`**, under
`main_sound_VX`'s hypotheses: each cell of `pcs_opened`, up to the raw statements' count, holds
`g^A` with `A ≤ PCS_MAX_OPENINGS`. -/
theorem main_pcsOpened_VX {bytecode : List K} {piOf : Reader → Val → FrameMap → Proof}
    {pcsOf : Reader → Val → FrameMap → List (Bytes × Proof)}
    (hx : Sig.verify_lean_xmss_sound_Spec rawXSeg (.n (val% «main_loop3» "slot")) clOf sigOf)
    (hs : Sig.verify_lean_sphincs_sound_Spec rawSSeg (.n (val% «main_loop4» "slot")) (.n (val% «main_loop4» "tabs"))
      fn_idx% «sp_layer» Sig.spLayerR Layers spSigOf) (hly : LayersOfV Layers layersOf)
    (hcld : Digest.claim_list_digest_sound_Spec) (hccl : Digest.child_claim_list_digest_sound_Spec)
    (hv : SubSoundW bytecode piOf) (hpcs : Pcs.PcsSoundW pcsOf) :
    bytecode.length = 2 ^ bytecodeVars → ∀ (rd : Reader), MemOk rd → ∀ (C : CallRel) (V : FrameMap), UnfoldsV rd C V →
      LayerAt C rd → CallRel.Le C (coreProgram.Rel rd) → ∀ (σ : Val),
        Stmt.HoldsList C rd σ (fn% «main»).body False (fun rs ↦ rs = []) →
          ∀ j ≤ lg σ 8, ∃ A ≤ pcsMaxOpenings, LoadHolds rd (pcsOpened σ) j (gen ^ A) := by
  intro hbl rd hm C V hV hlay hle σ hb
  exact main_pcsOpened_C hm (unfolds_of_V hV) hle hcld hccl
    (calleesWC_ofV hx hs hly hv hpcs hbl hm hV hlay hle _) hb

end Decoded

end
end LeanVM.Guest.B1.Main
