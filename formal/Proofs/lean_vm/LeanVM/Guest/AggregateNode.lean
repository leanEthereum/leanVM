/-
  LeanVM.Guest.AggregateNode

  The node an aggregation proves is one the completeness of the guest's prover covers.
-/

module

public import LeanVM.Guest.Aggregate
public import Security.Corollaries
public import LeanVM.Protocol.Verifier.Defers
import LeanVM.Protocol.WithHashBridge

/-!
# The node of an aggregation is in scope of the prover's completeness

`GuestProverComplete` (`Security/Corollaries.lean`) is about every node that meets `NodeRelation`
and `DeployedLimits` (`GuestChoice.Valid`). `assemble` (`Spec/Aggregate.lean`) builds such a node of
children the aggregate verifier accepts and blobs whose rows are codewords (`assemble_valid`):

* its signatures verify and cover the claims it publishes, each once (`published_covered`), and so
  do the opening proofs of its leanPCS claims and the statements;
* its DA digest is its matrix's, or a child's (`daDigest_held`);
* the deferring verifier accepts each child's proof with the claim `child` reads of it
  (`child_proven`): `freshPoint` runs the verifier's first steps, so it stops at the point the
  whole run evaluates the bytecode at (`freshPoint_of_prefix`);
* its deferred claim batches its children's (`assemble_spec`).

With `verify_root`, the aggregate verifier accepts the root `aggregate` makes of it where the VM
verifier accepts the root's proof.
-/

namespace LeanVM.Aggregate

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

@[expose] public section

/-! ## The children are proven -/

/-- The state the deferring verifier starts a child's proof from. -/
def childStart (iv publicInput : Digest256) (proof : Proof) : VerifierProgramState :=
  ⟨⟨keccakF1600 (seedInput iv publicInput), [], none⟩, proof, [], {}⟩

/-- **Where the verifier's steps before its evaluation of the bytecode return, `freshPoint` is the
point they return.** -/
theorem freshPoint_of_prefix {iv publicInput : Digest256} {proof : Proof} {y : Defers.Pre}
    {s : VerifierProgramState}
    (h : runWithHash (m := Id) (keccak256With keccakF1600) keccakF1600
      (Defers.prefixProg guestBytecode publicInput) (childStart iv publicInput proof) =
        some (y, s)) :
    freshPoint iv publicInput proof = some y.bytecodePoint := by
  unfold Defers.prefixProg at h
  simp only [VerifierProgram.bind_eq, runWithHash_bind] at h
  obtain ⟨⟨⟨layout, rate⟩, s1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨u, s2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ood, s3⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨bus, s4⟩, h4, h⟩ := Option.bind_eq_some_iff.mp h
  iterate 5 obtain ⟨⟨_, _⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  have e : y.bytecodePoint = bus.bytecodePoint := by
    cases h; rfl
  dsimp only at h1 h2 h3 h4
  rw [freshPoint]
  dsimp only
  rw [run_eq_withHash]
  simp only [VerifierProgram.bind_eq, runWithHash_bind]
  rw [show (⟨⟨keccakF1600 (seedInput iv publicInput), [], none⟩, proof, [], {}⟩ :
    VerifierProgramState) = childStart iv publicInput proof from rfl, h1]
  simp only [Option.bind_some, h2, h3, h4, e]
  rfl

-- Over any bytecode, so that the kernel does not evaluate the guest's.
/-- **A proof the verifier accepts, the deferring verifier accepts with the claim its steps before
the evaluation return**, and that claim holds. -/
theorem deferred_of_verify {bytecode : List K} {publicInput : Digest256} {proof : Proof}
    (hv : Id.run (verifyWith (m := Id) keccakF1600 bytecode publicInput proof) = true) :
    ∃ (y : Defers.Pre) (s : VerifierProgramState),
      runWithHash (m := Id) (keccak256With keccakF1600) keccakF1600
        (Defers.prefixProg bytecode publicInput)
        (childStart (fiatShamirIv bytecode) publicInput proof) = some (y, s) ∧
      multilinearEval (bytecode.map ofK) y.bytecodePoint = y.value ∧
      verifyDeferred bytecode (fiatShamirIv bytecode) publicInput ⟨y.bytecodePoint, y.value⟩ proof =
        true := by
  rw [verifyWith_eq_withHash] at hv
  obtain ⟨d, hd, hacc, -⟩ := verifyDeferredWithHash_of_verifyWithHash _ _ hv
  obtain ⟨y, s, hy, rfl⟩ := Defers.claim_of_runProof_claimed _ _ _ _ hacc
  refine ⟨y, s, hy, hd.2, ?_⟩
  rw [verifyDeferred, verifyDeferredWith_eq_withHash]
  exact hacc

/-- **A child the aggregate verifier accepts is proven**: the deferring verifier accepts its proof
with the claim `child` reads of it. -/
theorem child_proven {claims : AggregateClaims} {proof : AggregateProof} {c : Child}
    (hv : proof.verify claims = true)
    (h : child (deployedIv Guest.guestProgram) claims proof = some c) :
    verifyDeferred guestBytecode (deployedIv Guest.guestProgram)
      (statementDigest (deployedIv Guest.guestProgram) c.statement) c.freshClaim c.proof = true := by
  rw [AggregateProof.verify] at hv
  simp only [Bool.and_eq_true, decide_eq_true_iff] at hv
  obtain ⟨⟨⟨-, hv⟩, -⟩, hvalue⟩ := hv
  have hs : (⟨claims.nodeClaims, honestClaim proof.deferredClaim.bytecodePoint⟩ : NodeStatement) =
      statement claims proof := by
    rw [honestClaim, hvalue, statement]
  unfold child at h
  obtain ⟨point, hf, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y, s, hy, hval, hacc⟩ := deferred_of_verify hv
  have hp := freshPoint_of_prefix hy
  rw [hs] at hf h
  have e : point = y.bytecodePoint := Option.some.inj (hf.symm.trans hp)
  rw [← Option.some.inj h, e, honestClaim, hval]
  exact hacc

/-! ## The signature claims are held -/

theorem pairwise_mergeSort_key {α : Type} (key : α → List UInt8) (l : List α) :
    (l.mergeSort fun a b ↦ decide (key a ≤ key b)).Pairwise fun a b ↦ key a ≤ key b := by
  have h := List.pairwise_mergeSort (le := fun a b ↦ decide (key a ≤ key b))
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_iff] at *; exact Std.le_trans hab hbc)
    (fun a b ↦ by simpa using Std.le_total (a := key a) (b := key b)) l
  exact h.imp fun hab ↦ by simpa using hab

/-- **The claims a node publishes of one list are covered**, each once. -/
theorem published_covered {α : Type} [DecidableEq α] {key : α → List UInt8} {raw : List α}
    {children : List (List α)} {requested : Option (List α)} {claims : List α}
    (h : published key raw children requested = .ok claims) :
    IsSubMultiset claims (raw ++ children.flatten) := by
  have hs : (sortDedup key (raw ++ children.flatten)).Pairwise (fun a b ↦ key a < key b) :=
    pairwise_sortDedup _ _
  have hm : ∀ x ∈ sortDedup key (raw ++ children.flatten), x ∈ raw ++ children.flatten :=
    fun x hx ↦ List.mem_mergeSort.mp ((dedup_spec key _ (pairwise_mergeSort_key key _)).2 x hx)
  have key_ne : ∀ {l : List α}, l.Pairwise (fun a b ↦ key a < key b) → l.Nodup := fun h ↦
    List.Pairwise.imp (fun {a b} (hab : key a < key b) (e : a = b) ↦
      Std.lt_irrefl (a := key b) (by rwa [e] at hab)) h
  unfold published at h
  cases requested with
  | none => cases h; exact List.subperm_of_subset (key_ne hs) hm
  | some wanted =>
    dsimp only at h
    split at h
    · cases h
      exact List.subperm_of_subset ((key_ne hs).filter _) fun x hx ↦ hm x (List.mem_filter.mp hx).1
    · cases h

theorem child_statement_claims {iv : Digest256} {claims : AggregateClaims} {proof : AggregateProof}
    {c : Child} (h : child iv claims proof = some c) : c.statement.claims = claims.nodeClaims := by
  unfold child at h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  rw [← Option.some.inj h]

/-- What a node reads of its children's statements is what the children claim. -/
theorem map_read {iv : Digest256} {β : Type} (f : NodeClaims → β) :
    ∀ {children : List (AggregateClaims × AggregateProof)} {read : List Child},
      (children.mapM fun (claims, proof) ↦ child iv claims proof) = some read →
        read.map (fun c ↦ f c.statement.claims) = children.map fun p ↦ f p.1.nodeClaims
  | [], read, h => by cases h; rfl
  | p :: children, read, h => by
    rw [List.mapM_cons] at h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cs, hcs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [List.map_cons, List.map_cons, map_read f hcs, child_statement_claims hc]

/-! ## The DA digest is held -/

theorem word_of_bytes (w : UInt64) : (ofLittleEndian (wordBytes w)).toUInt64 = w := by
  have hw := w.toNat_lt
  apply UInt64.toNat_inj.mp
  simp only [ofLittleEndian, HashSig.ofBigEndian, wordBytes, List.range, List.range.loop, List.map,
    List.reverse, List.reverseAux, List.foldl, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  simp [Nat.shiftRight_eq_div_pow]
  omega

theorem length_wordBytes (w : UInt64) : (wordBytes w).length = 8 := by
  rw [wordBytes, List.length_map, List.length_range]

private theorem toList_ofFn_getD {n : ℕ} (l : List UInt8) (hl : l.length = n) :
    (Vector.ofFn fun i : Fin n ↦ l.getD i.val 0).toList = l := by
  refine List.ext_getElem (by rw [hl, Vector.length_toList]) fun i h h' ↦ ?_
  rw [Vector.getElem_toList, Vector.getElem_ofFn, List.getD_eq_getElem _ _ h']

theorem length_digestBytes (d : Digest256) : (digestBytes d).length = 32 := by
  rw [digestBytes, List.length_flatMap, List.map_congr_left (fun w _ ↦ length_wordBytes w),
    List.map_const', List.sum_replicate, Vector.length_toList]
  rfl

theorem toList_bytesOfDigest (d : Digest256) : (bytesOfDigest d).toList = digestBytes d :=
  toList_ofFn_getD _ (length_digestBytes d)

private theorem take_drop_words {α : Type} {a b c e : List α} (ha : a.length = 8)
    (hb : b.length = 8) (hc : c.length = 8) (he : e.length = 8) :
    ((a ++ (b ++ (c ++ e))).drop (8 * 0)).take 8 = a ∧
      ((a ++ (b ++ (c ++ e))).drop (8 * 1)).take 8 = b ∧
      ((a ++ (b ++ (c ++ e))).drop (8 * 2)).take 8 = c ∧
      ((a ++ (b ++ (c ++ e))).drop (8 * 3)).take 8 = e := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [List.drop_append, ha, hb, hc, he,
    List.drop_eq_nil_of_le, List.take_of_length_le]

theorem digestOfBytes_bytesOfDigest (d : Digest256) : digestOfBytes (bytesOfDigest d) = d := by
  apply Vector.ext
  intro i hi
  have hd : digestBytes d =
      wordBytes d[0] ++ (wordBytes d[1] ++ (wordBytes d[2] ++ wordBytes d[3])) := by
    obtain ⟨⟨l⟩, hl⟩ := d
    match l, hl with
    | [a, b, c, e], _ => simp [digestBytes]
  obtain ⟨h0, h1, h2, h3⟩ := take_drop_words (length_wordBytes d[0]) (length_wordBytes d[1])
    (length_wordBytes d[2]) (length_wordBytes d[3])
  have word {l l' : List UInt8} (h : l = l') :
      (ofLittleEndian l).toUInt64 = (ofLittleEndian l').toUInt64 := by rw [h]
  rw [digestOfBytes, Vector.getElem_ofFn, toList_bytesOfDigest, hd]
  match i, hi with
  | 0, _ => exact (word h0).trans (word_of_bytes d[0])
  | 1, _ => exact (word h1).trans (word_of_bytes d[1])
  | 2, _ => exact (word h2).trans (word_of_bytes d[2])
  | 3, _ => exact (word h3).trans (word_of_bytes d[3])

/-- **The rows are codewords**: each has the codeword's length, and is orthogonal to the dual
codeword of every challenge (`LeanDa.dualCodewordAt`). -/
def BlobMatrix.IsCodewords (matrix : BlobMatrix) : Prop :=
  ∀ row ∈ matrix.rows, row.length = 2 ^ LeanDa.logM ∧
    ∀ z, LeanDa.innerProduct (LeanDa.dualCodewordAt z) (fun b ↦ row.getD b 0) = 0

/-- **The DA root a node publishes is held** by its matrix or a child. -/
theorem daDigest_held {children : List (AggregateClaims × AggregateProof)}
    {blobs : Option BlobMatrix} {requested : Option (Option (Vector UInt8 32))}
    {root : Option (Vector UInt8 32)} (hb : ∀ matrix ∈ blobs, matrix.IsCodewords)
    (h : publishedDaRoot children blobs requested = .ok root)
    {statement : NodeStatement} {witness : NodeWitness}
    (hs : ∀ xmss sphincs leanPcs, statement.claims.daDigest =
      (AggregateClaims.mk xmss sphincs leanPcs root).nodeClaims.daDigest)
    (hw : witness.daMatrix = blobs.map fun matrix ↦
      (⟨matrix.commitment, LeanDa.membershipChallenge matrix.commitment⟩, matrix.witness))
    (hc : ∀ p ∈ children, ∃ c ∈ witness.children, c.statement.claims = p.1.nodeClaims) :
    DaDigestHeld statement witness := by
  have hs := hs [] [] []
  unfold DaDigestHeld
  cases blobs with
  | some matrix =>
    have hroot : root = some (bytesOfDigest matrix.commitment) := by
      unfold publishedDaRoot at h
      dsimp only at h
      split at h
      · cases h
      · cases h; rfl
    subst hroot
    rw [hw]
    dsimp only [Option.map_some]
    refine ⟨?_, matrix.rowCount.1, matrix.rowCount.2, fun row hr ↦ (hb matrix rfl row hr).1, rfl,
      fun row hr ↦ (hb matrix rfl row hr).2 _⟩
    rw [hs, AggregateClaims.nodeClaims]
    dsimp only
    rw [digestOfBytes_bytesOfDigest]
  | none =>
    rw [hw]
    dsimp only [Option.map_none]
    cases root with
    | none => exact .inl hs
    | some r =>
      have hp : ∃ p ∈ children, p.1.daCommitment = some r := by
        unfold publishedDaRoot at h
        cases requested with
        | none =>
          obtain ⟨p, hp, hr⟩ := Option.bind_eq_some_iff.mp (Except.ok.inj h)
          exact ⟨p, List.mem_of_find?_eq_some hp, hr⟩
        | some requested =>
          cases requested with
          | none => cases h
          | some wanted =>
            dsimp only at h
            split at h
            · cases h
              obtain ⟨p, hp, hr⟩ := List.any_eq_true.mp ‹_›
              exact ⟨p, hp, of_decide_eq_true hr⟩
            · cases h
      obtain ⟨p, hp, hr⟩ := hp
      obtain ⟨c, hcw, hcc⟩ := hc p hp
      refine .inr ⟨c, hcw, ?_⟩
      rw [hcc, hs, AggregateClaims.nodeClaims, AggregateClaims.nodeClaims, hr]

/-! ## The node -/

-- Of any numbers, so that the kernel does not evaluate the length of the guest's bytecode.
private theorem exponent_eq {a b n : ℕ} (ha : 2 ^ a = n) (hb : n = 2 ^ b) : a = b :=
  Nat.pow_right_injective le_rfl (ha.trans hb)

/-- Children the aggregate verifier accepts carry claims at points of the bytecode's coordinates. -/
theorem carriedShaped_of_verify {children : List (AggregateClaims × AggregateProof)}
    (hv : ∀ p ∈ children, p.2.verify p.1 = true) : CarriedShaped children := fun p hp ↦ by
  have h := hv p hp
  rw [AggregateProof.verify] at h
  simp only [Bool.and_eq_true, decide_eq_true_iff] at h
  exact exponent_eq h.1.2 two_pow_bytecodeVars

/-- **What `assemble` builds is a node the completeness of the guest's prover covers**
(`GuestChoice.Valid`, `Security/Corollaries.lean`): of children the aggregate verifier accepts and
blobs whose rows are codewords, the statement and the witness meet `NodeRelation` and
`DeployedLimits`, and the rate is in range. -/
theorem assemble_valid {children : List (AggregateClaims × AggregateProof)}
    {rawXmss : List (LeanXmss.PublicKey × HashSig.Message × LeanXmss.Signature)}
    {rawSphincs : List (Sphincs.PublicKey × HashSig.Message × Sphincs.Signature)}
    {rawLeanPcs : List OpenedLeanPcsClaim}
    {blobs : Option BlobMatrix} {output : OutputClaims} {logInvRate : Nat}
    {claims : AggregateClaims} {node : NodeStatement} {witness : NodeWitness}
    (hv : ∀ p ∈ children, p.2.verify p.1 = true) (hb : ∀ matrix ∈ blobs, matrix.IsCodewords)
    (h : assemble children rawXmss rawSphincs rawLeanPcs blobs output logInvRate =
      .ok (claims, node, witness)) :
    (Guest.Completeness.GuestChoice.mk node witness logInvRate).Valid := by
  obtain ⟨-, -, -, hdef⟩ := assemble_spec (carriedShaped_of_verify hv) h
  unfold assemble at h
  obtain ⟨hrate, h⟩ := ok_guard h
  obtain ⟨hn, h⟩ := ok_guard h
  obtain ⟨daRoot, hda, h⟩ := ok_bind h
  iterate 3 obtain ⟨-, h⟩ := ok_guard h
  obtain ⟨hw, h⟩ := ok_guard h
  obtain ⟨xmss, hx, h⟩ := ok_bind h
  obtain ⟨sphincs, hs, h⟩ := ok_bind h
  obtain ⟨leanPcs, hp, h⟩ := ok_bind h
  obtain ⟨-, h⟩ := ok_guard_not h
  obtain ⟨-, h⟩ := ok_guard h
  obtain ⟨hraw, h⟩ := ok_guard h
  obtain ⟨hopened, h⟩ := ok_guard h
  cases hm : children.mapM fun (claims, proof) ↦
      child (deployedIv Guest.guestProgram) claims proof with
  | none => simp only [hm] at h; cases h
  | some read =>
    simp only [hm] at h
    obtain ⟨hl, hr⟩ := mapM_child hm
    cases h
    obtain ⟨hvx, hvs⟩ := Bool.and_eq_true_iff.mp hraw
    refine ⟨⟨⟨fun raw hr ↦ ?_, fun raw hr ↦ ?_, ?_, ?_⟩, ⟨List.all_eq_true.mp hopened, ?_⟩,
      daDigest_held hb hda (fun _ _ _ ↦ rfl) rfl fun p hp ↦ ?_, fun c hcr ↦ ?_, hdef⟩, ⟨?_⟩, hrate⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      exact List.all_eq_true.mp hvx x hx
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      exact List.all_eq_true.mp hvs x hx
    · dsimp only
      rw [List.map_map, map_read (·.xmss) hm]
      exact published_covered hx
    · dsimp only
      rw [List.map_map, map_read (·.sphincs) hm]
      exact published_covered hs
    · dsimp only
      rw [map_read (·.leanPcs) hm]
      exact published_covered hp
    · have hmem : p.1.nodeClaims ∈ read.map fun c ↦ c.statement.claims := by
        rw [show (read.map fun c ↦ c.statement.claims) = _ from map_read (fun c ↦ c) hm]
        exact List.mem_map_of_mem (f := fun p ↦ p.1.nodeClaims) hp
      obtain ⟨c, hcr, hcc⟩ := List.mem_map.mp hmem
      exact ⟨c, hcr, hcc⟩
    · obtain ⟨p, hp, hcp⟩ := hr c hcr
      exact child_proven (hv p hp) hcp
    · dsimp only
      rw [map_read (fun c ↦ c.xmss.length + c.sphincs.length + c.leanPcs.length) hm, hl, List.length_map,
        List.length_map, Option.map_map]
      exact hw

end
end LeanVM.Aggregate
