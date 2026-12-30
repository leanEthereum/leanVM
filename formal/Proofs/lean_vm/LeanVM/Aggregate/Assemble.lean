/-
  LeanVM.Aggregate.Assemble

  `assemble` makes a node of the relation, of every valid request: each of its checks passes, and
  the statement and witness it returns satisfy `NodeRelation` and the deployed limits.
-/

module

public import Security.GuestCompleteness
public import Security.AggregateCompleteness
import LeanVM.Facts.SortDedup
import LeanVM.Facts.DigestBytes
import LeanVM.Aggregate.Child
import LeanVM.Guest.Batch.Complete
import LeanVM.Facts.SubMultiset
import LeanVM.ToMathlib.List
import LeanVM.Guest.Start

/-!
# `assemble` on a valid request

The checks of `assemble` are discharged by the fields of `Request.Valid` and by the children's
acceptance (`child_of_verify`). The guest's bytecode and IV stay opaque: the facts on them are
stated over the abstract `guestBytecode`.
-/

public section

namespace LeanVM.Aggregate

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

/-! ## The guest's bytecode -/

private theorem log2_length_eq : Nat.log2 guestBytecode.length = bytecodeVars := rfl

/-- The bytecode's length is the power of two its variables give. -/
private theorem guestBytecode_length_eq : guestBytecode.length = 2 ^ bytecodeVars := by
  obtain ⟨n, hn⟩ : ∃ n, guestBytecode.length = 2 ^ n := ⟨_, Guest.End.bytecode_length⟩
  rw [← log2_length_eq, hn, Nat.log2_two_pow]

/-- A claim at a point of the right size holds, whatever the bytecode. -/
private theorem holds_of_length {bytecode : List K} {point : List E}
    (h : 2 ^ point.length = bytecode.length) :
    (⟨point, multilinearEval (bytecode.map ofK) point⟩ : BytecodeClaim).Holds bytecode := ⟨h, rfl⟩

private theorem honestClaim_eq (point : List E) :
    honestClaim point = ⟨point, multilinearEval (guestBytecode.map ofK) point⟩ := rfl

/-! ## Relating lists -/

private theorem mapM_forall₂ {α β : Type} {f : α → Option β} {R : α → β → Prop} :
    ∀ l : List α, (∀ a ∈ l, ∃ b, f a = some b ∧ R a b) →
      ∃ r, l.mapM f = some r ∧ List.Forall₂ R l r
  | [], _ => ⟨[], by simp, .nil⟩
  | a :: l, hf => by
    obtain ⟨b, hb, hR⟩ := hf a List.mem_cons_self
    obtain ⟨r, hr, hF⟩ := mapM_forall₂ l fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)
    exact ⟨b :: r, by simp [List.mapM_cons, hb, hr], .cons hR hF⟩

private theorem forall₂_map_eq {α β γ : Type} {R : α → β → Prop} {g : α → γ} {k : β → γ}
    (hg : ∀ a b, R a b → g a = k b) :
    ∀ {l : List α} {r : List β}, List.Forall₂ R l r → l.map g = r.map k
  | _, _, .nil => rfl
  | _, _, .cons hR hF => by rw [List.map_cons, List.map_cons, hg _ _ hR, forall₂_map_eq hg hF]

/-! ## The children -/

/-- The node reads every child of a valid request. -/
private theorem children_read {request : Request} (h : request.Valid) :
    ∃ read, (request.children.mapM fun (claims, proof) ↦
      child (deployedIv Guest.guestProgram) claims proof) = some read ∧
      List.Forall₂ ChildOf request.children read := by
  refine mapM_forall₂ _ ?_
  rintro ⟨claims, proof⟩ hp
  obtain ⟨c, hc⟩ := child_of_verify (h.children claims proof hp)
  exact ⟨c, hc.reads, hc⟩

/-! ## The checks -/

/-- The requested claims, or all the inputs hold. -/
private theorem claims_cases (request : Request) :
    (request.output = none ∧ request.claims = request.held) ∨
      ∃ c, request.output = some c ∧ request.claims = c := by
  unfold Request.claims
  cases request.output <;> simp

private theorem claims_sorted {request : Request} (h : request.Valid) :
    request.claims.Sorted = true := by
  rcases claims_cases request with ⟨-, hc⟩ | ⟨c, ho, hc⟩
  · rw [hc]
    exact sorted_held request
  · rw [hc]
    exact (h.output c (by simp [ho])).1

private theorem claims_covered {request : Request} (h : request.Valid) :
    (∀ x ∈ request.claims.xmss, x ∈ request.held.xmss) ∧
      (∀ x ∈ request.claims.sphincs, x ∈ request.held.sphincs) ∧
      ∀ x ∈ request.claims.leanPcs, x ∈ request.held.leanPcs := by
  rcases claims_cases request with ⟨-, hc⟩ | ⟨c, ho, hc⟩
  · rw [hc]
    exact ⟨fun _ hx ↦ hx, fun _ hx ↦ hx, fun _ hx ↦ hx⟩
  · rw [hc]
    have := h.output c (by simp [ho])
    exact ⟨fun _ hx ↦ this.2.1 hx, fun _ hx ↦ this.2.2.1 hx, fun _ hx ↦ this.2.2.2.1 hx⟩

private theorem daRoots_ne_nil (request : Request) : request.daRoots ≠ [] := by
  unfold Request.daRoots
  cases request.blobs <;> simp

private theorem claims_root {request : Request} (h : request.Valid) :
    request.claims.daCommitment ∈ request.daRoots := by
  rcases claims_cases request with ⟨-, hc⟩ | ⟨c, ho, hc⟩
  · rw [hc]
    show request.daRoots.headD none ∈ request.daRoots
    cases hr : request.daRoots with
    | nil => exact absurd hr (daRoots_ne_nil request)
    | cons a t => simp
  · rw [hc]
    exact (h.output c (by simp [ho])).2.2.2.2

/-- The budget bounds the raw leanPCS statement's claims. -/
private theorem length_rawLeanPcs_le {request : Request} (h : request.Valid) :
    request.rawLeanPcs.length ≤ LeanPcs.maxClaimsPerStatement := by
  have hb := h.budget
  unfold Request.weight nodeWeight nodeBudget at hb
  unfold LeanPcs.maxClaimsPerStatement
  omega

/-! ## The node -/

/-- The batching's claim and hints: the leaf's, or the honest prover's, on `n` variables. -/
private theorem batching {n : ℕ} (hbl : guestBytecode.length = 2 ^ n) {read : List Child}
    (hlen : read.length ≤ Guest.Batch.maxRecursions)
    (hh : ∀ c ∈ read, c.freshClaim.Holds guestBytecode ∧ c.statement.deferredClaim.Holds guestBytecode)
    (P : BatchingHints × BytecodeClaim)
    (hP : P = if read = [] then (⟨[], 0⟩, honestClaim (List.replicate n 0))
      else Guest.Batch.prove n (guestBytecode.map ofK)
        (read.map fun c ↦ ⟨statementDigest (deployedIv Guest.guestProgram) c.statement, c.freshClaim,
          c.statement.deferredClaim⟩)) :
    P.2.Holds guestBytecode ∧
      (if read = [] then P.2.bytecodePoint = List.replicate n 0
        else Guest.Batch.batch n
          (read.map fun c ↦ ⟨statementDigest (deployedIv Guest.guestProgram) c.statement, c.freshClaim,
            c.statement.deferredClaim⟩) P.1 = some P.2) := by
  by_cases hr : read = []
  · simp only [hr, ↓reduceIte] at hP ⊢
    subst hP
    rw [honestClaim_eq]
    refine ⟨holds_of_length ?_, rfl⟩
    rw [List.length_replicate]
    exact hbl.symm
  · simp only [hr, ↓reduceIte] at hP ⊢
    subst hP
    have hb := Guest.Batch.batch_prove hbl
      (cs := read.map fun c ↦ ⟨statementDigest (deployedIv Guest.guestProgram) c.statement,
        c.freshClaim, c.statement.deferredClaim⟩) (by simpa using hlen) (by
        intro c hc
        obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
        exact hh c' hc')
    exact ⟨hb.2, hb.1⟩

/-- **The node `assemble` makes of a valid request**: the node's claims are the request's, sorted,
its deferred claim holds, and it satisfies the relation and the deployed limits. -/
structure Assembled (request : Request) (statement : NodeStatement) (witness : NodeWitness) :
    Prop where
  assemble_eq : assemble request = some (request.claims, statement, witness)
  claims_eq : statement.claims = request.claims.nodeClaims
  sorted : request.claims.Sorted = true
  holds : statement.deferredClaim.Holds guestBytecode
  relation : NodeRelation guestBytecode (deployedIv Guest.guestProgram) statement witness
  limits : Guest.DeployedLimits statement witness

/-- **`assemble` makes a node of the relation, of every valid request.** -/
theorem assemble_complete {request : Request} (h : request.Valid) :
    ∃ statement witness, Assembled request statement witness := by
  obtain ⟨read, hmap, hF⟩ := children_read h
  have hsorted := claims_sorted h
  have ⟨hcovx, hcovs, hcovl⟩ := claims_covered h
  have hroot := claims_root h
  have hlen : read.length = request.children.length := hF.length_eq.symm
  have hle := h.recursions
  have hpcs := length_rawLeanPcs_le h
  have hhold : ∀ c ∈ read,
      c.freshClaim.Holds guestBytecode ∧ c.statement.deferredClaim.Holds guestBytecode := by
    intro c hc
    obtain ⟨p, -, hp⟩ := List.forall₂_mem_right hF c hc
    exact ⟨hp.fresh_holds, hp.deferred_holds⟩
  obtain ⟨P, hP⟩ : ∃ P : BatchingHints × BytecodeClaim,
      P = if read = [] then (⟨[], 0⟩, honestClaim (List.replicate bytecodeVars 0))
      else Guest.Batch.prove bytecodeVars (guestBytecode.map ofK)
        (read.map fun c ↦ ⟨statementDigest (deployedIv Guest.guestProgram) c.statement, c.freshClaim,
          c.statement.deferredClaim⟩) := ⟨_, rfl⟩
  obtain ⟨hPholds, hPbatch⟩ := batching guestBytecode_length_eq (by omega) hhold P hP
  -- The facts `assemble`'s checks read.
  have hchildrenSorted : (request.children.all fun (claims, _) ↦ claims.Sorted) = true := by
    refine List.all_eq_true.2 ?_
    rintro ⟨claims, proof⟩ hp
    obtain ⟨c, hc⟩ := child_of_verify (h.children claims proof hp)
    exact hc.sorted
  have houtputSorted : (request.output.all (·.Sorted)) = true := by
    cases ho : request.output with
    | none => rfl
    | some c => exact (h.output c (by simp [ho])).1
  have hcarried : (request.children.all fun (_, proof) ↦ proof.deferredClaim.bytecodeValue =
      multilinearEval (guestBytecode.map ofK) proof.deferredClaim.bytecodePoint) = true := by
    refine List.all_eq_true.2 ?_
    rintro ⟨claims, proof⟩ hp
    obtain ⟨c, hc⟩ := child_of_verify (h.children claims proof hp)
    exact decide_eq_true hc.carried
  have hcx : request.claims.xmss.all (request.held.xmss.contains ·) = true :=
    List.all_eq_true.2 fun x hx ↦ List.contains_iff_mem.2 (hcovx x hx)
  have hcs : request.claims.sphincs.all (request.held.sphincs.contains ·) = true :=
    List.all_eq_true.2 fun x hx ↦ List.contains_iff_mem.2 (hcovs x hx)
  have hcl : request.claims.leanPcs.all (request.held.leanPcs.contains ·) = true :=
    List.all_eq_true.2 fun x hx ↦ List.contains_iff_mem.2 (hcovl x hx)
  have hrootsC : request.daRoots.contains request.claims.daCommitment = true :=
    List.contains_iff_mem.2 hroot
  -- The node's witness, named once.
  obtain ⟨W, hW⟩ : ∃ W : NodeWitness, W = ⟨read, request.xmssSignatures, request.sphincsSignatures,
      request.rawLeanPcs, request.blobs.map fun matrix ↦
        (⟨matrix.commitment, LeanDa.membershipChallenge matrix.commitment⟩, matrix.witness),
      P.1⟩ := ⟨_, rfl⟩
  have hassemble :
      assemble request = some (request.claims, ⟨request.claims.nodeClaims, P.2⟩, W) := by
    subst hW
    unfold assemble
    simp only [h.rate.1, h.rate.2, hle, hrootsC, hchildrenSorted, houtputSorted, hpcs, h.budget, hcx,
      hcs, hcl, hcarried, h.xmss, h.sphincs, h.leanPcs, hmap, ← hP, guard, ↓reduceIte, and_self,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  -- What the children's statements hold.
  have hchildL : ∀ p ∈ request.children, ∃ c ∈ read, c.statement.claims = p.1.nodeClaims := by
    intro p hp
    obtain ⟨c, hc, hpc⟩ := List.forall₂_mem_right hF.flip p hp
    have hpc : ChildOf p c := hpc
    exact ⟨c, hc, by rw [hpc.statement_eq]; rfl⟩
  have hs := hsorted
  simp only [AggregateClaims.Sorted, Bool.and_eq_true] at hs
  have hsigx : ∀ raw ∈ request.xmssSignatures, LeanXmss.verify raw.1.1 raw.1.2 raw.2 = true := by
    intro raw hraw
    have := List.all_eq_true.1 h.xmss raw hraw
    obtain ⟨⟨key, message⟩, σ⟩ := raw
    simpa using this
  have hsigs : ∀ raw ∈ request.sphincsSignatures, Sphincs.verify raw.1.1 raw.1.2 raw.2 = true := by
    intro raw hraw
    have := List.all_eq_true.1 h.sphincs raw hraw
    obtain ⟨⟨key, message⟩, σ⟩ := raw
    simpa using this
  have hmx : IsSubMultiset request.claims.xmss (request.xmssSignatures.map (·.1) ++
      (read.map (·.statement.claims.xmss)).flatten) := by
    refine isSubMultiset_iff_subperm.2 (List.subperm_of_subset
      (nodup_of_strictlySorted (key := LeanXmssClaim.key) hs.1.1) fun x hx ↦ ?_)
    rcases (mem_held_xmss request x).1 (hcovx x hx) with hr | ⟨p, hp, hxp⟩
    · exact List.mem_append_left _ (mem_xmssSignatures_of_mem_rawXmss hr)
    · obtain ⟨c, hc, hcc⟩ := hchildL p hp
      refine List.mem_append_right _ (List.mem_flatten.2
        ⟨c.statement.claims.xmss, List.mem_map.2 ⟨c, hc, rfl⟩, ?_⟩)
      rw [hcc]
      exact hxp
  have hms : IsSubMultiset request.claims.sphincs (request.sphincsSignatures.map (·.1) ++
      (read.map (·.statement.claims.sphincs)).flatten) := by
    refine isSubMultiset_iff_subperm.2 (List.subperm_of_subset
      (nodup_of_strictlySorted (key := LeanSphincsClaim.key) hs.1.2) fun x hx ↦ ?_)
    rcases (mem_held_sphincs request x).1 (hcovs x hx) with hr | ⟨p, hp, hxp⟩
    · exact List.mem_append_left _ (mem_sphincsSignatures_of_mem_rawSphincs hr)
    · obtain ⟨c, hc, hcc⟩ := hchildL p hp
      refine List.mem_append_right _ (List.mem_flatten.2
        ⟨c.statement.claims.sphincs, List.mem_map.2 ⟨c, hc, rfl⟩, ?_⟩)
      rw [hcc]
      exact hxp
  have hml : IsSubMultiset request.claims.leanPcs
      ((LeanPcs.statement (request.rawLeanPcs.map (·.claim))).toList ++
        (read.map (·.statement.claims.leanPcs)).flatten) := by
    refine isSubMultiset_iff_subperm.2 (List.subperm_of_subset
      (nodup_of_strictlySorted (key := fun s : LeanPcs.Statement ↦ s.toList) hs.2) fun x hx ↦ ?_)
    rcases (mem_held_leanPcs request x).1 (hcovl x hx) with hr | ⟨p, hp, hxp⟩
    · exact List.mem_append_left _ (Option.mem_toList.2 hr)
    · obtain ⟨c, hc, hcc⟩ := hchildL p hp
      refine List.mem_append_right _ (List.mem_flatten.2
        ⟨c.statement.claims.leanPcs, List.mem_map.2 ⟨c, hc, rfl⟩, ?_⟩)
      rw [hcc]
      exact hxp
  have hda : DaDigestHeld ⟨request.claims.nodeClaims, P.2⟩ W := by
    subst hW
    unfold DaDigestHeld
    cases hb : request.blobs with
    | some matrix =>
      have hroot' : request.claims.daCommitment = some (bytesOfDigest matrix.commitment) := by
        simpa [Request.daRoots, hb] using hroot
      simp only [Option.map_some]
      refine ⟨?_, h.blobs matrix (by simp [hb])⟩
      simp only [AggregateClaims.nodeClaims, hroot', digestOfBytes_bytesOfDigest]
    | none =>
      simp only [Option.map_none]
      have hroot' := hroot
      unfold Request.daRoots at hroot'
      simp only [hb] at hroot'
      rcases List.mem_append.1 hroot' with hmem | hmem
      · obtain ⟨hmem, -⟩ := List.mem_filter.1 hmem
        obtain ⟨⟨claims, pr⟩, hp, hpx⟩ := List.mem_map.1 hmem
        have hpx' : claims.daCommitment = request.claims.daCommitment := hpx
        obtain ⟨c, hc, hcc⟩ := hchildL _ hp
        refine Or.inr ⟨c, hc, ?_⟩
        show c.statement.claims.daDigest = request.claims.nodeClaims.daDigest
        rw [hcc]
        simp only [AggregateClaims.nodeClaims, hpx']
      · have hx : request.claims.daCommitment = none := by simpa using hmem
        exact Or.inl (by simp only [AggregateClaims.nodeClaims, hx])
  have hcp : ChildrenProven guestBytecode (deployedIv Guest.guestProgram) W := by
    subst hW
    intro c hc
    obtain ⟨p, -, hp⟩ := List.forall₂_mem_right hF c hc
    exact hp.accepted
  have hbatched : DeferredClaimBatched guestBytecode (deployedIv Guest.guestProgram)
      ⟨request.claims.nodeClaims, P.2⟩ W := by
    subst hW
    unfold DeferredClaimBatched BytecodeClaim.HasZeroPoint NodeWitness.childClaims
    rw [log2_length_eq]
    exact hPbatch
  have e2 : (request.children.map fun (claims, _) ↦
      claims.xmss.length + claims.sphincs.length + claims.leanPcs.length) =
      read.map fun child ↦ child.statement.claims.xmss.length +
        child.statement.claims.sphincs.length + child.statement.claims.leanPcs.length :=
    forall₂_map_eq (fun ⟨claims, proof⟩ c hc ↦ by
      show claims.xmss.length + claims.sphincs.length + claims.leanPcs.length =
        c.statement.claims.xmss.length + c.statement.claims.sphincs.length +
          c.statement.claims.leanPcs.length
      rw [hc.statement_eq]
      rfl) hF
  subst hW
  refine ⟨⟨request.claims.nodeClaims, P.2⟩, _, {
    assemble_eq := hassemble
    claims_eq := rfl
    sorted := hsorted
    holds := hPholds
    relation := ⟨⟨hsigx, hsigs, hmx, hms⟩, ⟨List.all_eq_true.1 h.leanPcs, hml⟩, hda, hcp, hbatched⟩
    limits := ?_ }⟩
  refine ⟨le_of_eq_of_le ?_ h.budget⟩
  unfold Request.weight
  show nodeWeight read.length _ _ _ _ _ = _
  rw [hlen, ← e2]
  exact congrArg (nodeWeight _ · _ _ _ _) (by simp only [Option.map_map]; rfl)

end LeanVM.Aggregate

end
