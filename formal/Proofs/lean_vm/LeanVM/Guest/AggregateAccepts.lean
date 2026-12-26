/-
  LeanVM.Guest.AggregateAccepts

  `assemble` accepts every honest request, and publishes the claims it is asked for.
-/

module

public import LeanVM.Guest.AggregateNode
import LeanVM.Guest.B1.VerifySub.Segments
import LeanVM.Protocol.WithHashBridge
import Mathlib.Data.List.Sort

/-!
# `assemble` accepts every honest request

`assemble` (`Spec/Aggregate.lean`) refuses a request that fails one of its checks. An honest one
(`HonestRequest`) passes them all (`assemble_accepts`): its children and its raw signatures verify,
its output is one they hold (`OutputHeld`), and it is within the limits.

* A child the aggregate verifier accepts has sorted claims, carries the bytecode's own value,
  announces sizes that read, and leaves a point on the bytecode (`child_read`). The verifier's first
  step reads the sizes, and what it reads does not depend on the hash (`announced_of_prefix`).
* Requested claims the inputs cover are published (`published_only`), and no others
  (`published_eq`, `assemble_only`): keys are injective, so sorting without repeats loses no claim.

`honest_request` puts this together with `assemble_valid`: the node is one the completeness of the
guest's prover covers.
-/

namespace LeanVM.Aggregate

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

@[expose] public section

/-! ## A child that verifies is read -/

/-- The sizes a proof announces read where the verifier's steps before its evaluation return. -/
theorem announced_of_prefix {bytecode : List K} {iv publicInput : Digest256} {proof : Proof}
    {y : Defers.Pre} {s : VerifierProgramState}
    (h : runWithHash (m := Id) (keccak256With keccakF1600) keccakF1600
      (Defers.prefixProg bytecode publicInput) (childStart iv publicInput proof) = some (y, s)) :
    (announcedLayoutAndRate bytecode proof).isSome = true := by
  unfold Defers.prefixProg at h
  simp only [VerifierProgram.bind_eq, runWithHash_bind] at h
  obtain ⟨⟨a, s1⟩, h1, -⟩ := Option.bind_eq_some_iff.mp h
  have e := Guest.B1.VerifySub.ReadOnlyA.runBytes_eq _
    ((Guest.B1.VerifySub.readOnly_iff _).1 (Guest.B1.VerifySub.readOnly_readSizes bytecode))
    (fun _ ↦ default) (keccak256With keccakF1600) (fun _ ↦ default) keccakF1600 ⟨default, [], none⟩
    ⟨keccakF1600 (seedInput iv publicInput), [], none⟩ rfl rfl proof [] [] {} {}
  unfold announcedLayoutAndRate
  rw [runPure_eq_withHash]
  refine (congrArg Option.isSome (e.trans (congrArg _ h1))).trans rfl

/-- **A child the aggregate verifier accepts passes `assemble`'s checks and is read.** -/
theorem child_read {claims : AggregateClaims} {proof : AggregateProof}
    (hv : proof.verify claims = true) :
    claims.Sorted = true ∧
      proof.deferredClaim.bytecodeValue =
        multilinearEval (guestBytecode.map ofK) proof.deferredClaim.bytecodePoint ∧
      (announcedLayoutAndRate guestBytecode proof.proof).isSome = true ∧
      ∃ c, child (deployedIv Guest.guestProgram) claims proof = some c := by
  rw [AggregateProof.verify] at hv
  simp only [Bool.and_eq_true, decide_eq_true_iff] at hv
  obtain ⟨⟨⟨hsorted, hv⟩, -⟩, hvalue⟩ := hv
  obtain ⟨y, s, hy, -, -⟩ := deferred_of_verify hv
  have hs : (⟨claims.nodeClaims, honestClaim proof.deferredClaim.bytecodePoint⟩ : NodeStatement) =
      statement claims proof := by
    rw [honestClaim, hvalue, statement]
  refine ⟨hsorted, hvalue.symm, announced_of_prefix hy, ?_⟩
  have hp := freshPoint_of_prefix hy
  unfold child
  rw [hs]
  exact ⟨_, Option.bind_eq_some_iff.mpr ⟨_, hp, rfl⟩⟩

theorem mapM_child_ok {iv : Digest256} : ∀ {children : List (AggregateClaims × AggregateProof)},
    (∀ p ∈ children, ∃ c, child iv p.1 p.2 = some c) →
      ∃ read, (children.mapM fun (claims, proof) ↦ child iv claims proof) = some read
  | [], _ => ⟨[], rfl⟩
  | p :: children, h => by
    obtain ⟨c, hc⟩ := h p List.mem_cons_self
    obtain ⟨cs, hcs⟩ := mapM_child_ok fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    refine ⟨c :: cs, ?_⟩
    rw [List.mapM_cons]
    exact Option.bind_eq_some_iff.mpr ⟨c, hc, Option.bind_eq_some_iff.mpr ⟨cs, hcs, rfl⟩⟩

/-! ## The claims published -/

theorem length_dedup {α : Type} (key : α → List UInt8) (l : List α) :
    (sortDedup.dedup key l).length ≤ l.length := by
  induction l using sortDedup.dedup.induct key with
  | case1 a b rest hk ih =>
    rw [sortDedup.dedup, ite_eq_left hk]
    simp only [List.length_cons] at ih ⊢
    omega
  | case2 a b rest hk ih =>
    rw [sortDedup.dedup, ite_eq_right hk]
    simp only [List.length_cons] at ih ⊢
    omega
  | case3 l hl =>
    rw [sortDedup.dedup.eq_def]
    rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp
    · simp
    · exact absurd rfl (hl a b rest)

theorem length_sortDedup {α : Type} (key : α → List UInt8) (l : List α) :
    (sortDedup key l).length ≤ l.length :=
  (length_dedup key _).trans (List.length_mergeSort _).le

/-- Every key of a list is a key of the list without repeats. -/
theorem exists_mem_dedup {α : Type} (key : α → List UInt8) (l : List α) :
    ∀ x ∈ l, ∃ y ∈ sortDedup.dedup key l, key y = key x := by
  induction l using sortDedup.dedup.induct key with
  | case1 a b rest hk ih =>
    rw [sortDedup.dedup, ite_eq_left hk]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ih _ List.mem_cons_self
    · rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨y, hy, e⟩ := ih a List.mem_cons_self
        exact ⟨y, hy, e.trans hk⟩
      · exact ih x (List.mem_cons_of_mem _ hx)
  | case2 a b rest hk ih =>
    rw [sortDedup.dedup, ite_eq_right hk]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨y, hy, e⟩ := ih x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, e⟩
  | case3 l hl =>
    rw [sortDedup.dedup.eq_def]
    rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · intro x hx; exact absurd hx List.not_mem_nil
    · intro x hx; exact ⟨x, hx, rfl⟩
    · exact absurd rfl (hl a b rest)

theorem exists_mem_sortDedup {α : Type} (key : α → List UInt8) {l : List α} {x : α} (hx : x ∈ l) :
    ∃ y ∈ sortDedup key l, key y = key x :=
  exists_mem_dedup key _ x (List.mem_mergeSort.mpr hx)

theorem mem_of_mem_sortDedup {α : Type} (key : α → List UInt8) {l : List α} {x : α}
    (hx : x ∈ sortDedup key l) : x ∈ l :=
  List.mem_mergeSort.mp ((dedup_spec key _ (pairwise_mergeSort_key key _)).2 x hx)

theorem sortDedup_ne_nil {α : Type} (key : α → List UInt8) {l : List α} (h : l ≠ []) :
    sortDedup key l ≠ [] := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l h
  obtain ⟨y, hy, -⟩ := exists_mem_sortDedup key hx
  exact List.ne_nil_of_mem hy

private theorem key_injective {α β : Type} {f : α → List UInt8} {g : β → List UInt8} {n : ℕ}
    (hn : ∀ a, (f a).length = n) (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective fun c : α × β ↦ f c.1 ++ g c.2 := fun a b h ↦ by
  obtain ⟨h1, h2⟩ := List.append_inj h ((hn _).trans (hn _).symm)
  exact Prod.ext (hf h1) (hg h2)

theorem LeanXmssClaim.key_injective : Function.Injective LeanXmssClaim.key :=
  Aggregate.key_injective (n := 40) (f := fun pk : LeanXmss.PublicKey ↦ pk.bytes.toList)
    (g := fun m : HashSig.Message ↦ m.bytes.toList) (fun _ ↦ Vector.length_toList)
    (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg _ (Vector.toList_inj.mp h))
    fun ⟨_⟩ ⟨_⟩ h ↦ congrArg _ (Vector.toList_inj.mp h)

theorem LeanSphincsClaim.key_injective : Function.Injective LeanSphincsClaim.key :=
  Aggregate.key_injective (n := 40) (f := fun pk : Sphincs.PublicKey ↦ pk.bytes.toList)
    (g := fun m : HashSig.Message ↦ m.bytes.toList) (fun _ ↦ Vector.length_toList)
    (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg _ (Vector.toList_inj.mp h))
    fun ⟨_⟩ ⟨_⟩ h ↦ congrArg _ (Vector.toList_inj.mp h)

/-- The claims of raw signatures, one of each kept, are their claims. -/
theorem mem_claims_sortDedup {α σ : Type} {key : α → List UInt8} (hk : Function.Injective key)
    {claim : σ → α} {raw : List σ} {c : α} :
    c ∈ (sortDedup (fun x ↦ key (claim x)) raw).map claim ↔ c ∈ raw.map claim := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact List.mem_map_of_mem (mem_of_mem_sortDedup _ hx)
  · intro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    obtain ⟨y, hy, e⟩ := exists_mem_sortDedup (fun x ↦ key (claim x)) hx
    exact List.mem_map.mpr ⟨y, hy, hk e⟩

/-- **Requested claims that the inputs cover are published.** -/
theorem published_only {α : Type} [DecidableEq α] {key : α → List UInt8}
    (hk : Function.Injective key) {raw : List α} {children : List (List α)} {wanted : List α}
    (h : ∀ c ∈ wanted, c ∈ raw ++ children.flatten) :
    ∃ claims, published key raw children (some wanted) = .ok claims := by
  unfold published
  dsimp only
  rw [ite_eq_left]
  · exact ⟨_, rfl⟩
  · refine List.all_eq_true.mpr fun c hc ↦ ?_
    obtain ⟨y, hy, e⟩ := exists_mem_sortDedup key (h c hc)
    rw [← hk e]
    exact List.contains_iff_mem.mpr hy

theorem pairwise_of_strictlySorted {α : Type} {key : α → List UInt8} : ∀ {l : List α},
    StrictlySorted key l = true → l.Pairwise fun a b ↦ key a < key b
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    rw [StrictlySorted, Bool.and_eq_true, decide_eq_true_iff] at h
    have ih := pairwise_of_strictlySorted h.2
    refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, ih⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact Std.lt_trans h.1 (List.rel_of_pairwise_cons ih hx)

/-- **The claims published are the ones requested**, where some are. -/
theorem published_eq {α : Type} [DecidableEq α] {key : α → List UInt8} {raw : List α}
    {children : List (List α)} {wanted claims : List α} (hs : StrictlySorted key wanted = true)
    (h : published key raw children (some wanted) = .ok claims) : claims = wanted := by
  have hp := pairwise_of_strictlySorted (strictlySorted_published h)
  unfold published at h
  dsimp only at h
  split at h
  · rename_i hall
    cases h
    have : Std.Irrefl fun a b : α ↦ key a < key b := ⟨fun a ↦ Std.lt_irrefl⟩
    refine List.Pairwise.eq_of_mem_iff hp (pairwise_of_strictlySorted hs) fun c ↦ ?_
    rw [List.mem_filter]
    exact ⟨fun h ↦ List.contains_iff_mem.mp h.2, fun h ↦
      ⟨List.contains_iff_mem.mp (List.all_eq_true.mp hall c h), List.contains_iff_mem.mpr h⟩⟩
  · cases h

/-! ## The requests accepted -/

/-- **The output is one the inputs hold**: every claim, where there is one, or requested claims, at
least one, each list strictly sorted, of the raw signatures or the children, with the root of the
blobs, or else none or a child's. -/
def OutputHeld (children : List (AggregateClaims × AggregateProof))
    (rawXmss : List (LeanXmss.PublicKey × HashSig.Message × LeanXmss.Signature))
    (rawSphincs : List (Sphincs.PublicKey × HashSig.Message × Sphincs.Signature))
    (blobs : Option BlobMatrix) : OutputClaims → Prop
  | .all => rawXmss ≠ [] ∨ rawSphincs ≠ [] ∨ blobs ≠ none ∨ ∃ p ∈ children, p.1 ≠ ⟨[], [], none⟩
  | .only claims => claims.Sorted = true ∧ claims ≠ ⟨[], [], none⟩ ∧
      (∀ c ∈ claims.xmss, c ∈ rawXmss.map (fun x ↦ (x.1, x.2.1)) ++
        (children.map (·.1.xmss)).flatten) ∧
      (∀ c ∈ claims.sphincs, c ∈ rawSphincs.map (fun x ↦ (x.1, x.2.1)) ++
        (children.map (·.1.sphincs)).flatten) ∧
      match blobs with
      | some matrix => claims.daCommitment = some (bytesOfDigest matrix.commitment)
      | none => claims.daCommitment = none ∨
          ∃ p ∈ children, p.1.daCommitment = claims.daCommitment

/-- **An honest request**: children the aggregate verifier accepts, raw signatures that verify, and
an output they hold (`OutputHeld`), within the limits: the rate, the number of children and the size
budget, a repeated signature counted each time. -/
structure HonestRequest (children : List (AggregateClaims × AggregateProof))
    (rawXmss : List (LeanXmss.PublicKey × HashSig.Message × LeanXmss.Signature))
    (rawSphincs : List (Sphincs.PublicKey × HashSig.Message × Sphincs.Signature))
    (blobs : Option BlobMatrix) (output : OutputClaims) (logInvRate : Nat) : Prop where
  rate : 1 ≤ logInvRate ∧ logInvRate ≤ 4
  recursions : children.length ≤ Guest.Batch.maxRecursions
  children_verify : ∀ p ∈ children, p.2.verify p.1 = true
  xmss_verify : ∀ x ∈ rawXmss, LeanXmss.verify x.1 x.2.1 x.2.2 = true
  sphincs_verify : ∀ x ∈ rawSphincs, Sphincs.verify x.1 x.2.1 x.2.2 = true
  output_held : OutputHeld children rawXmss rawSphincs blobs output
  budget : nodeWeight children.length ((blobs.map (·.rows.length)).getD 0) rawXmss.length
    rawSphincs.length
    (children.map fun (claims, _) ↦ claims.xmss.length + claims.sphincs.length).sum ≤ nodeBudget

/-- The claims `output` requests, if it does. -/
def OutputClaims.requested : OutputClaims → Option AggregateClaims
  | .all => none
  | .only claims => some claims

-- Of any root, so that the kernel does not compute the blobs'.
private theorem root_held {root held : Option (Vector UInt8 32)} {e : AggregateError}
    (h : root = held) : (if (some root).any (· ≠ held) then Except.error e else .ok held) =
      Except.ok root := by
  subst h
  exact ite_eq_right (by simp)

/-- **A requested DA root that the inputs hold is published.** -/
theorem publishedDaRoot_only {children : List (AggregateClaims × AggregateProof)}
    {blobs : Option BlobMatrix} {root : Option (Vector UInt8 32)}
    (h : match blobs with
      | some matrix => root = some (bytesOfDigest matrix.commitment)
      | none => root = none ∨ ∃ p ∈ children, p.1.daCommitment = root) :
    publishedDaRoot children blobs (some root) = .ok root := by
  unfold publishedDaRoot
  cases blobs with
  | some matrix => exact root_held h
  | none =>
    cases root with
    | none => rfl
    | some r =>
      obtain ⟨p, hp, hpr⟩ := h.resolve_left (by simp)
      dsimp only
      rw [ite_eq_left (List.any_eq_true.mpr ⟨p, hp, decide_eq_true hpr⟩)]

/-- **What the node publishes**: its three parts exist, and are not all empty. -/
theorem published_ok {children : List (AggregateClaims × AggregateProof)}
    {rawXmss : List (LeanXmss.PublicKey × HashSig.Message × LeanXmss.Signature)}
    {rawSphincs : List (Sphincs.PublicKey × HashSig.Message × Sphincs.Signature)}
    {blobs : Option BlobMatrix} {output : OutputClaims}
    (h : OutputHeld children rawXmss rawSphincs blobs output) :
    (output.requested.all (·.Sorted)) = true ∧ ∃ xmss sphincs root,
      publishedDaRoot children blobs (output.requested.map (·.daCommitment)) = .ok root ∧
      published LeanXmssClaim.key
        ((sortDedup (fun (pk, message, _) ↦ LeanXmssClaim.key (pk, message)) rawXmss).map
          fun (pk, message, _) ↦ (pk, message))
        (children.map (·.1.xmss)) (output.requested.map (·.xmss)) = .ok xmss ∧
      published LeanSphincsClaim.key
        ((sortDedup (fun (pk, message, _) ↦ LeanSphincsClaim.key (pk, message)) rawSphincs).map
          fun (pk, message, _) ↦ (pk, message))
        (children.map (·.1.sphincs)) (output.requested.map (·.sphincs)) = .ok sphincs ∧
      ¬ (xmss = [] ∧ sphincs = [] ∧ root = none) := by
  cases output with
  | all =>
    refine ⟨rfl, ?_⟩
    have hraw {α σ : Type} {key : α → List UInt8} {claim : σ → α} {raw : List σ}
        {held : List (List α)} (hr : raw ≠ []) :
        sortDedup key ((sortDedup (fun x ↦ key (claim x)) raw).map claim ++ held.flatten) ≠ [] :=
      sortDedup_ne_nil _ (List.append_ne_nil_of_left_ne_nil
        (fun e ↦ sortDedup_ne_nil _ hr (List.map_eq_nil_iff.mp e)) _)
    have hchild {α : Type} {key : α → List UInt8} {raw : List α} {held : List (List α)}
        {l : List α} (hl : l ∈ held) (hn : l ≠ []) :
        sortDedup key (raw ++ held.flatten) ≠ [] := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hn
      exact sortDedup_ne_nil _ (List.ne_nil_of_mem
        (List.mem_append_right _ (List.mem_flatten_of_mem hl hx)))
    cases blobs with
    | some matrix =>
      exact ⟨_, _, some (bytesOfDigest matrix.commitment), rfl, rfl, rfl, fun e ↦ by cases e.2.2⟩
    | none =>
      refine ⟨_, _, (children.find? (·.1.daCommitment.isSome)).bind (·.1.daCommitment), rfl, rfl,
        rfl, fun e ↦ ?_⟩
      rcases h with h | h | h | ⟨p, hp, hne⟩
      · exact hraw h e.1
      · exact hraw h e.2.1
      · exact h rfl
      · refine hne ?_
        obtain ⟨⟨xmss, sphincs, root⟩, proof⟩ := p
        have h1 : xmss = [] := by_contra fun hn ↦
          hchild (List.mem_map_of_mem (f := fun p ↦ p.1.xmss) hp) hn e.1
        have h2 : sphincs = [] := by_contra fun hn ↦
          hchild (List.mem_map_of_mem (f := fun p ↦ p.1.sphincs) hp) hn e.2.1
        have h3 : root = none := by
          by_contra hn
          have hs : (children.find? (·.1.daCommitment.isSome)).isSome := List.find?_isSome.mpr
            ⟨_, hp, Option.isSome_iff_ne_none.mpr hn⟩
          obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
          have hd := List.find?_some hq
          have := e.2.2
          rw [hq, Option.bind_some] at this
          rw [this] at hd
          cases hd
        rw [h1, h2, h3]
  | only claims =>
    obtain ⟨hs, hne, hx, hp, hd⟩ := h
    have hs' := Bool.and_eq_true_iff.mp hs
    obtain ⟨xmss, hx⟩ := published_only (raw := (sortDedup (fun (pk, message, _) ↦
        LeanXmssClaim.key (pk, message)) rawXmss).map fun (pk, message, _) ↦ (pk, message))
      (children := children.map (·.1.xmss)) LeanXmssClaim.key_injective fun c hc ↦
        (List.mem_append.mp (hx c hc)).elim (fun h ↦ List.mem_append_left _
          ((mem_claims_sortDedup LeanXmssClaim.key_injective).mpr h)) (List.mem_append_right _)
    obtain ⟨sphincs, hp⟩ := published_only (raw := (sortDedup (fun (pk, message, _) ↦
        LeanSphincsClaim.key (pk, message)) rawSphincs).map fun (pk, message, _) ↦ (pk, message))
      (children := children.map (·.1.sphincs)) LeanSphincsClaim.key_injective fun c hc ↦
        (List.mem_append.mp (hp c hc)).elim (fun h ↦ List.mem_append_left _
          ((mem_claims_sortDedup LeanSphincsClaim.key_injective).mpr h)) (List.mem_append_right _)
    refine ⟨hs, xmss, sphincs, claims.daCommitment, ?_, hx, hp, fun e ↦ hne ?_⟩
    · exact publishedDaRoot_only hd
    · obtain ⟨a, b, c⟩ := claims
      obtain rfl : xmss = a := published_eq hs'.1 hx
      obtain rfl : sphincs = b := published_eq hs'.2 hp
      rw [e.1, e.2.1, show c = none from e.2.2]

private theorem exists_of_guard {ε β : Type} {c : Prop} [Decidable c] {e : ε}
    {f : PUnit → Except ε β} (hc : c) (h : ∃ b, f ⟨⟩ = .ok b) :
    ∃ b, (if c then f ⟨⟩ else throw e >>= f) = .ok b := by
  rwa [ite_eq_left hc]

private theorem exists_of_guard_not {ε β : Type} {c : Prop} [Decidable c] {e : ε}
    {f : PUnit → Except ε β} (hc : ¬ c) (h : ∃ b, f ⟨⟩ = .ok b) :
    ∃ b, (if c then throw e >>= f else f ⟨⟩) = .ok b := by
  rwa [ite_eq_right hc]

private theorem exists_of_bind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {a : α}
    (hx : x = .ok a) (h : ∃ b, f a = .ok b) : ∃ b, (x >>= f) = .ok b := by
  rw [hx]
  exact h

theorem nodeWeight_mono {n b x x' s s' c : ℕ} (hx : x' ≤ x) (hs : s' ≤ s)
    (h : nodeWeight n b x s c ≤ nodeBudget) : nodeWeight n b x' s' c ≤ nodeBudget := by
  unfold nodeWeight at h ⊢
  omega

/-- **`assemble` accepts every honest request.** -/
theorem assemble_accepts {children : List (AggregateClaims × AggregateProof)}
    {rawXmss : List (LeanXmss.PublicKey × HashSig.Message × LeanXmss.Signature)}
    {rawSphincs : List (Sphincs.PublicKey × HashSig.Message × Sphincs.Signature)}
    {blobs : Option BlobMatrix} {output : OutputClaims} {logInvRate : Nat}
    (h : HonestRequest children rawXmss rawSphincs blobs output logInvRate) :
    ∃ node, assemble children rawXmss rawSphincs blobs output logInvRate = .ok node := by
  obtain ⟨hrequested, xmss, sphincs, root, hroot, hx, hs, hne⟩ := published_ok h.output_held
  have hread := fun p hp ↦ child_read (h.children_verify p hp)
  obtain ⟨read, hm⟩ := mapM_child_ok (iv := deployedIv Guest.guestProgram)
    fun p hp ↦ (hread p hp).2.2.2
  unfold assemble
  refine exists_of_guard h.rate (exists_of_guard h.recursions (exists_of_bind hroot
    (exists_of_guard (List.all_eq_true.mpr fun p hp ↦ (hread p hp).1)
    (exists_of_guard hrequested
    (exists_of_guard (nodeWeight_mono (length_sortDedup _ _) (length_sortDedup _ _) h.budget)
    (exists_of_bind hx (exists_of_bind hs (exists_of_guard_not hne
    (exists_of_guard (List.all_eq_true.mpr fun p hp ↦ decide_eq_true (hread p hp).2.1)
    (exists_of_guard (List.all_eq_true.mpr fun p hp ↦ (hread p hp).2.2.1)
    (exists_of_guard (Bool.and_eq_true_iff.mpr
      ⟨List.all_eq_true.mpr fun x hx ↦ h.xmss_verify x (mem_of_mem_sortDedup _ hx),
        List.all_eq_true.mpr fun x hx ↦ h.sphincs_verify x (mem_of_mem_sortDedup _ hx)⟩)
    ?_)))))))))))
  dsimp only
  rw [hm]
  exact ⟨_, rfl⟩

theorem publishedDaRoot_eq {children : List (AggregateClaims × AggregateProof)}
    {blobs : Option BlobMatrix} {wanted root : Option (Vector UInt8 32)}
    (h : publishedDaRoot children blobs (some wanted) = .ok root) : root = wanted := by
  unfold publishedDaRoot at h
  cases blobs with
  | some matrix =>
    dsimp only at h
    generalize some (bytesOfDigest matrix.commitment) = held at h
    split at h
    · cases h
    · rename_i hw
      cases h
      by_contra hne
      exact hw (decide_eq_true fun e ↦ hne e.symm)
  | none =>
    cases wanted with
    | none => cases h; rfl
    | some r =>
      dsimp only at h
      split at h
      · cases h; rfl
      · cases h

/-- **The node publishes exactly the requested claims**, where some are requested. -/
theorem assemble_only {children : List (AggregateClaims × AggregateProof)}
    {rawXmss : List (LeanXmss.PublicKey × HashSig.Message × LeanXmss.Signature)}
    {rawSphincs : List (Sphincs.PublicKey × HashSig.Message × Sphincs.Signature)}
    {blobs : Option BlobMatrix} {wanted : AggregateClaims} {logInvRate : Nat}
    {claims : AggregateClaims} {node : NodeStatement} {witness : NodeWitness}
    (h : assemble children rawXmss rawSphincs blobs (.only wanted) logInvRate =
      .ok (claims, node, witness)) : claims = wanted := by
  unfold assemble at h
  obtain ⟨-, h⟩ := ok_guard h
  obtain ⟨-, h⟩ := ok_guard h
  obtain ⟨daRoot, hda, h⟩ := ok_bind h
  obtain ⟨-, h⟩ := ok_guard h
  obtain ⟨hsorted, h⟩ := ok_guard h
  obtain ⟨-, h⟩ := ok_guard h
  obtain ⟨xmss, hx, h⟩ := ok_bind h
  obtain ⟨sphincs, hs, h⟩ := ok_bind h
  obtain ⟨-, h⟩ := ok_guard_not h
  iterate 3 obtain ⟨-, h⟩ := ok_guard h
  cases hm : children.mapM fun (claims, proof) ↦
      child (deployedIv Guest.guestProgram) claims proof with
  | none => simp only [hm] at h; cases h
  | some read =>
    simp only [hm] at h
    cases h
    have hs' := Bool.and_eq_true_iff.mp (show wanted.Sorted = true from hsorted)
    rw [published_eq hs'.1 hx, published_eq hs'.2 hs, publishedDaRoot_eq hda]

/-- **An honest request gives a node the completeness of the guest's prover covers**: of children
the aggregate verifier accepts, raw signatures that verify and blobs whose rows are codewords,
within the limits, `assemble` gives a node, it is a `GuestChoice.Valid`, and it publishes the
requested claims, where some are requested. -/
theorem honest_request {children : List (AggregateClaims × AggregateProof)}
    {rawXmss : List (LeanXmss.PublicKey × HashSig.Message × LeanXmss.Signature)}
    {rawSphincs : List (Sphincs.PublicKey × HashSig.Message × Sphincs.Signature)}
    {blobs : Option BlobMatrix} {output : OutputClaims} {logInvRate : Nat}
    (h : HonestRequest children rawXmss rawSphincs blobs output logInvRate)
    (hb : ∀ matrix ∈ blobs, matrix.IsCodewords) :
    ∃ claims node witness,
      assemble children rawXmss rawSphincs blobs output logInvRate = .ok (claims, node, witness) ∧
      (Guest.Completeness.GuestChoice.mk node witness logInvRate).Valid ∧
      ∀ wanted, output = .only wanted → claims = wanted := by
  obtain ⟨⟨claims, node, witness⟩, ha⟩ := assemble_accepts h
  exact ⟨claims, node, witness, ha, assemble_valid h.children_verify hb ha, fun wanted e ↦
    assemble_only (e ▸ ha)⟩

end
end LeanVM.Aggregate
