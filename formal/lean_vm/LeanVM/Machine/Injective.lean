module

public import Statement.LeanVmGuest
public import LeanVM.Parameters.Field

/-!
# The statement's encoding is injective

`EncodeInj α`: distinct values of `α` have distinct encodings. Instances down to a decoding
(`encode_decoding_injective`): the guest decoder's output determines the decoding it encodes.
-/

namespace LeanVM.Machine

open LeanVM.Parameters LeanVM.Semantics Common LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

public section

/-- Distinct values have distinct encodings. -/
class EncodeInj (α : Type) [Encode α] : Prop where
  /-- The encoding is injective. -/
  inj : Function.Injective (encode : α → Value)

@[simp] theorem encode_inj {α : Type} [Encode α] [EncodeInj α] {a b : α} :
    encode a = encode b ↔ a = b := EncodeInj.inj.eq_iff

theorem ofList_inj : ∀ {l l' : List Value}, Value.ofList l = Value.ofList l' → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [Value.ofList] at h
  | x :: xs, y :: ys, h => by
    simp only [Value.ofList, Value.block.injEq, true_and, Array.mk.injEq, List.cons.injEq,
      and_true] at h
    rw [h.1, ofList_inj h.2]

instance : EncodeInj UInt64 := ⟨fun a b h ↦ by simpa [encode, UInt64.toNat_inj] using h⟩
instance : EncodeInj ℕ := ⟨fun a b h ↦ by simpa [encode] using h⟩
instance {n : ℕ} : EncodeInj (Fin n) := ⟨fun a b h ↦ by simpa [encode, Fin.val_inj] using h⟩
instance {w : ℕ} : EncodeInj (BitVec w) := ⟨fun a b h ↦ by simpa [encode, BitVec.toNat_inj] using h⟩
instance : EncodeInj Bool := ⟨fun a b h ↦ by cases a <;> cases b <;> simp_all [encode, Value.ofBool]⟩

theorem K_lane_inj {a b : K} (h : a.lane = b.lane) : a = b := by
  rw [show a = K.ofLane a.lane from rfl, show b = K.ofLane b.lane from rfl, h]

instance : EncodeInj K := ⟨fun a b h ↦ K_lane_inj (by simpa [encode, UInt64.toNat_inj] using h)⟩

instance : EncodeInj E where
  inj x y h := by
    have h' : Value.block 0 #[encode (x.limb 0), encode (x.limb 1)] =
      Value.block 0 #[encode (y.limb 0), encode (y.limb 1)] := h
    simp only [Value.block.injEq, true_and, Array.mk.injEq, List.cons.injEq, and_true,
      encode_inj] at h'
    rw [← ofLimbs_limb x, ← ofLimbs_limb y, h'.1, h'.2]

instance {α : Type} [Encode α] [EncodeInj α] : EncodeInj (List α) where
  inj _ _ h := (List.map_injective_iff.2 EncodeInj.inj) (ofList_inj h)

instance {α β : Type} [Encode α] [EncodeInj α] [Encode β] [EncodeInj β] : EncodeInj (α × β) where
  inj p q h := by
    have h' : Value.block 0 #[encode p.1, encode p.2] = Value.block 0 #[encode q.1, encode q.2] := h
    simp only [Value.block.injEq, true_and, Array.mk.injEq, List.cons.injEq, and_true,
      encode_inj] at h'
    exact Prod.ext h'.1 h'.2

instance {α : Type} [Encode α] [EncodeInj α] : EncodeInj (Option α) where
  inj a b h := by
    cases a <;> cases b <;> simp_all [encode]

instance {α : Type} [Encode α] [EncodeInj α] {n : ℕ} : EncodeInj (Vector α n) where
  inj v w h := by
    have h' : Value.block 0 (v.toArray.map encode) = Value.block 0 (w.toArray.map encode) := h
    simp only [Value.block.injEq, true_and] at h'
    have := congrArg Array.toList h'
    simp only [Array.toList_map] at this
    exact Vector.toArray_inj.1 (Array.ext' ((List.map_injective_iff.2 EncodeInj.inj) this))

instance {α : Type} [Encode α] [EncodeInj α] {n : ℕ} : EncodeInj (Fin n → α) where
  inj f g h := by
    have h' : Value.block 0 (Array.ofFn fun i ↦ encode (f i)) =
      Value.block 0 (Array.ofFn fun i ↦ encode (g i)) := h
    simp only [Value.block.injEq, true_and] at h'
    have := congrArg Array.toList h'
    rw [Array.toList_ofFn, Array.toList_ofFn, List.ofFn_inj] at this
    funext i
    exact EncodeInj.inj (congrFun this i)

instance : EncodeInj HashSig.PublicKey where
  inj x y h := by
    have h' : Value.block 0 #[encode x.root, encode x.parameter] = Value.block 0 #[encode y.root, encode y.parameter] := h
    simp only [Value.block.injEq, true_and, Array.mk.injEq, List.cons.injEq, and_true,
      encode_inj] at h'
    cases x; cases y; simp_all

instance : EncodeInj Sphincs.PublicKey where
  inj x y h := by
    have h' : Value.block 0 #[encode x.publicSeed, encode x.root] = Value.block 0 #[encode y.publicSeed, encode y.root] := h
    simp only [Value.block.injEq, true_and, Array.mk.injEq, List.cons.injEq, and_true,
      encode_inj] at h'
    cases x; cases y; simp_all

instance : EncodeInj LeanXmss.LayerSignature where
  inj x y h := by
    have h' : Value.block 0 #[encode x.randomizer, encode x.chainValues, encode x.authenticationPath] = Value.block 0 #[encode y.randomizer, encode y.chainValues, encode y.authenticationPath] := h
    simp only [Value.block.injEq, true_and, Array.mk.injEq, List.cons.injEq, and_true,
      encode_inj] at h'
    cases x; cases y; simp_all

instance : EncodeInj LeanXmss.Signature where
  inj x y h := by
    have h' : Value.block 0 #[encode x.leafIndex, encode x.layers] = Value.block 0 #[encode y.leafIndex, encode y.layers] := h
    simp only [Value.block.injEq, true_and, Array.mk.injEq, List.cons.injEq, and_true,
      encode_inj] at h'
    cases x; cases y; simp_all

instance : EncodeInj Sphincs.ForsTreeOpening where
  inj x y h := by
    have h' : Value.block 0 #[encode x.secret, encode x.path] = Value.block 0 #[encode y.secret, encode y.path] := h
    simp only [Value.block.injEq, true_and, Array.mk.injEq, List.cons.injEq, and_true,
      encode_inj] at h'
    cases x; cases y; simp_all

instance (layer : Sphincs.Layer) : EncodeInj (Sphincs.LayerSignature layer) where
  inj x y h := by
    have h' : Value.block 0 #[encode x.counter, encode x.chainValues, encode x.authenticationPath] = Value.block 0 #[encode y.counter, encode y.chainValues, encode y.authenticationPath] := h
    simp only [Value.block.injEq, true_and, Array.mk.injEq, List.cons.injEq, and_true,
      encode_inj] at h'
    cases x; cases y; simp_all

instance : EncodeInj Sphincs.Signature where
  inj x y h := by
    have h' : Value.block 0 #[encode x.randomizer, encode x.forsOpening,
        .block 0 (Array.ofFn fun layer ↦ encode (x.layers layer))] =
      Value.block 0 #[encode y.randomizer, encode y.forsOpening,
        .block 0 (Array.ofFn fun layer ↦ encode (y.layers layer))] := h
    simp only [Value.block.injEq, true_and, Array.mk.injEq, List.cons.injEq, and_true,
      encode_inj] at h'
    obtain ⟨h1, h2, h3⟩ := h'
    have h3' := congrArg Array.toList h3
    rw [Array.toList_ofFn, Array.toList_ofFn, List.ofFn_inj] at h3'
    cases x; cases y
    simp only [Sphincs.Signature.mk.injEq] at h1 h2 h3' ⊢
    exact ⟨h1, h2, funext fun layer ↦ EncodeInj.inj (congrFun h3' layer)⟩

instance : EncodeInj BytecodeClaim where
  inj x y h := by
    have h' : Value.block 0 #[encode x.bytecodePoint, encode x.bytecodeValue] = Value.block 0 #[encode y.bytecodePoint, encode y.bytecodeValue] := h
    simp only [Value.block.injEq, true_and, Array.mk.injEq, List.cons.injEq, and_true,
      encode_inj] at h'
    cases x; cases y; simp_all

instance : EncodeInj Da.MatrixWitness where
  inj x y h := by
    have h' : Value.block 0 #[encode x.rows] = Value.block 0 #[encode y.rows] := h
    simp only [Value.block.injEq, true_and, Array.mk.injEq, List.cons.injEq, and_true,
      encode_inj] at h'
    cases x; cases y; simp_all

instance : EncodeInj DaClaim where
  inj x y h := by
    have h' : Value.block 0 #[encode x.daRoot, encode x.membershipChallenge] = Value.block 0 #[encode y.daRoot, encode y.membershipChallenge] := h
    simp only [Value.block.injEq, true_and, Array.mk.injEq, List.cons.injEq, and_true,
      encode_inj] at h'
    cases x; cases y; simp_all

instance : EncodeInj NodeClaims where
  inj x y h := by
    have h' : Value.block 0 #[encode x.xmss, encode x.sphincs, encode x.daDigest] = Value.block 0 #[encode y.xmss, encode y.sphincs, encode y.daDigest] := h
    simp only [Value.block.injEq, true_and, Array.mk.injEq, List.cons.injEq, and_true,
      encode_inj] at h'
    cases x; cases y; simp_all

instance : EncodeInj NodeStatement where
  inj x y h := by
    have h' : Value.block 0 #[encode x.claims, encode x.deferredClaim] = Value.block 0 #[encode y.claims, encode y.deferredClaim] := h
    simp only [Value.block.injEq, true_and, Array.mk.injEq, List.cons.injEq, and_true,
      encode_inj] at h'
    cases x; cases y; simp_all

instance : EncodeInj Opening where
  inj x y h := by
    have h' : Value.block 0 #[encode x.leafIndex, encode x.leaf, encode x.path] = Value.block 0 #[encode y.leafIndex, encode y.leaf, encode y.path] := h
    simp only [Value.block.injEq, true_and, Array.mk.injEq, List.cons.injEq, and_true,
      encode_inj] at h'
    cases x; cases y; simp_all

instance : EncodeInj Proof where
  inj x y h := by
    have h' : Value.block 0 #[encode x.stream, encode x.openings] = Value.block 0 #[encode y.stream, encode y.openings] := h
    simp only [Value.block.injEq, true_and, Array.mk.injEq, List.cons.injEq, and_true,
      encode_inj] at h'
    cases x; cases y; simp_all

instance : EncodeInj Child where
  inj x y h := by
    have h' : Value.block 0 #[encode x.statement, encode x.freshClaim, encode x.proof] = Value.block 0 #[encode y.statement, encode y.freshClaim, encode y.proof] := h
    simp only [Value.block.injEq, true_and, Array.mk.injEq, List.cons.injEq, and_true,
      encode_inj] at h'
    cases x; cases y; simp_all

instance : EncodeInj BatchingHints where
  inj x y h := by
    have h' : Value.block 0 #[encode x.lambdaGrindNonce, encode x.sumcheckMessages, encode x.finalBytecodeValue] = Value.block 0 #[encode y.lambdaGrindNonce, encode y.sumcheckMessages, encode y.finalBytecodeValue] := h
    simp only [Value.block.injEq, true_and, Array.mk.injEq, List.cons.injEq, and_true,
      encode_inj] at h'
    cases x; cases y; simp_all

instance : EncodeInj NodeWitness where
  inj x y h := by
    have h' : Value.block 0 #[encode x.children, encode x.xmssSignatures, encode x.sphincsSignatures, encode x.daMatrix, encode x.batchingHints] = Value.block 0 #[encode y.children, encode y.xmssSignatures, encode y.sphincsSignatures, encode y.daMatrix, encode y.batchingHints] := h
    simp only [Value.block.injEq, true_and, Array.mk.injEq, List.cons.injEq, and_true,
      encode_inj] at h'
    cases x; cases y; simp_all

instance : EncodeInj Decoding where
  inj x y h := by
    have h' : Value.block 0 #[encode x.seed, encode x.statement, encode x.witness] = Value.block 0 #[encode y.seed, encode y.statement, encode y.witness] := h
    simp only [Value.block.injEq, true_and, Array.mk.injEq, List.cons.injEq, and_true,
      encode_inj] at h'
    cases x; cases y; simp_all

/-- **The guest decoder's output determines the decoding.** -/
theorem encode_decoding_injective : Function.Injective (encode : Decoding → Value) :=
  EncodeInj.inj

end

end LeanVM.Machine
