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

/-- Injectivity of a structure's encoding, the block of tag `0` of its fields' encodings. -/
macro "fields_inj" : tactic => `(tactic| (
  intro x y h; cases x; cases y; injection h with _ h
  simp only [Array.mk.injEq, List.cons.injEq, and_true, encode_inj] at h
  simp_all))

instance : EncodeInj UInt64 := ⟨fun a b h ↦ by simpa [encode, UInt64.toNat_inj] using h⟩
instance : EncodeInj ℕ := ⟨fun a b h ↦ by simpa [encode] using h⟩
instance {n : ℕ} : EncodeInj (Fin n) := ⟨fun a b h ↦ by simpa [encode, Fin.val_inj] using h⟩
instance {w : ℕ} : EncodeInj (BitVec w) :=
  ⟨fun a b h ↦ by simpa [encode, BitVec.toNat_inj] using h⟩
instance : EncodeInj Bool :=
  ⟨fun a b h ↦ by cases a <;> cases b <;> simp_all [encode, Value.ofBool]⟩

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

instance {α β : Type} [Encode α] [EncodeInj α] [Encode β] [EncodeInj β] : EncodeInj (α × β) :=
  ⟨by fields_inj⟩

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

instance : EncodeInj HashSig.PublicKey := ⟨by fields_inj⟩

instance : EncodeInj Sphincs.PublicKey := ⟨by fields_inj⟩

instance : EncodeInj LeanXmss.LayerSignature := ⟨by fields_inj⟩

instance : EncodeInj LeanXmss.Signature := ⟨by fields_inj⟩

instance : EncodeInj Sphincs.ForsTreeOpening := ⟨by fields_inj⟩

instance (layer : Sphincs.Layer) : EncodeInj (Sphincs.LayerSignature layer) := ⟨by fields_inj⟩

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

instance : EncodeInj BytecodeClaim := ⟨by fields_inj⟩

instance : EncodeInj Da.MatrixWitness := ⟨by fields_inj⟩

instance : EncodeInj DaClaim := ⟨by fields_inj⟩

instance : EncodeInj NodeClaims := ⟨by fields_inj⟩

instance : EncodeInj NodeStatement := ⟨by fields_inj⟩

instance : EncodeInj Opening := ⟨by fields_inj⟩

instance : EncodeInj Proof := ⟨by fields_inj⟩

instance : EncodeInj Child := ⟨by fields_inj⟩

instance : EncodeInj BatchingHints := ⟨by fields_inj⟩

instance : EncodeInj NodeWitness := ⟨by fields_inj⟩

instance : EncodeInj Decoding := ⟨by fields_inj⟩

/-- **The guest decoder's output determines the decoding.** -/
theorem encode_decoding_injective : Function.Injective (encode : Decoding → Value) :=
  EncodeInj.inj

end

end LeanVM.Machine
