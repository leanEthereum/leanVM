module

public import NativeRustc.Sphincs.Spec

/-!
# `verify` is leanSPHINCS verification

On a signature whose bytes are the statement signature's (`randomizer`, FORS openings, each layer's
counter, chain values and path: the hypotheses of `verify_spec`), a layer of `verify`'s loop is the
statement's `layerRoot` (`layersFrom_cons`), the loop is the statement's three layers
(`layersFrom_three`), and `verify` is `verifyFieldsWithKeccak` (`verify_spec`).
-/

@[expose] public section

namespace NativeRustc.Sphincs

open _root_.Sphincs LeanVM.Protocol.KeccakHash NativeRustc.Keccak Native.Keccak

/-- What a parsed signature holds for layer `l`: the statement's counter, chain values and path, as
bytes. -/
def LayerHolds (sig : _root_.Sphincs.SignatureFields) (sigB : Signature) (l : Layer) : Prop :=
  (sigB.layers.getD l.val ⟨0, []⟩).counter.toNat = (sig.layers l).counter.toNat ∧
    (sigB.layers.getD l.val ⟨0, []⟩).wots = List.ofFn (fun i ↦ le18s ((sig.layers l).chainValues i)) ∧
    sigB.path l.val = List.ofFn (fun j ↦ le18s ((sig.layers l).authenticationPath j))

theorem layerHeight_le (l : Layer) : layerHeight l ≤ 10 := by
  unfold layerHeight; split <;> omega

/-- **A layer of `verify`'s loop** is the statement's `layerRoot`, then the rest of the loop. -/
theorem layersFrom_cons (seed : PublicParameter) (sig : _root_.Sphincs.SignatureFields) (sigB : Signature)
    {idx : UInt64} {index : Index} (h : idx.toNat = index.val) (l : Layer)
    (hl : LayerHolds sig sigB l) (rest : List Nat) (d : Digest) :
    layersFrom (le18s seed) idx sigB (l.val :: rest) (le18s d) =
      (Native.SphincsVerifier.layerRoot seed index sig l d).bind fun r ↦
        layersFrom (le18s seed) idx sigB rest (le18s r) := by
  obtain ⟨hc, hw, hp⟩ := hl
  have hl0 : (OtsKey.ofIndex l.val idx).layer = l.val := ofIndex_layer _ _
  have ht0 := ofIndex_tree l h
  have hf0 := ofIndex_leaf l h
  have hwl := wotsLeaf_eq seed l (treeOfIndex l index) (leafOfIndex l index)
    (key := OtsKey.ofIndex l.val idx) hl0 ht0 hf0 d hc (sig.layers l).chainValues
  rw [← hw] at hwl
  rw [layersFrom]
  unfold Native.SphincsVerifier.layerRoot
  revert hwl
  generalize wotsLeaf (le18s seed) (OtsKey.ofIndex l.val idx) (le18s d)
    (sigB.layers.getD l.val ⟨0, []⟩).counter (sigB.layers.getD l.val ⟨0, []⟩).wots = r
  generalize Id.run (Verification.otsLeaf (m := Id) LeanVM.Semantics.keccakF1600 seed l
    (treeOfIndex l index) (leafOfIndex l index) d (sig.layers l).counter
    (sig.layers l).chainValues) = s
  intro hwl
  cases r with
  | none =>
    cases s with
    | none => rfl
    | some _ => simp at hwl
  | some p =>
    obtain ⟨x, leaf⟩ := p
    cases s with
    | none => simp at hwl
    | some leafS =>
      simp only [Option.map_some, Option.some.injEq] at hwl
      subst hwl
      simp only [Option.bind_some, Option.map_some]
      rw [hp, treeFold_eq seed l (treeOfIndex l index) (leafOfIndex l index) (key := OtsKey.ofIndex l.val idx)
        hl0 ht0 hf0 (layerHeight_le l)]
      rfl

/-- **`verify`'s loop is the statement's three layers.** -/
theorem layersFrom_three (seed : PublicParameter) (sig : _root_.Sphincs.SignatureFields)
    (sigB : Signature) {idx : UInt64} {index : Index} (h : idx.toNat = index.val)
    (hL : ∀ l, LayerHolds sig sigB l) (d : Digest) :
    layersFrom (le18s seed) idx sigB [0, 1, 2] (le18s d) =
      (((Native.SphincsVerifier.layerRoot seed index sig 0 d).bind
        (Native.SphincsVerifier.layerRoot seed index sig 1)).bind
        (Native.SphincsVerifier.layerRoot seed index sig 2)).map le18s := by
  show layersFrom (le18s seed) idx sigB
    [(0 : Layer).val, (1 : Layer).val, (2 : Layer).val] (le18s d) = _
  rw [layersFrom_cons seed sig sigB h 0 (hL 0)]
  cases Native.SphincsVerifier.layerRoot seed index sig 0 d with
  | none => rfl
  | some r0 =>
    rw [Option.bind_some, Option.bind_some, layersFrom_cons seed sig sigB h 1 (hL 1)]
    cases Native.SphincsVerifier.layerRoot seed index sig 1 r0 with
    | none => rfl
    | some r1 =>
      rw [Option.bind_some, Option.bind_some, layersFrom_cons seed sig sigB h 2 (hL 2)]
      cases Native.SphincsVerifier.layerRoot seed index sig 2 r1 with
      | none => rfl
      | some r2 => rfl

/-- **`verify` is `verifyFieldsWithKeccak`** on the bytes of the key and the message and a
signature whose bytes are the statement signature's. -/
theorem verify_spec (pk : _root_.Sphincs.PublicKeyFields) (msg : HashSig.Message) (sig : _root_.Sphincs.SignatureFields)
    (sigB : Signature) (hR : sigB.randomizer = le18s sig.randomizer)
    (hF : sigB.fors = List.ofFn fun c ↦
      ⟨le18s (sig.forsOpening c).secret, List.ofFn fun z ↦ le18s ((sig.forsOpening c).path z)⟩)
    (hL : ∀ l, LayerHolds sig sigB l) :
    verify ⟨le18s pk.publicSeed, le18s pk.root⟩ msg.bytes.toList sigB =
      Native.SphincsVerifier.verifyFieldsWithKeccak pk msg sig := by
  rw [Native.SphincsVerifier.verifyFieldsWithKeccak_eq]
  have hi := digestFields_index pk sig.randomizer msg
  have hlv := digestFields_leaves pk sig.randomizer msg
  unfold verify messageDigest
  dsimp only
  rw [hR, hlv, hF, forsRecover_eq pk.publicSeed hi, layersFrom_three pk.publicSeed sig sigB hi hL]
  generalize (((Native.SphincsVerifier.layerRoot pk.publicSeed _ sig 0 _).bind
    (Native.SphincsVerifier.layerRoot pk.publicSeed _ sig 1)).bind
    (Native.SphincsVerifier.layerRoot pk.publicSeed _ sig 2)) = o
  cases o with
  | none => rfl
  | some r =>
    rw [Option.map_some]
    exact Bool.eq_iff_iff.mpr (by
      show (le18s r == le18s pk.root) = true ↔ decide (r = pk.root) = true
      rw [beq_iff_eq, decide_eq_true_iff, le18s_inj])

end NativeRustc.Sphincs
