module

public import X86Bridge.WitXMem
public import LeanVM.FvEntry.Node

/-!
# `lean_xmss_hints`' layers: the x86 model's digests and roots are `formal/`'s

Under `XRel` (the x86 model's reads are the decoded signer's fields): the bottom digest `dgB` is `formal/`'s
`message_digest` of the message (`dgB_eq`); the one-time leaf `leafB` is `otsLeaf`'s, which exists exactly when that
digest is a codeword (`otsLeaf_bot`); the bottom root `rootB` is `treeFold`'s over that leaf (`rootB_eq`); the top
digest `dgT` is `message_digest` of the root (`dgT_eq`). Hence `lean_xmss_hints` builds (`isCodeword` of both
digests) exactly when `formal/`'s `xmssHintsBuild` holds (`build_iff`).
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM.FvEntry LeanVM.Parameters HashSig.OverPermutation
open X86.Pilot.NewCall0XModel (ppB msgB sibA cvA rdA idxN dgB dgT rootB rootN leafB mdD chEnd nodeB thB thD addrT)
open X86.Pilot.WotsMessageDigest (layerHi addrMsg)
open X86.Pilot.WotsCodeword (isCodeword digit)

theorem foldl_congr' {α β : Type} {l : List α} {f g : β → α → β} (b : β)
    (h : ∀ x ∈ l, ∀ c, f c x = g c x) :
    l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons x t ih =>
    simp only [List.foldl_cons]
    rw [h x (by simp) b]
    exact ih _ (fun y hy => h y (by simp [hy]))

theorem isSome_map' {α β : Type} (f : α → β) (o : Option α) : (o.map f).isSome = o.isSome := by
  cases o <;> rfl

theorem keyB_val (i : LeanXmss.LeafIndex) : (LeanXmss.keyIndexOnLayer i LeanXmss.bottomLayer).val = i.val := by
  show i.val / 2 ^ (16 * 0) = i.val
  rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one]

theorem keyT_val (i : LeanXmss.LeafIndex) : (LeanXmss.keyIndexOnLayer i LeanXmss.topLayer).val = i.val >>> 16 := by
  show i.val / 2 ^ (16 * 1) = _
  rw [Nat.shiftRight_eq_div_pow]

section
variable {d : DataMem} {T : BitVec 64} {pk : HashSig.PublicKey} {msg : HashSig.Message} {σ : LeanXmss.Signature}
  (h : XRel d T pk msg σ)
include h

/-- The bottom layer's digest. -/
abbrev dBot (pk : HashSig.PublicKey) (msg : HashSig.Message) (σ : LeanXmss.Signature) : HashSig.Digest :=
  Id.run (LeanXmss.Verification.messageDigest (m := Id) LeanVM.Semantics.keccakF1600 pk.parameter LeanXmss.bottomLayer
    (LeanXmss.keyIndexOnLayer σ.leafIndex LeanXmss.bottomLayer) (HashSig.littleEndianBytes 32 msg)
    (σ.layers LeanXmss.bottomLayer).randomizer)

/-- The top layer's digest over the bottom root `root`. -/
abbrev dTop (pk : HashSig.PublicKey) (σ : LeanXmss.Signature) (root : HashSig.Digest) : HashSig.Digest :=
  Id.run (LeanXmss.Verification.messageDigest (m := Id) LeanVM.Semantics.keccakF1600 pk.parameter LeanXmss.topLayer
    (LeanXmss.keyIndexOnLayer σ.leafIndex LeanXmss.topLayer) (HashSig.littleEndianBytes 16 root)
    (σ.layers LeanXmss.topLayer).randomizer)

theorem dgB_eq : dgB d T = dBot pk msg σ := by
  rw [dBot, messageDigest_eq]
  unfold dgB mdD
  rw [h.pp, h.msg, h.idx, h.rd 0 (by omega), keyB_val]
  rfl

theorem dgT_eq (root : HashSig.Digest) (hr : rootB d T = HashSig.littleEndianBytes 16 root) :
    dgT d T = dTop pk σ root := by
  rw [dTop, messageDigest_eq]
  unfold dgT mdD
  rw [hr, h.pp, h.rd 1 (by omega), h.idx, keyT_val]
  rfl

/-- `leafB` over the decoded fields: `otsLeaf_bytes`' right side. -/
theorem leafB_eq {l : ℕ} (hl : l < 2) (e : ℕ) (x : BitVec 128) :
    leafB d T l e x = thB (HashSig.littleEndianBytes 16 pk.parameter ++ addrT 2 (layerHi (BitVec.ofNat 64 l))
      (BitVec.ofNat 64 e) ++ (List.range 58).flatMap fun i =>
        (List.range' (digit x i) (3 - digit x i)).foldl
          (fun v f => chStepB (HashSig.littleEndianBytes 16 pk.parameter) l e i f v)
          (cvB (σ.layers ⟨l, hl⟩).chainValues i)) := by
  unfold leafB chEnd
  simp only [chStep_eq, h.pp]
  congr 2
  refine X86Bridge.Wire.flatMap_congr fun i hi => ?_
  have hi' := List.mem_range.mp hi
  rw [h.cv l i hl hi']
  simp only [cvB, show i < LeanXmss.chainCount from hi', ↓reduceDIte]

/-- **The bottom one-time leaf**: `otsLeaf`'s, as bytes, is `leafB`, and exists exactly when `dgB` is a codeword. -/
theorem otsLeaf_bot :
    (Id.run (LeanXmss.Verification.otsLeaf (m := Id) LeanVM.Semantics.keccakF1600 pk.parameter LeanXmss.bottomLayer
        (LeanXmss.keyIndexOnLayer σ.leafIndex LeanXmss.bottomLayer) (HashSig.littleEndianBytes 32 msg)
        (σ.layers LeanXmss.bottomLayer).randomizer (σ.layers LeanXmss.bottomLayer).chainValues)).map
        (HashSig.littleEndianBytes 16) =
      if isCodeword (dgB d T) then some (leafB d T 0 σ.leafIndex.val (dgB d T)) else none := by
  have e := leafB_eq h (l := 0) (by omega) σ.leafIndex.val (dBot pk msg σ)
  rw [otsLeaf_bytes, dgB_eq h, e, ← keyB_val σ.leafIndex]
  rfl

/-- The top one-time leaf exists exactly when `dgT` is a codeword. -/
theorem otsLeaf_top (root : HashSig.Digest) (hr : rootB d T = HashSig.littleEndianBytes 16 root) :
    (Id.run (LeanXmss.Verification.otsLeaf (m := Id) LeanVM.Semantics.keccakF1600 pk.parameter LeanXmss.topLayer
        (LeanXmss.keyIndexOnLayer σ.leafIndex LeanXmss.topLayer) (HashSig.littleEndianBytes 16 root)
        (σ.layers LeanXmss.topLayer).randomizer (σ.layers LeanXmss.topLayer).chainValues)).isSome =
      isCodeword (dgT d T) := by
  have e := otsLeaf_bytes pk.parameter LeanXmss.topLayer (LeanXmss.keyIndexOnLayer σ.leafIndex LeanXmss.topLayer)
    (HashSig.littleEndianBytes 16 root) (σ.layers LeanXmss.topLayer).randomizer
    (σ.layers LeanXmss.topLayer).chainValues
  refine ((isSome_map' _ _).symm.trans (congrArg Option.isSome e)).trans ?_
  rw [dgT_eq h root hr, dTop]
  dsimp only
  split <;> simp_all

/-- **The bottom root**: `treeFold` over a leaf whose bytes are `leafB`'s, as bytes, is `rootB`. -/
theorem rootB_eq (leaf : HashSig.Digest)
    (hl : HashSig.littleEndianBytes 16 leaf = leafB d T 0 σ.leafIndex.val (dgB d T)) :
    rootB d T = HashSig.littleEndianBytes 16 (Id.run (LeanXmss.Verification.treeFold (m := Id)
      LeanVM.Semantics.keccakF1600 pk.parameter LeanXmss.bottomLayer
      (LeanXmss.keyIndexOnLayer σ.leafIndex LeanXmss.bottomLayer) (σ.layers LeanXmss.bottomLayer).authenticationPath
      LeanXmss.layerHeight leaf)) := by
  rw [treeFold_bytes _ _ _ _ (Nat.le_refl _), hl, keyB_val]
  unfold rootB rootN
  rw [h.idx]
  refine foldl_congr' (l := List.range 16) _ fun lv hlv cur => ?_
  have hlv' : lv < 16 := List.mem_range.mp hlv
  rw [nodeB_eq]
  unfold nodeBB
  rw [h.pp, Nat.add_sub_cancel]
  simp only [h.sib 0 lv (by omega) hlv', sibB, show lv < LeanXmss.layerHeight from hlv', ↓reduceDIte]
  rfl

end

end X86Bridge.Wit

end
