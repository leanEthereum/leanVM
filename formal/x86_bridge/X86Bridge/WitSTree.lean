module

public import X86Bridge.WitSDigest

/-!
# leanSPHINCS's FORS, chains, leaves and paths: the x86 model's folds are `formal/`'s

Under `SRel`, over Keccak-f[1600] in `Id`: a FORS leaf, a FORS tree's climb and the FORS key (`fleaf_eq`, `fcur_eq`,
`fkey_eq`); a layer's encoding digest (`encD_eq`), its codeword test (`dsum_iff`), its one-time leaf (`wleaf_eq`) and
its tree's climb (`tcur_eq`) are `formal/`'s, as bytes. `foldPath_bytes` is the path fold of both.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM.FvEntry HashSig HashSig.OverPermutation
open X86.Pilot.NewCall0SModel (thS adrs seedB tr0 lf0 fnode fleaf fkids fcur fkey hL sL trL lfL encD dgt dsum chainS
  wleaf tnode tkids tcur secA fpA pnA wA leafS idxS ctrN be32)

/-! ## Generic -/

/-- **A path fold whose every node is a byte-level step `g`** is `g`'s fold over the levels. -/
theorem foldPath_bytes (node : ℕ → ℕ → HashSig.HashInput → Id HashSig.Digest) (leaf : ℕ) (path : ℕ → HashSig.Digest)
    (g : ℕ → List UInt8 → List UInt8) (N : ℕ)
    (hg : ∀ l, l < N → ∀ cur : HashSig.Digest, littleEndianBytes 16 (Id.run (node l (leaf / 2 ^ (l + 1))
      (if leaf.testBit l then nodePayload (path l) cur else nodePayload cur (path l))) : HashSig.Digest) =
        g l (littleEndianBytes 16 cur)) :
    ∀ n, n ≤ N → ∀ v : HashSig.Digest, littleEndianBytes 16 (Id.run (foldPath node leaf path n v) : HashSig.Digest) =
      (List.range n).foldl (fun c l => g l c) (littleEndianBytes 16 v)
  | 0, _, _ => rfl
  | n + 1, hn, v => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← foldPath_bytes node leaf path g N hg n (by omega) v]
    exact hg n (by omega) (Id.run (foldPath node leaf path n v))

theorem digestsPayload_rangeN (n : ℕ) (E : ℕ → HashSig.Digest) :
    digestsPayload (fun c : Fin n => E c.val) = (List.range n).flatMap fun i => littleEndianBytes 16 (E i) := by
  have h : List.ofFn (fun c : Fin n => E c.val) = (List.range n).map E :=
    List.ext_getElem (by rw [List.length_ofFn, List.length_map, List.length_range]) fun i _ _ => by simp
  rw [digestsPayload, h]
  exact List.flatMap_map ..

theorem foldl_sum (f : ℕ → ℕ) :
    ∀ n, (List.range n).foldl (fun a i => a + f i) 0 = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, foldl_sum f n, Finset.sum_range_succ]

theorem tweak_bytes (P : HashSig.PublicParameter) (dom : Sphincs.HashDomain) (payload : List UInt8) :
    littleEndianBytes 16 (Id.run (Sphincs.Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 P dom
      payload) : HashSig.Digest) = thS (littleEndianBytes 16 P) (Sphincs.hashDomainFields dom).toBytes payload :=
  addressedHash_bytes _ _ _

theorem ctr_be (c : BitVec 32) : Sphincs.bigEndianBytes 4 c = be32 c.toNat := by
  have e : BitVec.ofNat 32 c.toNat = c := by simp
  calc Sphincs.bigEndianBytes 4 c = Sphincs.bigEndianBytes 4 (BitVec.ofNat 32 c.toNat) := by rw [e]
    _ = be32 c.toNat := be32_eq _

theorem testBit_ite {α : Type} (x z : ℕ) (a b : α) :
    (if x.testBit z then a else b) = if x / 2 ^ z % 2 = 0 then b else a := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hb : x / 2 ^ z % 2 = 0
  · simp [hb]
  · simp [show x / 2 ^ z % 2 = 1 by omega]

/-! ## The index's keys -/

section
variable {d : DataMem} {T : BitVec 64} {index : Sphincs.Index} (hidx : idxS d T = index.val)
include hidx

theorem tr0_eq : tr0 d T = (Sphincs.treeOfIndex 0 index).val := by
  unfold tr0
  rw [hidx]
  rfl

theorem lf0_eq : lf0 d T = (Sphincs.leafOfIndex 0 index).val := by
  simp [lf0, Sphincs.leafOfIndex, Sphincs.bitsBelowLayer, Sphincs.layerHeight, hidx]

theorem trL_eq {l : ℕ} (hl : l < 3) : trL d T l = (Sphincs.treeOfIndex ⟨l, hl⟩ index).val := by
  unfold trL
  rw [hidx, div_div_pow]
  rfl

theorem lfL_eq {l : ℕ} (hl : l < 3) : lfL d T l = (Sphincs.leafOfIndex ⟨l, hl⟩ index).val := by
  unfold lfL
  rw [hidx]
  rfl

end

/-! ## FORS -/

section
variable {d : DataMem} {T : BitVec 64} {pk : Sphincs.PublicKey} {msg : HashSig.Message} {σ : Sphincs.Signature}
  (h : SRel d T pk msg σ) {index : Sphincs.Index} (hidx : idxS d T = index.val)
include h hidx

/-- **A FORS leaf**: `forsLeafHash` of the secret. -/
theorem fleaf_eq {c : ℕ} (hc : c < 24) (leaf : Sphincs.ForsLeafIndex) (hleaf : leafS d T c = leaf.val) :
    fleaf d T c = littleEndianBytes 16 (Id.run (Sphincs.Verification.forsLeafHash (m := Id)
      LeanVM.Semantics.keccakF1600 pk.publicSeed index ⟨c, hc⟩ leaf (σ.forsOpening ⟨c, hc⟩).secret) :
        HashSig.Digest) := by
  rw [Sphincs.Verification.forsLeafHash, tweak_bytes]
  simp only [Sphincs.hashDomainFields, toBytes_makeAddress]
  unfold fleaf fnode
  rw [h.seed, h.sec c hc, tr0_eq hidx, lf0_eq hidx, hleaf]
  rfl

/-- One FORS node over the current node `cur`. -/
theorem fnode_step {c : ℕ} (hc : c < 24) (leaf : Sphincs.ForsLeafIndex) (hleaf : leafS d T c = leaf.val)
    (z : ℕ) (hz : z < 10) (cur : HashSig.Digest) :
    littleEndianBytes 16 (Id.run (Sphincs.Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600
      pk.publicSeed (.forsNode index ⟨c, hc⟩ (z + 1) (leaf.val / 2 ^ (z + 1)))
      (if leaf.val.testBit z then nodePayload (fpath (σ.forsOpening ⟨c, hc⟩) z) cur
        else nodePayload cur (fpath (σ.forsOpening ⟨c, hc⟩) z))) : HashSig.Digest) =
      fnode d T c (z + 1) (leafS d T c / 2 ^ (z + 1))
        ((fkids d T c (littleEndianBytes 16 cur) z).1 ++ (fkids d T c (littleEndianBytes 16 cur) z).2) := by
  rw [tweak_bytes]
  simp only [Sphincs.hashDomainFields, toBytes_makeAddress]
  unfold fnode fkids
  rw [h.seed, tr0_eq hidx, lf0_eq hidx, hleaf, h.fp c z hc hz, testBit_ite]
  by_cases hb : leaf.val / 2 ^ z % 2 = 0
  · simp only [hb, ↓reduceIte]
    rfl
  · simp only [hb, ↓reduceIte]
    rfl

/-- **A FORS tree's climb** over `n` levels. -/
theorem fcur_eq {c : ℕ} (hc : c < 24) (leaf : Sphincs.ForsLeafIndex) (hleaf : leafS d T c = leaf.val)
    (n : ℕ) (hn : n ≤ 10) :
    fcur d T c n = littleEndianBytes 16 (Id.run (foldPath (m := Id)
      (fun level node => Sphincs.Verification.tweakableHash LeanVM.Semantics.keccakF1600 pk.publicSeed
        (.forsNode index ⟨c, hc⟩ (level + 1) node))
      leaf.val (fpath (σ.forsOpening ⟨c, hc⟩)) n
      (Id.run (Sphincs.Verification.forsLeafHash (m := Id) LeanVM.Semantics.keccakF1600 pk.publicSeed index ⟨c, hc⟩
        leaf (σ.forsOpening ⟨c, hc⟩).secret))) : HashSig.Digest) := by
  rw [foldPath_bytes (fun level node => Sphincs.Verification.tweakableHash LeanVM.Semantics.keccakF1600
      pk.publicSeed (.forsNode index ⟨c, hc⟩ (level + 1) node)) leaf.val (fpath (σ.forsOpening ⟨c, hc⟩))
      (fun z cur => fnode d T c (z + 1) (leafS d T c / 2 ^ (z + 1))
      ((fkids d T c cur z).1 ++ (fkids d T c cur z).2)) 10 (fun z hz cur => fnode_step h hidx hc leaf hleaf z hz cur)
      n hn, ← fleaf_eq h hidx hc leaf hleaf]
  rfl

/-- **The FORS key**: `forsRecover` at the leaves. -/
theorem fkey_eq (leaves : Sphincs.ForsTreeIndex → Sphincs.ForsLeafIndex)
    (hleaves : ∀ c (hc : c < 24), leafS d T c = (leaves ⟨c, hc⟩).val) :
    fkey d T = littleEndianBytes 16 (Id.run (Sphincs.Verification.forsRecover (m := Id) LeanVM.Semantics.keccakF1600
      pk.publicSeed index leaves σ.forsOpening) : HashSig.Digest) := by
  let R : ℕ → HashSig.Digest := fun c => if hc : c < 24 then Id.run (Sphincs.Verification.forsTreeRecover (m := Id)
    LeanVM.Semantics.keccakF1600 pk.publicSeed index ⟨c, hc⟩ (leaves ⟨c, hc⟩) (σ.forsOpening ⟨c, hc⟩)) else 0
  have e : littleEndianBytes 16 (Id.run (Sphincs.Verification.forsRecover (m := Id) LeanVM.Semantics.keccakF1600
      pk.publicSeed index leaves σ.forsOpening) : HashSig.Digest) =
      littleEndianBytes 16 (Id.run (Sphincs.Verification.forsPublicKey (m := Id) LeanVM.Semantics.keccakF1600
        pk.publicSeed index (fun t : Sphincs.ForsTreeIndex => R t.val)) : HashSig.Digest) := by
    refine congrArg (littleEndianBytes 16) ?_
    have hR : (fun t : Sphincs.ForsTreeIndex => Id.run (Sphincs.Verification.forsTreeRecover (m := Id)
        LeanVM.Semantics.keccakF1600 pk.publicSeed index t (leaves t) (σ.forsOpening t))) = fun t => R t.val :=
      funext fun t => by simp only [R, show t.val < 24 from t.isLt, ↓reduceDIte]
    unfold Sphincs.Verification.forsRecover
    simp only [Id.run_bind, sequenceFin_id, hR]
    rfl
  rw [e]
  unfold Sphincs.Verification.forsPublicKey
  rw [tweak_bytes, digestsPayload_rangeN]
  simp only [Sphincs.hashDomainFields, toBytes_makeAddress]
  unfold fkey
  rw [h.seed, tr0_eq hidx, lf0_eq hidx]
  refine congrArg (thS (littleEndianBytes 16 pk.publicSeed) (adrs 0 (Sphincs.treeOfIndex 0 index).val 4
    (Sphincs.leafOfIndex 0 index).val 0 0)) (X86Bridge.Wire.flatMap_congr fun c hc => ?_)
  have hc' := List.mem_range.mp hc
  rw [fcur_eq h hidx hc' (leaves ⟨c, hc'⟩) (hleaves c hc') 10 (by omega)]
  simp only [R, hc', ↓reduceDIte]
  rfl

end

/-! ## The layers -/

/-- **The target-sum test**: the x86 model's digit sum of a digest's bytes is `128` exactly when its `base_2b` digits
are a codeword. -/
theorem dsum_iff (D : HashSig.Digest) :
    dsum (littleEndianBytes 16 D) = 128 ↔ Sphincs.TargetSum.Valid (Sphincs.TargetSum.base2bDigits D) := by
  have e : Sphincs.TargetSum.sum (Sphincs.TargetSum.base2bDigits D) = dsum (littleEndianBytes 16 D) := by
    unfold Sphincs.TargetSum.sum dsum
    rw [foldl_sum]
    simp only [base2b_dgt]
    exact Fin.sum_univ_eq_sum_range (fun i => dgt (littleEndianBytes 16 D) i) 64
  unfold Sphincs.TargetSum.Valid
  rw [e]
  rfl

/-- Layer `l`'s encoding digest of the message `S`. -/
abbrev encDig (pk : Sphincs.PublicKey) (σ : Sphincs.Signature) (index : Sphincs.Index) {l : ℕ} (hl : l < 3)
    (S : HashSig.Digest) : HashSig.Digest :=
  Id.run (Sphincs.Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 pk.publicSeed
    (.encoding ⟨l, hl⟩ (Sphincs.treeOfIndex ⟨l, hl⟩ index) (Sphincs.leafOfIndex ⟨l, hl⟩ index))
    (littleEndianBytes 16 S ++ Sphincs.bigEndianBytes 4 (σ.layers ⟨l, hl⟩).counter))

section
variable {d : DataMem} {T : BitVec 64} {pk : Sphincs.PublicKey} {msg : HashSig.Message} {σ : Sphincs.Signature}
  (h : SRel d T pk msg σ) {index : Sphincs.Index} (hidx : idxS d T = index.val) {l : ℕ} (hl : l < 3)
include h hidx

/-- **`Enc`'s digest** of the message `S`. -/
theorem encD_eq (S : HashSig.Digest) :
    encD d T l (littleEndianBytes 16 S) = littleEndianBytes 16 (encDig pk σ index hl S) := by
  unfold encDig
  rw [tweak_bytes]
  simp only [Sphincs.hashDomainFields, toBytes_makeAddress]
  unfold encD
  rw [h.seed, h.ctr l hl, trL_eq hidx hl, lfL_eq hidx hl]
  exact congrArg (fun x => thS (littleEndianBytes 16 pk.publicSeed) (adrs l (Sphincs.treeOfIndex ⟨l, hl⟩ index).val 7
    (Sphincs.leafOfIndex ⟨l, hl⟩ index).val 0 0) (littleEndianBytes 16 S ++ x)) (ctr_be _).symm

/-- **A chain's end** from digit `x`. -/
theorem chainS_eq {i : ℕ} (hi : i < 64) (x : WinternitzDigit) :
    chainS d T l i x.val = littleEndianBytes 16 (Id.run (Sphincs.Verification.recoverChain (m := Id)
      LeanVM.Semantics.keccakF1600 pk.publicSeed ⟨l, hl⟩ (Sphincs.treeOfIndex ⟨l, hl⟩ index)
      (Sphincs.leafOfIndex ⟨l, hl⟩ index) ⟨i, hi⟩ x ((σ.layers ⟨l, hl⟩).chainValues ⟨i, hi⟩)) : HashSig.Digest) := by
  have hx : x.val < 4 := x.isLt
  unfold chainS
  rw [h.w l i hl hi, h.seed, trL_eq hidx hl, lfL_eq hidx hl]
  symm
  unfold Sphincs.Verification.recoverChain Sphincs.Verification.chainWalk
  refine walk_bytes _ (fun f v => thS (littleEndianBytes 16 pk.publicSeed)
    (adrs l (Sphincs.treeOfIndex ⟨l, hl⟩ index).val 0 (Sphincs.leafOfIndex ⟨l, hl⟩ index).val i f) v)
    (fun f hf v => ?_) x.val (3 - x.val) _ (show x.val + (3 - x.val) ≤ 3 by omega)
  refine (tweak_bytes _ _ _).trans ?_
  simp only [Sphincs.hashDomainFields, toBytes_makeAddress]
  rfl

/-- **The one-time leaf** of a codeword digest `D`: the leaf hash of the chain ends. -/
theorem wleaf_eq (D : HashSig.Digest) :
    wleaf d T l (littleEndianBytes 16 D) = littleEndianBytes 16 (Id.run (Sphincs.Verification.leafHash (m := Id)
      LeanVM.Semantics.keccakF1600 pk.publicSeed ⟨l, hl⟩ (Sphincs.treeOfIndex ⟨l, hl⟩ index)
      (Sphincs.leafOfIndex ⟨l, hl⟩ index) (fun i => Id.run (Sphincs.Verification.recoverChain (m := Id)
        LeanVM.Semantics.keccakF1600 pk.publicSeed ⟨l, hl⟩ (Sphincs.treeOfIndex ⟨l, hl⟩ index)
        (Sphincs.leafOfIndex ⟨l, hl⟩ index) i (Sphincs.TargetSum.base2bDigits D i)
        ((σ.layers ⟨l, hl⟩).chainValues i)))) : HashSig.Digest) := by
  let E : ℕ → HashSig.Digest := fun i => if hi : i < 64 then Id.run (Sphincs.Verification.recoverChain (m := Id)
    LeanVM.Semantics.keccakF1600 pk.publicSeed ⟨l, hl⟩ (Sphincs.treeOfIndex ⟨l, hl⟩ index)
    (Sphincs.leafOfIndex ⟨l, hl⟩ index) ⟨i, hi⟩ (Sphincs.TargetSum.base2bDigits D ⟨i, hi⟩)
    ((σ.layers ⟨l, hl⟩).chainValues ⟨i, hi⟩)) else 0
  have hE : (fun i : Sphincs.ChainIndex => Id.run (Sphincs.Verification.recoverChain (m := Id)
      LeanVM.Semantics.keccakF1600 pk.publicSeed ⟨l, hl⟩ (Sphincs.treeOfIndex ⟨l, hl⟩ index)
      (Sphincs.leafOfIndex ⟨l, hl⟩ index) i (Sphincs.TargetSum.base2bDigits D i)
      ((σ.layers ⟨l, hl⟩).chainValues i))) = fun i => E i.val := by
    funext i
    simp only [E, show i.val < 64 from i.isLt, ↓reduceDIte]
  rw [Sphincs.Verification.leafHash, tweak_bytes, hE, digestsPayload_rangeN]
  simp only [Sphincs.hashDomainFields, toBytes_makeAddress]
  unfold wleaf
  rw [h.seed, trL_eq hidx hl, lfL_eq hidx hl]
  refine congrArg (thS (littleEndianBytes 16 pk.publicSeed) (adrs l (Sphincs.treeOfIndex ⟨l, hl⟩ index).val 1
    (Sphincs.leafOfIndex ⟨l, hl⟩ index).val 0 0)) (X86Bridge.Wire.flatMap_congr fun i hi => ?_)
  have hi' := List.mem_range.mp hi
  have hd := base2b_dgt D ⟨i, hi'⟩
  simp only at hd
  rw [← hd, chainS_eq h hidx hl hi']
  simp only [E, hi', ↓reduceDIte]

/-- One node of layer `l`'s tree over the current node `cur`. -/
theorem tnode_step (z : ℕ) (hz : z < hL l) (cur : HashSig.Digest) :
    littleEndianBytes 16 (Id.run (Sphincs.Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600
      pk.publicSeed (.node ⟨l, hl⟩ (Sphincs.treeOfIndex ⟨l, hl⟩ index) (z + 1)
        ((Sphincs.leafOfIndex ⟨l, hl⟩ index).val / 2 ^ (z + 1)))
      (if (Sphincs.leafOfIndex ⟨l, hl⟩ index).val.testBit z then
        nodePayload (Sphincs.Verification.layerPath σ ⟨l, hl⟩ z) cur
        else nodePayload cur (Sphincs.Verification.layerPath σ ⟨l, hl⟩ z))) : HashSig.Digest) =
      tnode d T l (z + 1) (lfL d T l / 2 ^ (z + 1))
        ((tkids d T l (littleEndianBytes 16 cur) z).1 ++ (tkids d T l (littleEndianBytes 16 cur) z).2) := by
  rw [tweak_bytes]
  simp only [Sphincs.hashDomainFields, toBytes_makeAddress]
  unfold tnode tkids
  rw [h.seed, trL_eq hidx hl, lfL_eq hidx hl, h.pn l z hl hz, testBit_ite]
  by_cases hb : (Sphincs.leafOfIndex ⟨l, hl⟩ index).val / 2 ^ z % 2 = 0
  · simp only [hb, ↓reduceIte]
    rfl
  · simp only [hb, ↓reduceIte]
    rfl

/-- **Layer `l`'s climb** over `n` levels from a leaf whose bytes are `lf`. -/
theorem tcur_eq (v : HashSig.Digest) (n : ℕ) (hn : n ≤ hL l) :
    tcur d T l (littleEndianBytes 16 v) n = littleEndianBytes 16 (Id.run (Sphincs.Verification.treeFold (m := Id)
      LeanVM.Semantics.keccakF1600 pk.publicSeed ⟨l, hl⟩ (Sphincs.treeOfIndex ⟨l, hl⟩ index)
      (Sphincs.leafOfIndex ⟨l, hl⟩ index) (Sphincs.Verification.layerPath σ ⟨l, hl⟩) n v) : HashSig.Digest) := by
  unfold Sphincs.Verification.treeFold
  rw [foldPath_bytes (fun level nodeIndex => Sphincs.Verification.tweakableHash LeanVM.Semantics.keccakF1600
      pk.publicSeed (.node ⟨l, hl⟩ (Sphincs.treeOfIndex ⟨l, hl⟩ index) (level + 1) nodeIndex))
      (Sphincs.leafOfIndex ⟨l, hl⟩ index).val (Sphincs.Verification.layerPath σ ⟨l, hl⟩)
      (fun z cur => tnode d T l (z + 1) (lfL d T l / 2 ^ (z + 1))
      ((tkids d T l cur z).1 ++ (tkids d T l cur z).2)) (hL l) (fun z hz cur => tnode_step h hidx hl z hz cur) n hn]
  rfl

end

end X86Bridge.Wit

end
