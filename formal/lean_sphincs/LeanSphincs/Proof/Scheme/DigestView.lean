module

public import Mathlib.Data.BitVec
public import LeanSphincs.Proof.Scheme.Lemmas

@[expose] public section

/-! The full view of a message digest (its index and the leaf of each of the `k` FORS trees) reads
disjoint bits of the digest: with the unread bits it is a bijection (`digestSplit`), so a uniform
digest gives a uniform view. Uniform digest calls give a uniform digest. Coverage of a view by
disclosed secrets. -/

open OracleComp OracleSpec ENNReal

set_option maxRecDepth 10000

namespace leanSphincs.Concrete

variable [Params]

abbrev FullDigestView := Index × (FTree → FLeaf)

def fullDigestView (digest : MessageDigest) : FullDigestView :=
  (digestIndex digest, digestLeaves digest)

/-! ### The fields read disjoint bits -/

theorem eight_forsMessageBytes : forsTrees * forsHeight ≤ 8 * forsMessageBytes := by
  unfold forsMessageBytes; omega

theorem eight_treeIndexBytes : totalHeight - bottomHeight ≤ 8 * treeIndexBytes := by
  unfold treeIndexBytes; omega

theorem eight_leafIndexBytes : bottomHeight ≤ 8 * leafIndexBytes := by
  unfold leafIndexBytes; omega

theorem digestByte_lt (digest : MessageDigest) (i : Nat) : digestByte digest i < 256 :=
  Nat.mod_lt _ (by decide)

/-- The bytes of a digest from byte `start`, last one first. -/
def bytesFrom (digest : MessageDigest) (start count : Nat) : Fin count → Fin 256 := fun i =>
  ⟨digestByte digest (start + (count - 1 - i.val)), digestByte_lt digest _⟩

theorem digestInt_eq (digest : MessageDigest) (start count : Nat) :
    digestInt digest start count = (finFunctionFinEquiv (bytesFrom digest start count)).val := by
  rw [finFunctionFinEquiv_apply]
  rfl

theorem digestInt_lt (digest : MessageDigest) (start count : Nat) :
    digestInt digest start count < 2 ^ (8 * count) := by
  rw [digestInt_eq, pow_mul]
  exact (finFunctionFinEquiv (bytesFrom digest start count)).isLt

theorem digestByte_of_digestInt {left right : MessageDigest} {start count : Nat}
    (h : digestInt left start count = digestInt right start count) (j : Nat) (hj : j < count) :
    digestByte left (start + j) = digestByte right (start + j) := by
  rw [digestInt_eq, digestInt_eq] at h
  have hfun := finFunctionFinEquiv.injective (Fin.ext h)
  have hj' := congrArg Fin.val (congrFun hfun ⟨count - 1 - j, by omega⟩)
  simp only [bytesFrom] at hj'
  rwa [show count - 1 - (count - 1 - j) = j by omega] at hj'

theorem digest_eq_of_bytes {left right : MessageDigest}
    (h : ∀ i, i < digestBytes → digestByte left i = digestByte right i) : left = right := by
  have hval : ∀ digest : MessageDigest, digest.toNat < 256 ^ digestBytes := fun digest => by
    have := digest.isLt
    rwa [show (256 : Nat) ^ digestBytes = 2 ^ messageDigestBits by
      rw [messageDigestBits, pow_mul]; rfl]
  have hsymm : ∀ digest : MessageDigest, ∀ i : Fin digestBytes,
      ((finFunctionFinEquiv.symm (⟨digest.toNat, hval digest⟩ : Fin (256 ^ digestBytes))) i).val =
        digestByte digest i := by
    intro digest i
    rw [finFunctionFinEquiv_symm_apply_val, digestByte, pow_mul]
    rfl
  apply BitVec.eq_of_toNat_eq
  have hfun : finFunctionFinEquiv.symm (⟨left.toNat, hval left⟩ : Fin (256 ^ digestBytes)) =
      finFunctionFinEquiv.symm ⟨right.toNat, hval right⟩ :=
    funext fun i => Fin.ext (by rw [hsymm, hsymm]; exact h i i.isLt)
  have := congrArg Fin.val ((finFunctionFinEquiv (m := 256) (n := digestBytes)).symm.injective hfun)
  exact this

/-- The leaf indices are the base-`2^a` digits of the top `k a` bits of the leaf bytes (the first
`MD` bytes of the digest), the leaf of tree `κ` digit `k - 1 - κ`. -/
theorem digestLeaves_val (digest : MessageDigest) (κ : FTree) :
    (digestLeaves digest κ).val = digestInt digest 0 forsMessageBytes /
      2 ^ (8 * forsMessageBytes - forsTrees * forsHeight) / (2 ^ forsHeight) ^ (forsTrees - 1 - κ.val) %
        2 ^ forsHeight := by
  have hκ := κ.isLt
  have h8 := eight_forsMessageBytes
  have hsplit : 8 * forsMessageBytes - forsHeight * (κ.val + 1) =
      (8 * forsMessageBytes - forsTrees * forsHeight) + forsHeight * (forsTrees - 1 - κ.val) := by
    have : forsHeight * (κ.val + 1) + forsHeight * (forsTrees - 1 - κ.val) = forsTrees * forsHeight := by
      rw [← Nat.mul_add, show κ.val + 1 + (forsTrees - 1 - κ.val) = forsTrees by omega, Nat.mul_comm]
    omega
  simp only [digestLeaves]
  rw [hsplit, pow_add, ← Nat.div_div_eq_div_mul, ← pow_mul]

/-- The bits no field reads: the low `8 MD - k a` bits of the leaf bytes, and the high bits of the
tree and the leaf bytes. -/
abbrev DigestRest := Fin (2 ^ (8 * forsMessageBytes - forsTrees * forsHeight)) ×
  Fin (2 ^ (8 * treeIndexBytes - (totalHeight - bottomHeight))) ×
  Fin (2 ^ (8 * leafIndexBytes - bottomHeight))

theorem div_lt_of_lt_pow {value width total : Nat} (h : value < 2 ^ total) (hw : width ≤ total) :
    value / 2 ^ width < 2 ^ (total - width) := by
  apply Nat.div_lt_of_lt_mul
  rwa [← pow_add, Nat.add_sub_cancel' hw]

def digestRest (digest : MessageDigest) : DigestRest :=
  (⟨digestInt digest 0 forsMessageBytes %
        2 ^ (8 * forsMessageBytes - forsTrees * forsHeight),
      Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
    ⟨digestInt digest forsMessageBytes treeIndexBytes / 2 ^ (totalHeight - bottomHeight),
      div_lt_of_lt_pow (digestInt_lt _ _ _) eight_treeIndexBytes⟩,
    ⟨digestInt digest (forsMessageBytes + treeIndexBytes) leafIndexBytes / 2 ^ bottomHeight,
      div_lt_of_lt_pow (digestInt_lt _ _ _) eight_leafIndexBytes⟩)

/-- The view and the unread bits. -/
def digestSplit (digest : MessageDigest) : FullDigestView × DigestRest :=
  (fullDigestView digest, digestRest digest)

theorem eq_of_div_mod {x y w : Nat} (hdiv : x / 2 ^ w = y / 2 ^ w) (hmod : x % 2 ^ w = y % 2 ^ w) :
    x = y := by
  rw [← Nat.div_add_mod x (2 ^ w), ← Nat.div_add_mod y (2 ^ w), hdiv, hmod]

theorem digestSplit_injective : Function.Injective digestSplit := by
  intro left right heq
  have hidx := congrArg (fun s : FullDigestView × DigestRest => s.1.1.val) heq
  have hleaf := congrArg (fun s : FullDigestView × DigestRest => s.1.2) heq
  have hr0 := congrArg (fun s : FullDigestView × DigestRest => s.2.1.val) heq
  have hr1 := congrArg (fun s : FullDigestView × DigestRest => s.2.2.1.val) heq
  have hr2 := congrArg (fun s : FullDigestView × DigestRest => s.2.2.2.val) heq
  simp only [digestSplit, fullDigestView, digestRest, digestIndex] at hidx hleaf hr0 hr1 hr2
  have hkl : digestKeypair left < 2 ^ bottomHeight := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hkr : digestKeypair right < 2 ^ bottomHeight := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hpos := Nat.two_pow_pos bottomHeight
  have htree : digestTree left = digestTree right := by
    have := congrArg (· / 2 ^ bottomHeight) hidx
    rwa [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hkl, Nat.add_zero, Nat.mul_comm,
      Nat.mul_add_div hpos, Nat.div_eq_of_lt hkr, Nat.add_zero] at this
  have hkey : digestKeypair left = digestKeypair right := by
    have := congrArg (· % 2 ^ bottomHeight) hidx
    rwa [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hkl, Nat.mul_comm, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hkr] at this
  have h1 : digestInt left forsMessageBytes treeIndexBytes =
      digestInt right forsMessageBytes treeIndexBytes :=
    eq_of_div_mod hr1 htree
  have h2 : digestInt left (forsMessageBytes + treeIndexBytes) leafIndexBytes =
      digestInt right (forsMessageBytes + treeIndexBytes) leafIndexBytes :=
    eq_of_div_mod hr2 hkey
  -- the leaf bytes: the top `k a` bits are the leaves' digits
  set s := 8 * forsMessageBytes - forsTrees * forsHeight
  have hhigh : ∀ digest : MessageDigest,
      digestInt digest 0 forsMessageBytes / 2 ^ s <
        (2 ^ forsHeight) ^ forsTrees := by
    intro digest
    rw [← pow_mul, Nat.mul_comm forsHeight]
    have := div_lt_of_lt_pow (digestInt_lt digest 0 forsMessageBytes)
      (Nat.sub_le (8 * forsMessageBytes)
      (forsTrees * forsHeight))
    rwa [Nat.sub_sub_self eight_forsMessageBytes] at this
  have hdigits : finFunctionFinEquiv.symm
      (⟨digestInt left 0 forsMessageBytes / 2 ^ s, hhigh left⟩ :
        Fin ((2 ^ forsHeight) ^ forsTrees)) =
      finFunctionFinEquiv.symm
        ⟨digestInt right 0 forsMessageBytes / 2 ^ s, hhigh right⟩ := by
    funext i
    apply Fin.ext
    rw [finFunctionFinEquiv_symm_apply_val, finFunctionFinEquiv_symm_apply_val]
    have hi := i.isLt
    have hκ := congrArg Fin.val (congrFun hleaf ⟨forsTrees - 1 - i.val, by omega⟩)
    rw [digestLeaves_val, digestLeaves_val, show forsTrees - 1 - (forsTrees - 1 - i.val) = i.val by omega]
      at hκ
    exact hκ
  have h0 : digestInt left 0 forsMessageBytes = digestInt right 0 forsMessageBytes :=
    eq_of_div_mod (congrArg Fin.val (finFunctionFinEquiv.symm.injective hdigits)) hr0
  apply digest_eq_of_bytes
  intro i hi
  by_cases hm : i < forsMessageBytes
  · simpa using digestByte_of_digestInt h0 i hm
  · by_cases ht : i < forsMessageBytes + treeIndexBytes
    · have := digestByte_of_digestInt h1 (i - forsMessageBytes) (by omega)
      rwa [Nat.add_sub_cancel' (by omega)] at this
    · have := digestByte_of_digestInt h2 (i - (forsMessageBytes + treeIndexBytes))
        (by unfold digestBytes at hi; omega)
      rwa [Nat.add_sub_cancel' (by omega)] at this

theorem digestSplit_bijective : Function.Bijective digestSplit := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨digestSplit_injective, ?_⟩
  have h8m := eight_forsMessageBytes
  have h8t := eight_treeIndexBytes
  have h8l := eight_leafIndexBytes
  have hb := bottomHeight_le
  simp only [Fintype.card_bitVec, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  congr 1
  unfold messageDigestBits digestBytes
  rw [Nat.mul_comm forsHeight forsTrees]
  omega

/-- A uniform digest gives a uniform view. -/
theorem evalDist_fullDigestView_uniform :
    (fullDigestView <$> ($ᵗ MessageDigest : ProbComp MessageDigest)) =ᵈ
    ($ᵗ FullDigestView : ProbComp FullDigestView) := by
  have hmap : fullDigestView <$> ($ᵗ MessageDigest : ProbComp MessageDigest) =
      Prod.fst <$> (digestSplit <$> ($ᵗ MessageDigest : ProbComp MessageDigest)) := by
    simp [Functor.map_map, digestSplit]
  rw [hmap]
  refine ((SampleableType.map_uniformSample_evalDistEq_of_bijective (α := MessageDigest)
    (β := FullDigestView × DigestRest) digestSplit_bijective).map Prod.fst).trans ?_
  exact EvalDistEq.of_forall_prEvent_eq fun p => by
    simpa only [prEvent_map] using SampleableType.prEvent_uniformSample_fst (β := DigestRest) p

/-! ### Uniform digest calls give a uniform digest -/

theorem digestValue_eq (outputs : DigestCall → HashOutput) :
    digestValue outputs = (finFunctionFinEquiv fun call => (outputs call).toFin : Fin _).val := by
  rw [finFunctionFinEquiv_apply, digestValue]
  refine Finset.sum_congr rfl fun call _ => ?_
  rw [pow_mul]
  rfl

theorem digestValue_lt (outputs : DigestCall → HashOutput) :
    digestValue outputs < 2 ^ (hashOutputBits * digestCalls) := by
  rw [digestValue_eq, pow_mul]
  exact (finFunctionFinEquiv fun call => (outputs call).toFin).isLt

theorem digestValue_mod (outputs : DigestCall → HashOutput) :
    digestValue outputs % 2 ^ hashOutputBits = (outputs firstCall).toNat := by
  have h := congrArg Fin.val
    (congrFun (finFunctionFinEquiv.symm_apply_apply fun call => (outputs call).toFin) firstCall)
  rw [finFunctionFinEquiv_symm_apply_val] at h
  rw [digestValue_eq]
  simpa [firstCall] using h

theorem byte_mod_pow (n i M : Nat) (h : 8 * i + 8 ≤ M) :
    n % 2 ^ M / 2 ^ (8 * i) % 256 = n / 2 ^ (8 * i) % 256 := by
  obtain ⟨r, rfl⟩ : ∃ r, M = 8 * i + (8 + r) := ⟨M - (8 * i + 8), by omega⟩
  rw [pow_add, Nat.mod_mul_right_div_self, pow_add, show (256 : Nat) = 2 ^ 8 by norm_num,
    Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl : (2 : Nat) ^ 8 ∣ 2 ^ 8 * 2 ^ r)]

theorem indexBytes_le : treeIndexBytes + leafIndexBytes ≤ 6 := by
  have := bottomHeight_le; have := totalHeight_le_34
  unfold treeIndexBytes leafIndexBytes
  omega

theorem digestBytes_le : digestBytes ≤ 32 := by
  have := Params.forsBits_le
  have := indexBytes_le
  unfold digestBytes forsMessageBytes
  omega

theorem digestInt_congr {left right : MessageDigest} {start count : Nat}
    (h : ∀ j, j < count → digestByte left (start + j) = digestByte right (start + j)) :
    digestInt left start count = digestInt right start count := by
  unfold digestInt
  exact Finset.sum_congr rfl fun i _ => by rw [h _ (by omega)]

/-- The index of the digest is the index of the first call. -/
theorem digestIndex_truncate (outputs : DigestCall → HashOutput) :
    digestIndex (truncateMessageDigest outputs) = blockIndex (outputs firstCall) := by
  have hbytes : digestBytes = treeIndexBytes + leafIndexBytes + forsMessageBytes := rfl
  have hbyte : ∀ i, i < digestBytes →
      digestByte (truncateMessageDigest outputs) i =
        digestByte (BitVec.ofNat messageDigestBits (outputs firstCall).toNat) i := by
    intro i hi
    have h32 := digestBytes_le
    have hdb : 8 * i + 8 ≤ messageDigestBits := by
      unfold messageDigestBits; omega
    simp only [digestByte, truncateMessageDigest, BitVec.toNat_ofNat]
    rw [byte_mod_pow _ _ _ hdb, byte_mod_pow _ _ _ hdb, ← digestValue_mod,
      byte_mod_pow _ _ hashOutputBits (by unfold hashOutputBits; omega)]
  have htree : digestTree (truncateMessageDigest outputs) =
      digestTree (BitVec.ofNat messageDigestBits (outputs firstCall).toNat) := by
    unfold digestTree
    rw [digestInt_congr fun j hj => hbyte _ (by omega)]
  have hkey : digestKeypair (truncateMessageDigest outputs) =
      digestKeypair (BitVec.ofNat messageDigestBits (outputs firstCall).toNat) := by
    unfold digestKeypair
    rw [digestInt_congr fun j hj => hbyte _ (by omega)]
  apply Fin.ext
  simp only [blockIndex, digestIndex, htree, hkey]

/-- The digest calls, as the truncated digest and the bits above it. -/
def splitCalls (outputs : DigestCall → HashOutput) :
    MessageDigest × Fin (2 ^ (hashOutputBits * digestCalls - messageDigestBits)) :=
  (truncateMessageDigest outputs, ⟨digestValue outputs / 2 ^ messageDigestBits, by
    apply Nat.div_lt_of_lt_mul
    rw [← pow_add, Nat.add_sub_cancel' messageDigestBits_le]
    exact digestValue_lt outputs⟩)

theorem splitCalls_bijective : Function.Bijective splitCalls := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨fun left right heq => ?_, ?_⟩
  · have hlow : digestValue left % 2 ^ messageDigestBits = digestValue right % 2 ^ messageDigestBits := by
      have := congrArg (fun x => (Prod.fst x).toNat) heq
      simpa [splitCalls, truncateMessageDigest, BitVec.toNat_ofNat] using this
    have hhigh : digestValue left / 2 ^ messageDigestBits = digestValue right / 2 ^ messageDigestBits := by
      have := congrArg (fun x => (Prod.snd x).val) heq
      simpa [splitCalls] using this
    have hvalue : digestValue left = digestValue right := by
      rw [← Nat.div_add_mod (digestValue left) (2 ^ messageDigestBits),
        ← Nat.div_add_mod (digestValue right) (2 ^ messageDigestBits), hlow, hhigh]
    rw [digestValue_eq, digestValue_eq] at hvalue
    have hfin := finFunctionFinEquiv.injective (Fin.ext hvalue)
    funext call
    exact BitVec.eq_of_toFin_eq (congrFun hfin call)
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bitVec, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bitVec, ← pow_add, Nat.add_sub_cancel' messageDigestBits_le, ← pow_mul, mul_comm]

theorem evalDist_truncateMessageDigest_uniform :
    (truncateMessageDigest <$> ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))) =ᵈ
      ($ᵗ MessageDigest : ProbComp MessageDigest) := by
  have hmap : truncateMessageDigest <$> ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput)) =
      Prod.fst <$> (splitCalls <$> ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))) := by
    simp [Functor.map_map, splitCalls]
  rw [hmap]
  refine ((SampleableType.map_uniformSample_evalDistEq_of_bijective (α := DigestCall → HashOutput)
    (β := MessageDigest × Fin (2 ^ (hashOutputBits * digestCalls - messageDigestBits)))
    splitCalls_bijective).map Prod.fst).trans ?_
  exact EvalDistEq.of_forall_prEvent_eq fun p => by
    simpa only [prEvent_map] using SampleableType.prEvent_uniformSample_fst
      (β := Fin (2 ^ (hashOutputBits * digestCalls - messageDigestBits))) p

/-! ### The pair of a FORS leaf -/

/-- The other leaf of a leaf's pair: the two leaves below one node of height 1. -/
def sib (leaf : FLeaf) : FLeaf :=
  ⟨Nat.xor leaf.val 1,
    Nat.xor_lt_two_pow leaf.isLt (Nat.one_lt_two_pow (by have := Params.forsHeight_ge; omega))⟩

theorem sib_sib (leaf : FLeaf) : sib (sib leaf) = leaf := Fin.ext ((Nat.xor_assoc _ 1 1).trans (Nat.xor_zero _))

theorem sib_ne (leaf : FLeaf) : sib leaf ≠ leaf := fun h => by
  simpa [sib, ← Nat.xor_assoc] using congrArg (fun l : FLeaf => leaf.val ^^^ l.val) h

/-! ### Coverage -/

/-- The revealed secrets of every FORS tree, by leaf. -/
abbrev Disclosures := Index → FTree → Finset FLeaf

/-- The leaf the view selects in tree `κ` is disclosed. -/
def TreeCov (revealed : Disclosures) (view : FullDigestView) (κ : FTree) : Prop :=
  view.2 κ ∈ revealed view.1 κ

instance (revealed : Disclosures) (view : FullDigestView) : DecidablePred (TreeCov revealed view) :=
  fun κ => by unfold TreeCov; infer_instance

/-- The leaf the view selects in every tree is disclosed. -/
def Covered (revealed : Disclosures) (view : FullDigestView) : Prop :=
  ∀ κ : FTree, TreeCov revealed view κ

instance (revealed : Disclosures) : DecidablePred (Covered revealed) := fun view => by
  unfold Covered; infer_instance

end leanSphincs.Concrete
