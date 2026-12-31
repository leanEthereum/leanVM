/-
  LeanVM.Guest.B1.Sig.XmssSound

  `verify_lean_xmss` is sound: commands that hold make the claim's five cells at `signer` the cells of
  a claim some signature verifies.
-/

module

public import LeanVM.Guest.B1.Sig.XmssSoundP
public import LeanVM.Guest.B1.Sig.XmssSoundG
public import LeanVM.Guest.B1.Sig.XmssDigest
public import LeanVM.Guest.B1.Sig.XmssSoundW
public import Security.GuestSoundness
public import Spec.Guest.Prover

/-!
# `verify_lean_xmss`, sound

`xmssRef_sound`: when the reference commands hold of the names' words `ρ`, there are a claim `cl`
and a signature `sig` such that the five words at `signer` are the cells of the claim's bytes
(`cellsOfBytes`, `Spec/Guest/Prover.lean`) and `sig` verifies the claim with Keccak-256. The pieces are the
windows' index (`xWindows_index`), the prologue (`xPrologue_sound`: the claim's cells), which with it
gives what the rows read (`XmssWords`), the digest (`digest_row`), the groups (`xGroups_digest`,
`xGroups_chains`: the codeword and the chains), the key (`xKey_sound`: the leaf) and the path
(`xWindows_nodes`); `xmss_verify_of_bytes` puts them together. The signature is read off the words:
the leaf index's four bytes, the randomizer's twenty bytes, each chain's value (its hinted start, or at
its top digit its end in the key's stream), each node's sibling.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value.Keccak LeanVM.Protocol.KeccakHash LeanXmss HashSig
open LeanVM.Guest.Prover LeanVM.Node LeanVM.Core.Value LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Chunks of twenty bytes -/

theorem flatten_chunk : ∀ (L : List (List UInt8)), (∀ l ∈ L, l.length = 20) →
    ∀ (i : ℕ) (hi : i < L.length), ((L.flatten.drop (20 * i)).take 20) = L[i]
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: L, h, 0, _ => by
    simp [h a (by simp)]
  | a :: L, h, i + 1, hi => by
    have ha := h a (by simp)
    rw [List.flatten_cons, show 20 * (i + 1) = a.length + 20 * i by omega, ← List.drop_drop,
      List.drop_left' rfl]
    exact flatten_chunk L (fun l hl => h l (List.mem_cons_of_mem _ hl)) i (by simpa using hi)

/-- The chunks of `f 0 .. f (n - 1)`. -/
theorem flatMap_chunk {f : ℕ → List UInt8} (hf : ∀ i, (f i).length = 20) {n i : ℕ} (hi : i < n) :
    (((List.range n).flatMap f).drop (20 * i)).take 20 = f i := by
  have := flatten_chunk ((List.range n).map f) (by simp [hf]) i (by simpa using hi)
  simpa [List.flatMap_def] using this

theorem drop_len_add {α : Type} (l₁ l₂ : List α) (i : ℕ) : (l₁ ++ l₂).drop (l₁.length + i) = l₂.drop i := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp [Nat.succ_add, ih]

/-- The signature's bytes after its leaf index: the randomizer, the chains' values, the siblings. -/
def sigTail (R : List UInt8) (cv sb : ℕ → List UInt8) : List UInt8 :=
  R ++ (List.range 80).flatMap cv ++ (List.range 32).flatMap sb

/-- The signature's bytes: the leaf index's four, big-endian, then `sigTail`. -/
def sigBytes (e : ℕ) (R : List UInt8) (cv sb : ℕ → List UInt8) : List UInt8 :=
  (leBytes e 4).reverse ++ sigTail R cv sb

private theorem length_flatMap_range {f : ℕ → List UInt8} (hf : ∀ i, (f i).length = 20) (n : ℕ) :
    ((List.range n).flatMap f).length = 20 * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [hf]; omega

theorem sigTail_length {R : List UInt8} (hR : R.length = 20) {cv sb : ℕ → List UInt8}
    (hc : ∀ i, (cv i).length = 20) (hs : ∀ i, (sb i).length = 20) :
    (sigTail R cv sb).length = 2260 := by
  simp [sigTail, hR, length_flatMap_range hc, length_flatMap_range hs]

theorem sigBytes_length {e : ℕ} {R : List UInt8} (hR : R.length = 20) {cv sb : ℕ → List UInt8}
    (hc : ∀ i, (cv i).length = 20) (hs : ∀ i, (sb i).length = 20) :
    (sigBytes e R cv sb).length = 2264 := by
  simp [sigBytes, sigTail_length hR hc hs]

theorem sigBytes_index (e : ℕ) (R : List UInt8) (cv sb : ℕ → List UInt8) :
    (sigBytes e R cv sb).take 4 = (leBytes e 4).reverse :=
  List.take_left' (by simp)

theorem sigBytes_drop_four (e : ℕ) (R : List UInt8) (cv sb : ℕ → List UInt8) :
    (sigBytes e R cv sb).drop 4 = sigTail R cv sb :=
  List.drop_left' (by simp)

theorem sigBytes_randomizer {e : ℕ} {R : List UInt8} (hR : R.length = 20) {cv sb : ℕ → List UInt8} :
    ((sigBytes e R cv sb).drop 4).take 20 = R := by
  rw [sigBytes_drop_four, sigTail, List.append_assoc]
  exact List.take_left' hR

theorem sigTail_value {R : List UInt8} (hR : R.length = 20) {cv sb : ℕ → List UInt8}
    (hc : ∀ i, (cv i).length = 20) {i : ℕ} (hi : i < 80) :
    (((sigTail R cv sb).drop (20 + 20 * i)).take 20) = cv i := by
  have hA := length_flatMap_range hc 80
  rw [sigTail, List.append_assoc, show 20 + 20 * i = R.length + 20 * i by omega, drop_len_add,
    List.drop_append_of_le_length (by rw [hA]; omega),
    List.take_append_of_le_length (by rw [List.length_drop, hA]; omega)]
  exact flatMap_chunk hc hi

theorem sigTail_sibling {R : List UInt8} (hR : R.length = 20) {cv sb : ℕ → List UInt8}
    (hc : ∀ i, (cv i).length = 20) (hs : ∀ i, (sb i).length = 20) {z : ℕ} (hz : z < 32) :
    (((sigTail R cv sb).drop (1620 + 20 * z)).take 20) = sb z := by
  have hA := length_flatMap_range hc 80
  rw [sigTail, show 1620 + 20 * z = (R ++ (List.range 80).flatMap cv).length + 20 * z by
    simp [hR, hA], drop_len_add]
  exact flatMap_chunk hs hz

theorem sigBytes_value {e : ℕ} {R : List UInt8} (hR : R.length = 20) {cv sb : ℕ → List UInt8}
    (hc : ∀ i, (cv i).length = 20) {i : ℕ} (hi : i < 80) :
    (((sigBytes e R cv sb).drop (24 + 20 * i)).take 20) = cv i := by
  rw [show 24 + 20 * i = 4 + (20 + 20 * i) by omega, ← List.drop_drop, sigBytes_drop_four]
  exact sigTail_value hR hc hi

theorem sigBytes_sibling {e : ℕ} {R : List UInt8} (hR : R.length = 20) {cv sb : ℕ → List UInt8}
    (hc : ∀ i, (cv i).length = 20) (hs : ∀ i, (sb i).length = 20) {z : ℕ} (hz : z < 32) :
    (((sigBytes e R cv sb).drop (1624 + 20 * z)).take 20) = sb z := by
  rw [show 1624 + 20 * z = 4 + (1620 + 20 * z) by omega, ← List.drop_drop, sigBytes_drop_four]
  exact sigTail_sibling hR hc hs hz

/-! ## The theorem -/

theorem hint_claimCells_limb2 (h : Hint) : ∀ c ∈ h.claimCells, c.limb 2 = 0 := by
  intro c hc
  simp only [Hint.claimCells, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## What the check reads -/

/-- A key whose bytes are the hint's `P`, then its root. -/
def pkOfHint (h : Hint) : PublicKey :=
  ⟨⟨(h.pBytes ++ h.rootBytes).toArray, by simp [length_pBytes, length_rootBytes]⟩⟩

/-- The message whose bytes are the hint's. -/
def msgOfHint (h : Hint) : Message := ⟨⟨h.msgBytes.toArray, by simp [length_msgBytes]⟩⟩

/-- The signature a check reads, at the leaf index `e` and with `R`'s last four bytes `rn`: the
leaf index's four bytes, the randomizer's twenty bytes, each chain's value, each node's sibling. -/
def sigOfHint (ρ : XName → E) (e rn : ℕ) : Signature :=
  ⟨⟨(sigBytes e (cellBytes (ρ (.rnd 0)) ++ leBytes rn 4)
      (fun i ↦ xChainVal ρ i (xDigit (xgDigest ρ) i)) (xSibl ρ)).toArray, by
    have := sigBytes_length (e := e) (R := cellBytes (ρ (.rnd 0)) ++ leBytes rn 4) (sb := xSibl ρ) (by simp)
      (fun i ↦ length_xChainVal ρ i (xDigit (xgDigest ρ) i)) (fun i ↦ length_wordValue _)
    rw [List.size_toArray, this]; rfl⟩⟩

/-- The hint the names hold: the numbers of the hinted words' low limbs. -/
def xHintOf (ρ : XName → E) : Hint :=
  ⟨fun i ↦ kToNat ((ρ (.h i)).limb 0), kToNat ((ρ (.h 5)).limb 0), kToNat ((ρ (.h 6)).limb 0),
    kToNat ((ρ (.h 7)).limb 0), fun i ↦ kToNat ((ρ (.h (8 + i))).limb 0)⟩

/-- `R`'s last four bytes: the number of `rnd[1]`'s low limb. -/
def xRn (ρ : XName → E) : ℕ := kToNat ((ρ (.rnd 1)).limb 0)

/-- The leaf index the check reads: `his[0]`. -/
def xIndexOf (ρ : XName → E) : LeafIndex :=
  ⟨kToNat ((ρ (.his 0)).limb 0) % lifetime, Nat.mod_lt _ (by decide)⟩

/-- The signature the check reads: at the leaf index it reads. -/
def xSigOf (ρ : XName → E) : Signature := sigOfHint ρ (xIndexOf ρ).val (xRn ρ)

/-- The claim the check reads. -/
def xClaimOf (ρ : XName → E) : LeanXmssClaim := (pkOfHint (xHintOf ρ), msgOfHint (xHintOf ρ))

/-- **What a check establishes**: the five words at `p` are the cells of the claim's bytes, and the
signature verifies it. -/
def XmssOut (rd : Reader) (p : E) (cl : LeanXmssClaim) (sig : Signature) : Prop :=
  (∀ i < 5, LoadHolds rd p i ((cellsOfBytes (LeanXmssClaim.bytes cl)).getD i 0)) ∧
    verifyWithKeccak cl.1 cl.2 sig = true

/-- **`verify_lean_xmss` is sound**, for some hint `h` and leaf index `e` its signature carries. -/
theorem xmssRef_out_gen {rd : Reader} {ρ : XName → E} (hs : Cmd.SatList rd ρ xmssRef) :
    ∃ (h : Hint) (rn e : ℕ), XmssWords ρ h rn e ∧
      XmssOut rd (ρ .signer) (pkOfHint h, msgOfHint h) (sigOfHint ρ e rn) := by
  simp only [xmssRef, Cmd.satList_append, and_assoc] at hs
  obtain ⟨hK, hR, hC, hD, -, hG, hKey, hW⟩ := hs
  obtain ⟨e, he, hhis, harm⟩ := xWindows_index hW
  obtain ⟨h, rn, ho, hw, hrn, hload⟩ := xPrologue_sound hK hR.1 (xRoot_holds (harm 3 (by decide))) hC
  have c : XmssWords ρ h rn e := ⟨ho, hw, hrn, he, hhis⟩
  have hR20 : (cellBytes (ρ (.rnd 0)) ++ leBytes rn 4).length = 20 := by simp
  have hcv : ∀ i, (xChainVal ρ i (xDigit (xgDigest ρ) i)).length = 20 := fun i ↦ length_xChainVal _ _ _
  have hsb : ∀ i, (xSibl ρ i).length = 20 := fun i ↦ length_wordValue _
  let pk : PublicKey := pkOfHint h
  let msg : Message := msgOfHint h
  let sig : Signature := sigOfHint ρ e rn
  have hmsg : msg.bytes.toList = h.msgBytes := rfl
  have hsig : sig.bytes.toList = sigBytes e (cellBytes (ρ (.rnd 0)) ++ leBytes rn 4)
    (fun i ↦ xChainVal ρ i (xDigit (xgDigest ρ) i)) (xSibl ρ) := rfl
  have hpkroot : pk.bytes.toList.drop 20 = h.rootBytes := List.drop_left' (length_pBytes h)
  have hpkp : pk.bytes.toList.take 20 = h.pBytes := List.take_left' (length_pBytes h)
  have hcl : LeanXmssClaim.bytes (pk, msg) = h.rootBytes ++ h.pBytes ++ h.msgBytes := by
    simp only [LeanXmssClaim.bytes, claimBytes, hpkroot, hpkp, hmsg]
  refine ⟨h, rn, e, c, fun i hi ↦ ?_, ?_⟩
  · rw [hcl, ← Hint.claimCells_bytes ho, cellsOfBytes_cellsBytes _ (hint_claimCells_limb2 h)]
    exact hload i hi
  · have hk : e < lifetime := by simpa [lifetime, logLifetime] using he
    refine xmss_verify_of_bytes pk ⟨e, hk⟩ msg sig ?_ (xgDigest ρ) (fun i ↦ xChainEnd ρ i) (xNodeVal ρ) ?_
      (xGroups_digest hG) (fun i ↦ ?_) ?_ (fun z hz ↦ ?_) ?_
    · rw [hsig]
      exact sigBytes_index _ _ _ _
    · rw [hsig, sigBytes_randomizer hR20, hpkp, hpkroot]
      exact ((eq_valueWord_iff (length_kHash _)).mp ((c.digest_row hmsg).mp hD.1).2).2
    · rw [hpkp, hsig, sigBytes_value hR20 hcv i.2]
      exact xGroups_chains c hG i i.2
    · rw [hpkp, List.ofFn_eq_map, ← List.flatMap_def]
      refine ((eq_valueWord_iff (length_kHash _)).mp (xKey_sound c hKey)).2.trans ?_
      rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
      rfl
    · rw [hpkp, hsig, sigBytes_sibling hR20 hcv hsb hz]
      exact xWindows_nodes c harm z hz
    · rw [hpkroot]
      exact ((eq_valueWord_iff (length_rootBytes h)).mp c.root_eval).2

/-- The hint the names hold is the hint, in the bytes it gives. -/
theorem xHintOf_bytes {ρ : XName → E} {h : Hint} {rn : ℕ} (hw : h.Words (fun i ↦ ρ (.h i)) (ρ (.rnd 1)) rn)
    (ho : h.Ok) :
    (xHintOf ρ).rootBytes = h.rootBytes ∧ (xHintOf ρ).pBytes = h.pBytes ∧
      (xHintOf ρ).msgBytes = h.msgBytes := by
  have kp : ∀ n, n < 2 ^ 64 → kToNat ((word n 0).limb 0) = n := fun n hn ↦ by
    simp only [word, ofLimbs_limb0, kToNat_ofBits]; exact Nat.mod_eq_of_lt hn
  have hp : ∀ i < 5, (xHintOf ρ).p i = h.p i := fun i hi ↦ by
    have := ho.p i hi
    simp only [xHintOf, hw.p i hi]; exact kp _ (by omega)
  have hm : ∀ i < 5, (xHintOf ρ).m i = h.m i := fun i hi ↦ by
    simp only [xHintOf, hw.m i hi]; exact kp _ (ho.m i hi)
  have hrt : (xHintOf ρ).rt = h.rt := by
    have := ho.rt; simp only [xHintOf, hw.rt]; exact kp _ (by omega)
  have hl0 : (xHintOf ρ).l0 = h.l0 := by simp only [xHintOf, hw.l0]; exact kp _ ho.l0
  have hl1 : (xHintOf ρ).l1 = h.l1 := by simp only [xHintOf, hw.l1]; exact kp _ ho.l1
  refine ⟨?_, ?_, ?_⟩
  · simp [Hint.rootBytes, hrt, hl0, hl1]
  · simp [Hint.pBytes, hp 0 (by decide), hp 1 (by decide), hp 2 (by decide), hp 3 (by decide),
      hp 4 (by decide)]
  · simp [Hint.msgBytes, hm 0 (by decide), hm 1 (by decide), hm 2 (by decide), hm 3 (by decide),
      hm 4 (by decide)]

/-- **`verify_lean_xmss` is sound**: the check's readers. -/
theorem xmssRef_out {rd : Reader} {ρ : XName → E} (hs : Cmd.SatList rd ρ xmssRef) :
    XmssOut rd (ρ .signer) (xClaimOf ρ) (xSigOf ρ) := by
  obtain ⟨h, rn, e, ⟨ho, hw, hrn, he, hhis⟩, hout⟩ := xmssRef_out_gen hs
  obtain ⟨hr, hp, hm⟩ := xHintOf_bytes hw ho
  have hrn' : xRn ρ = rn := by
    have : xRn ρ = kToNat (K.ofBits rn) := by simp only [xRn, hw.r]; rfl
    rw [this, kToNat_ofBits, Nat.mod_eq_of_lt (by omega)]
  have hidx : (xIndexOf ρ).val = e := by
    have : kToNat ((ρ (.his 0)).limb 0) = e := by
      rw [hhis 0 (by decide), Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      show kToNat (K.ofBits e) = e
      rw [kToNat_ofBits, Nat.mod_eq_of_lt (by omega)]
    simp only [xIndexOf, this, lifetime, logLifetime]
    omega
  have hpk : pkOfHint (xHintOf ρ) = pkOfHint h := by simp only [pkOfHint, hr, hp]
  have hmsg : msgOfHint (xHintOf ρ) = msgOfHint h := by simp only [msgOfHint, hm]
  rw [xSigOf, hidx, hrn', xClaimOf, hpk, hmsg]
  exact hout

end
end LeanVM.Guest.B1.Sig
