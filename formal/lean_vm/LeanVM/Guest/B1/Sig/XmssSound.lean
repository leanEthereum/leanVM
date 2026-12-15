/-
  LeanVM.Guest.B1.Sig.XmssSound

  `verify_lean_xmss` is sound: commands that hold make the claim's five cells at `signer` the cells of
  a claim some signature verifies.
-/

module

public import LeanVM.Guest.B1.Sig.XmssSoundP
public import LeanVM.Guest.B1.Sig.XmssSoundG
public import LeanVM.Guest.B1.Sig.XmssSoundK
public import LeanVM.Guest.B1.Sig.XmssSoundW
public import Statement.LeanVmGuest
public import Statement.LeanVmGuestProver
import Mathlib.Tactic.IntervalCases

/-!
# `verify_lean_xmss`, sound

`xmssRef_sound`: when the reference commands hold of the names' words `ρ`, there are a claim `cl`
and a signature `sig` such that the five words at `signer` are the cells of the claim's bytes
(`cellsOfBytes`, `Statement/LeanVmGuestProver.lean`) and `sig` verifies the claim with Keccak-256. The pieces are the prologue (`xPrologue_sound`: the claim's cells), the
windows (`xWindows_sound`: the leaf index and the path), the groups (`xGroups_digest`,
`xGroups_chains`: the codeword and the chains), the key (`xKey_sound`: the leaf) and the digest
(`xDigest_glue`); `xmss_verify_of_bytes` puts them together. The signature is read off the words:
the leaf index's four bytes, the randomizer's twenty bytes, each chain's value (its hinted start, or at its top digit its end in
the grid), each node's sibling.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash LeanXmss HashSig
open LeanVM.Guest.Prover LeanVM.Node LeanVM.Guest.Value LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The claim's cells as bytes -/

/-- A cell with a zero top limb is the cell of its sixteen bytes and any bytes after. -/
theorem cellOfBytes_cellBytes (c : E) (hc : c.limb 2 = 0) (rest : List UInt8) :
    cellOfBytes (cellBytes c ++ rest) = c := by
  have e0 : littleEndianLane (cellBytes c ++ rest) 0 = (c.limb 0).lane := by
    simpa [cellBytes, K.toBytes, List.append_assoc] using leLane_wordBytes_append (c.limb 0).lane
      (wordBytes (c.limb 1).lane ++ rest)
  have e1 : littleEndianLane (cellBytes c ++ rest) 1 = (c.limb 1).lane := by
    rw [leLane_succ]
    simpa [cellBytes, K.toBytes, List.append_assoc, List.drop_left' (length_wordBytes _)] using
      leLane_wordBytes_append (c.limb 1).lane rest
  rw [cellOfBytes, e0, e1]
  exact (eq_ofLimbs_of_limb2 hc).symm

/-- The cells of the bytes of cells with zero top limbs are the cells. -/
theorem cellsOfBytes_cellsBytes (cs : List E) (h : ∀ c ∈ cs, c.limb 2 = 0) :
    cellsOfBytes (cellsBytes cs) = cs := by
  apply List.ext_getElem
  · simp [cellsOfBytes]
  · intro i h1 h2
    have hi : i < cs.length := h2
    simp only [cellsOfBytes, List.getElem_map, List.getElem_range]
    rw [← cellsBytes_drop cs i, List.drop_eq_getElem_cons hi, cellsBytes_cons,
      cellOfBytes_cellBytes _ (h _ (List.getElem_mem hi))]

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

theorem length_rootBytes (h : Hint) : h.rootBytes.length = 20 := by simp [Hint.rootBytes]
theorem length_pBytes (h : Hint) : h.pBytes.length = 20 := by simp [Hint.pBytes]
theorem length_msgBytes (h : Hint) : h.msgBytes.length = 40 := by simp [Hint.msgBytes]

theorem drop_len_add {α : Type} (l₁ l₂ : List α) (i : ℕ) : (l₁ ++ l₂).drop (l₁.length + i) = l₂.drop i := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp [Nat.succ_add, ih]

/-- The signature's bytes after its leaf index: the randomizer, the chains' values, the siblings. -/
def sigTail (R : List UInt8) (cv sb : ℕ → List UInt8) : List UInt8 :=
  R ++ (List.range 80).flatMap cv ++ (List.range 32).flatMap sb

/-- The signature's bytes: the leaf index's four, then `sigTail`. -/
def sigBytes (e : ℕ) (R : List UInt8) (cv sb : ℕ → List UInt8) : List UInt8 :=
  leBytes e 4 ++ sigTail R cv sb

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
    (sigBytes e R cv sb).take 4 = leBytes e 4 :=
  List.take_left' (length_leBytes _ _)

theorem sigBytes_drop_four (e : ℕ) (R : List UInt8) (cv sb : ℕ → List UInt8) :
    (sigBytes e R cv sb).drop 4 = sigTail R cv sb :=
  List.drop_left' (length_leBytes _ _)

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

/-- A key whose bytes are the hint's root, then `P`. -/
def pkOfHint (h : Hint) : PublicKey :=
  ⟨⟨(h.rootBytes ++ h.pBytes).toArray, by simp [length_rootBytes, length_pBytes]⟩⟩

/-- The message whose bytes are the hint's. -/
def msgOfHint (h : Hint) : Message := ⟨⟨h.msgBytes.toArray, by simp [length_msgBytes]⟩⟩

/-- The signature a check reads, at the leaf index `e` and with `R`'s last four bytes `rn`: the
leaf index's four bytes, the randomizer's twenty bytes, each chain's value, each node's sibling. -/
def sigOfHint (ρ : XName → E) (e rn : ℕ) : Signature :=
  ⟨⟨(sigBytes e (cellBytes (ρ (.rnd 0)) ++ leBytes rn 4)
      (fun i ↦ xChainVal ρ i (xDigit (xgDigest ρ) i)) (xSibl ρ)).toArray, by
    have hcv : ∀ i, (xChainVal ρ i (xDigit (xgDigest ρ) i)).length = 20 := fun i ↦ by
      simp only [xChainVal]; split <;> simp [length_gridValue]
    have := sigBytes_length (e := e) (R := cellBytes (ρ (.rnd 0)) ++ leBytes rn 4) (sb := xSibl ρ) (by simp) hcv
      (fun i ↦ length_slotValue _ _)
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
    ∃ (h : Hint) (rn e : ℕ), e < 2 ^ 32 ∧ h.Words (fun i ↦ ρ (.h i)) (ρ (.rnd 1)) rn ∧ h.Ok ∧
      rn < 2 ^ 32 ∧ ρ (.his 0) = word e 0 ∧
      XmssOut rd (ρ .signer) (pkOfHint h, msgOfHint h) (sigOfHint ρ e rn) := by
  simp only [xmssRef, Cmd.satList_append, and_assoc] at hs
  obtain ⟨hK, hR, hC, hD, hGr, hG, hKey, hW⟩ := hs
  obtain ⟨h, rn, ho, hw, hrn, hload, g0, g1, hg0, hg1, h0, h1⟩ := xPrologue_sound hK hR hC
  obtain ⟨e, he, hhis, hnodes, hroot⟩ := xWindows_sound hw ho hW
  obtain ⟨hDlen, hsum⟩ := xGroups_digest hG
  have hchains := xGroups_chains hG hw ho he hhis
  have hlen20 : ∀ l : List UInt8, l.length = 20 → l.length = 20 := fun _ h ↦ h
  have hR20 : (cellBytes (ρ (.rnd 0)) ++ leBytes rn 4).length = 20 := by simp
  let D := xgDigest ρ
  let cv : ℕ → List UInt8 := fun i ↦ xChainVal ρ i (xDigit D i)
  let sb : ℕ → List UInt8 := xSibl ρ
  have hcv : ∀ i, (cv i).length = 20 := fun i ↦ by
    simp only [cv, xChainVal]; split <;> simp [length_gridValue]
  have hsb : ∀ i, (sb i).length = 20 := fun i ↦ by simp [sb, xSibl]
  let sigL := sigBytes e (cellBytes (ρ (.rnd 0)) ++ leBytes rn 4) cv sb
  have hsigL : sigL.length = 2264 := sigBytes_length hR20 hcv hsb
  let pkL := h.rootBytes ++ h.pBytes
  have hpkL : pkL.length = 40 := by simp [pkL, length_rootBytes, length_pBytes]
  let pk : PublicKey := pkOfHint h
  let msg : Message := msgOfHint h
  let sig : Signature := sigOfHint ρ e rn
  have hpk : pk.bytes.toList = pkL := rfl
  have hmsg : msg.bytes.toList = h.msgBytes := rfl
  have hsig : sig.bytes.toList = sigL := rfl
  have hpkroot : pk.bytes.toList.take 20 = h.rootBytes := by
    rw [hpk]; exact List.take_left' (length_rootBytes h)
  have hpkp : pk.bytes.toList.drop 20 = h.pBytes := by
    rw [hpk]; exact List.drop_left' (length_rootBytes h)
  have hsigR : (sig.bytes.toList.drop 4).take 20 = cellBytes (ρ (.rnd 0)) ++ leBytes rn 4 := by
    rw [hsig]
    exact sigBytes_randomizer hR20
  have hsigE : sig.bytes.toList.take 4 = leBytes e 4 := by
    rw [hsig]
    exact sigBytes_index _ _ _ _
  have hcl : LeanXmssClaim.bytes (pk, msg) = h.rootBytes ++ h.pBytes ++ h.msgBytes := by
    simp only [LeanXmssClaim.bytes, claimBytes, hpkroot, hpkp, hmsg]
  refine ⟨h, rn, e, he, hw, ho, hrn, by simpa using hhis 0 (by decide), ?_, ?_⟩
  · intro i hi
    rw [hcl, ← Hint.claimCells_bytes ho, cellsOfBytes_cellsBytes _ (hint_claimCells_limb2 h)]
    exact hload i hi
  · have hk : e < lifetime := by simpa [lifetime, logLifetime] using he
    have hGD : D = kHash (xDigestInput ((sig.bytes.toList.drop 4).take 20) (pk.bytes.toList.drop 20)
        (pk.bytes.toList.take 20) msg e) := by
      rw [hsigR, hpkp, hpkroot]
      exact xDigest_glue hw ho hrn he hhis (P := pk.fields.parameter) (root := pk.fields.root)
        (msg := msg) (by rw [pk_parameter_bytes, hpkp]) (by rw [pk_root_bytes, hpkroot]) hmsg
        (k := ⟨e, hk⟩) rfl hD
    have hleaf := xKey_sound ho hw he hhis hg0 hg1 h0 h1 (ends := xChainEnd ρ)
      (fun i hi ↦ by simp [xChainEnd, hi]) (fun i h2 h80 ↦ by simp [xChainEnd]; omega) hKey
    refine xmss_verify_of_bytes pk ⟨e, hk⟩ msg sig hsigE D (fun i ↦ xChainEnd ρ i) (xNodeVal ρ) hGD hsum
      (fun i ↦ ?_) ?_ (fun z hz ↦ ?_) ?_
    · rw [hpkp, hsig, sigBytes_value hR20 hcv i.2]
      exact hchains i i.2
    · rw [hpkp]
      rw [xNodeVal, ite_eq_left (by decide)]
      exact hleaf
    · rw [hpkp, hsig, sigBytes_sibling hR20 hcv hsb hz]
      exact hnodes z hz
    · rw [hpkroot]
      exact hroot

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
  obtain ⟨h, rn, e, he, hw, ho, hrn, hhis, hout⟩ := xmssRef_out_gen hs
  obtain ⟨hr, hp, hm⟩ := xHintOf_bytes hw ho
  have hrn' : xRn ρ = rn := by
    have : xRn ρ = kToNat (K.ofBits rn) := by simp only [xRn, hw.r]; rfl
    rw [this, kToNat_ofBits, Nat.mod_eq_of_lt (by omega)]
  have hidx : (xIndexOf ρ).val = e := by
    have : kToNat ((ρ (.his 0)).limb 0) = e := by
      rw [hhis]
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
