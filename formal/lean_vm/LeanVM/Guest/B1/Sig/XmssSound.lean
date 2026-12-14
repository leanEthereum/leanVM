/-
  LeanVM.Guest.B1.Sig.XmssSound

  `verify_lean_xmss` is sound: commands that hold make the claim's five cells at `signer` the cells of
  a claim some signature verifies, at some leaf index.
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

`xmssRef_sound`: when the reference commands hold of the names' words `ρ`, there are a claim `cl`,
a leaf index `e` and a signature `sig` such that the five words at `signer` are the cells of the
claim's bytes (`cellsOfBytes`, `Statement/LeanVmGuestProver.lean`) and `sig` verifies the claim at
`e` with Keccak-256. The pieces are the prologue (`xPrologue_sound`: the claim's cells), the
windows (`xWindows_sound`: the leaf index and the path), the groups (`xGroups_digest`,
`xGroups_chains`: the codeword and the chains), the key (`xKey_sound`: the leaf) and the digest
(`xDigest_glue`); `xmss_verify_of_bytes` puts them together. The signature is read off the words:
the randomizer's twenty bytes, each chain's value (its hinted start, or at its top digit its end in
the grid), each node's sibling.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash LeanXmss HashSig
open LeanVM.Guest.Prover LeanVM.Node LeanVM.Guest.Value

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

/-- The signature's bytes: the randomizer, the chains' values, the siblings. -/
def sigBytes (R : List UInt8) (cv sb : ℕ → List UInt8) : List UInt8 :=
  R ++ (List.range 80).flatMap cv ++ (List.range 32).flatMap sb

theorem length_flatMap_range {f : ℕ → List UInt8} (hf : ∀ i, (f i).length = 20) (n : ℕ) :
    ((List.range n).flatMap f).length = 20 * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [hf]; omega

theorem sigBytes_length {R : List UInt8} (hR : R.length = 20) {cv sb : ℕ → List UInt8}
    (hc : ∀ i, (cv i).length = 20) (hs : ∀ i, (sb i).length = 20) :
    (sigBytes R cv sb).length = 2260 := by
  simp [sigBytes, hR, length_flatMap_range hc, length_flatMap_range hs]

theorem sigBytes_value {R : List UInt8} (hR : R.length = 20) {cv sb : ℕ → List UInt8}
    (hc : ∀ i, (cv i).length = 20) {i : ℕ} (hi : i < 80) :
    (((sigBytes R cv sb).drop (20 + 20 * i)).take 20) = cv i := by
  have hA := length_flatMap_range hc 80
  rw [sigBytes, List.append_assoc, show 20 + 20 * i = R.length + 20 * i by omega, drop_len_add,
    List.drop_append_of_le_length (by rw [hA]; omega),
    List.take_append_of_le_length (by rw [List.length_drop, hA]; omega)]
  exact flatMap_chunk hc hi

theorem sigBytes_sibling {R : List UInt8} (hR : R.length = 20) {cv sb : ℕ → List UInt8}
    (hc : ∀ i, (cv i).length = 20) (hs : ∀ i, (sb i).length = 20) {z : ℕ} (hz : z < 32) :
    (((sigBytes R cv sb).drop (1620 + 20 * z)).take 20) = sb z := by
  have hA := length_flatMap_range hc 80
  rw [sigBytes, show 1620 + 20 * z = (R ++ (List.range 80).flatMap cv).length + 20 * z by
    simp [hR, hA], drop_len_add]
  exact flatMap_chunk hs hz

/-! ## The theorem -/

theorem hint_claimCells_limb2 (h : Hint) : ∀ c ∈ h.claimCells, c.limb 2 = 0 := by
  intro c hc
  simp only [Hint.claimCells, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **`verify_lean_xmss` is sound**: commands that hold make the five words at `signer` the cells
of a claim that a signature verifies, at some leaf index. -/
theorem xmssRef_sound {rd : Reader} {ρ : XName → E} (hs : Cmd.SatList rd ρ xmssRef) :
    ∃ (cl : LeanXmssClaim) (e : LeafIndex) (sig : Signature),
      (∀ i < 5, LoadHolds rd (ρ .signer) i ((cellsOfBytes (LeanXmssClaim.bytes cl)).getD i 0)) ∧
        verifyWithKeccak cl.1 e cl.2 sig = true := by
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
  let sigL := sigBytes (cellBytes (ρ (.rnd 0)) ++ leBytes rn 4) cv sb
  have hsigL : sigL.length = 2260 := sigBytes_length hR20 hcv hsb
  let pkL := h.rootBytes ++ h.pBytes
  have hpkL : pkL.length = 40 := by simp [pkL, length_rootBytes, length_pBytes]
  let pk : PublicKey := ⟨⟨pkL.toArray, by simpa using hpkL⟩⟩
  let msg : Message := ⟨⟨h.msgBytes.toArray, by simpa using length_msgBytes h⟩⟩
  let sig : Signature := ⟨⟨sigL.toArray, by simpa [signatureByteCount, chainCount, logLifetime] using hsigL⟩⟩
  have hpk : pk.bytes.toList = pkL := by simp [pk]
  have hmsg : msg.bytes.toList = h.msgBytes := by simp [msg]
  have hsig : sig.bytes.toList = sigL := by simp [sig]
  have hpkroot : pk.bytes.toList.take 20 = h.rootBytes := by
    rw [hpk]; exact List.take_left' (length_rootBytes h)
  have hpkp : pk.bytes.toList.drop 20 = h.pBytes := by
    rw [hpk]; exact List.drop_left' (length_rootBytes h)
  have hsigR : sig.bytes.toList.take 20 = cellBytes (ρ (.rnd 0)) ++ leBytes rn 4 := by
    rw [hsig]
    simp only [sigL, sigBytes, List.append_assoc]
    exact List.take_left' hR20
  have hcl : LeanXmssClaim.bytes (pk, msg) = h.rootBytes ++ h.pBytes ++ h.msgBytes := by
    simp only [LeanXmssClaim.bytes, claimBytes, hpkroot, hpkp, hmsg]
  refine ⟨(pk, msg), ⟨e, by simpa [lifetime, logLifetime] using he⟩, sig, ?_, ?_⟩
  · intro i hi
    rw [hcl, ← Hint.claimCells_bytes ho, cellsOfBytes_cellsBytes _ (hint_claimCells_limb2 h)]
    exact hload i hi
  · have hk : e < lifetime := by simpa [lifetime, logLifetime] using he
    have hGD : D = kHash (xDigestInput (sig.bytes.toList.take 20) (pk.bytes.toList.drop 20)
        (pk.bytes.toList.take 20) msg e) := by
      rw [hsigR, hpkp, hpkroot]
      exact xDigest_glue hw ho hrn he hhis (P := pk.fields.parameter) (root := pk.fields.root)
        (msg := msg) (by rw [pk_parameter_bytes, hpkp]) (by rw [pk_root_bytes, hpkroot]) hmsg
        (k := ⟨e, hk⟩) rfl hD
    have hleaf := xKey_sound ho hw he hhis hg0 hg1 h0 h1 (ends := xChainEnd ρ)
      (fun i hi ↦ by simp [xChainEnd, hi]) (fun i h2 h80 ↦ by simp [xChainEnd]; omega) hKey
    refine xmss_verify_of_bytes pk ⟨e, hk⟩ msg sig D (fun i ↦ xChainEnd ρ i) (xNodeVal ρ) hGD hsum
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

end
end LeanVM.Guest.B1.Sig
