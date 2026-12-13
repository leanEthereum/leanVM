/-
  LeanVM.Guest.ClaimCells

  A claim as the guest holds it: five cells, the `80` bytes its list hashes (`claimBytes`), and the
  claim read back from them.
-/

module

public import Statement.LeanVmGuestProver
import Common.Lanes
import LeanVM.Parameters.Field
import Mathlib.Tactic.IntervalCases

/-!
# A claim's five cells

The guest holds a leanXMSS or leanSPHINCS claim as five cells, the `80` bytes its list hashes
(`LeanXmssClaim.bytes`, `LeanSphincsClaim.bytes`), sixteen bytes a cell, limb `0` the first eight,
little-endian, limb `2` zero. The only fixed bytes are cell `4`'s high limb, zero (`Canonical`, with
every cell's limb `2`), so five cells are a claim's exactly when those limbs are zero.

* `claimOfBytes`, `cellBytes`: `80` bytes as five cells and back (`cellBytes_claimOfBytes`).
* `LeanXmssClaim.toClaim`, `LeanSphincsClaim.toClaim`: a claim's cells.
* `LeanXmssClaim.ofBytes`, `LeanXmssClaim.ofClaim` and leanSPHINCS's: the claim read back from its
  bytes or its cells (`ofClaim_toClaim`, and `toClaim_ofClaim` for canonical cells).
-/

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.RpmVcv

@[expose] public section

/-- **A claim as the guest holds it**: five cells, the `80` bytes its list hashes. -/
abbrev Claim : Type := Vector E 5

/-- `80` bytes as five cells, sixteen bytes a cell, limb `0` the first eight, little-endian, limb `2`
zero. -/
def claimOfBytes (bytes : List UInt8) : Claim :=
  Vector.ofFn fun i ↦ E.ofLimbs (K.ofLane (littleEndianLane bytes (2 * i.val)))
    (K.ofLane (littleEndianLane bytes (2 * i.val + 1))) 0

/-- A claim's `80` bytes, its cells' limbs `0` and `1`. -/
def cellBytes (c : Claim) : List UInt8 := c.toList.flatMap fun x ↦ K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1)

/-- A leanXMSS claim's cells. -/
def LeanXmssClaim.toClaim (c : LeanXmssClaim) : Claim := claimOfBytes c.bytes

/-- A leanSPHINCS claim's cells. -/
def LeanSphincsClaim.toClaim (c : LeanSphincsClaim) : Claim := claimOfBytes c.bytes

/-- Where `claimBytes` puts the root's byte `k`. -/
def claimRootAt (k : Nat) : Nat := if k < 12 then 20 + k else if k < 14 then k - 12 else 54 + k

/-- Where `claimBytes` puts the message's byte `k`, the message split at byte `s`. -/
def claimMsgAt (s k : Nat) : Nat := if k < s then 64 - s + k else if k < 32 then 32 + k - s else 32 + k

/-- **The leanXMSS claim of `80` bytes** (`LeanXmssClaim.bytes`): its key `root ‖ P`, its message
split at byte `30`. -/
def LeanXmssClaim.ofBytes (b : List UInt8) : LeanXmssClaim :=
  (⟨Vector.ofFn fun k ↦ b.getD (if k.val < 18 then claimRootAt k else k - 16) 0⟩,
    ⟨Vector.ofFn fun k ↦ b.getD (claimMsgAt 30 k) 0⟩)

/-- **The leanSPHINCS claim of `80` bytes** (`LeanSphincsClaim.bytes`): its key `P ‖ root`, its
message split at byte `32`. -/
def LeanSphincsClaim.ofBytes (b : List UInt8) : LeanSphincsClaim :=
  (⟨Vector.ofFn fun k ↦ b.getD (if k.val < 18 then k + 2 else claimRootAt (k - 18)) 0⟩,
    ⟨Vector.ofFn fun k ↦ b.getD (claimMsgAt 32 k) 0⟩)

/-- The leanXMSS claim of five cells. -/
def LeanXmssClaim.ofClaim (c : Claim) : LeanXmssClaim := LeanXmssClaim.ofBytes (cellBytes c)

/-- The leanSPHINCS claim of five cells. -/
def LeanSphincsClaim.ofClaim (c : Claim) : LeanSphincsClaim := LeanSphincsClaim.ofBytes (cellBytes c)

/-- **Byte `j` of `claimBytes`** from its `P`, root and message bytes, the message split at byte `s`
(`getD_claimBytes`). -/
def claimByte (P R M : Nat → UInt8) (s j : Nat) : UInt8 :=
  if j < 2 then R (12 + j) else if j < 20 then P (j - 2) else if j < 32 then R (j - 20)
  else if j < 64 - s then M (s + (j - 32)) else if j < 64 then M (j - (64 - s))
  else if j < 68 then M (32 + (j - 64)) else if j < 72 then R (14 + (j - 68)) else 0

/-- Every cell's limb `2` is zero. -/
def TopsZero (c : Claim) : Prop := ∀ i : Fin 5, c[i].limb 2 = 0

/-- Cell 4's high limb and every limb `2` are zero: the five cells are a pair's (`toClaim_ofClaim`). -/
def Canonical (c : Claim) : Prop := c[4].limb 1 = 0 ∧ TopsZero c

end

/-! ## Bytes -/

public section

/-- An entry of `l ++ l'` is the entry of `l` below `l.length`, else the entry of `l'` shifted down. -/
theorem getD_app (l l' : List UInt8) (j : Nat) :
    (l ++ l').getD j 0 = if j < l.length then l.getD j 0 else l'.getD (j - l.length) 0 := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega)]

private theorem getD_drop (l : List UInt8) (s k : Nat) : (l.drop s).getD k 0 = l.getD (s + k) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem getD_take (l : List UInt8) (s k : Nat) :
    (l.take s).getD k 0 = if k < s then l.getD k 0 else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs <;> rfl

private theorem getD_zeros (n j : Nat) : (List.replicate n (0 : UInt8)).getD j 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl

private theorem getD_vector {n : Nat} (f : Fin n → UInt8) {k : Nat} (hk : k < n) :
    (Vector.ofFn f).toList.getD k 0 = f ⟨k, hk⟩ := by
  simp [List.getD_eq_getElem?_getD, hk]

private theorem getD_toList {n : Nat} (v : Vector UInt8 n) {k : Nat} (hk : k < n) :
    v.toList.getD k 0 = v[k] := by
  simp [List.getD_eq_getElem?_getD, hk]

private theorem ext_getD {l l' : List UInt8} (hl : l.length = 80) (hl' : l'.length = 80)
    (h : ∀ j < 80, l.getD j 0 = l'.getD j 0) : l = l' := by
  refine List.ext_getElem (hl.trans hl'.symm) fun j h1 h2 ↦ ?_
  have e := h j (by omega)
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at e

private theorem length_claimBytes {P R : List UInt8} (hP : P.length = 18) (hR : R.length = 18) {s : Nat}
    (hs : s ≤ 32) (m : HashSig.Message) : (claimBytes P R s m).length = 80 := by
  simp only [claimBytes, List.length_append, List.length_take, List.length_drop, List.length_replicate,
    Vector.length_toList, hP, hR]
  omega

/-- Three ranges of `k`, split without `omega` on a disjunction, which would use choice. -/
private theorem split3 (k a b : Nat) : k < a ∨ a ≤ k ∧ k < b ∨ b ≤ k := by
  rcases Nat.lt_or_ge k a with h1 | h1
  · exact Or.inl h1
  rcases Nat.lt_or_ge k b with h2 | h2
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr h2)

/-- Eight ranges of `j`, likewise. -/
private theorem split8 (j a1 a2 a3 a4 a5 a6 a7 : Nat) :
    j < a1 ∨ a1 ≤ j ∧ j < a2 ∨ a2 ≤ j ∧ j < a3 ∨ a3 ≤ j ∧ j < a4 ∨ a4 ≤ j ∧ j < a5 ∨ a5 ≤ j ∧ j < a6 ∨
      a6 ≤ j ∧ j < a7 ∨ a7 ≤ j := by
  rcases Nat.lt_or_ge j a1 with h1 | h1
  · exact Or.inl h1
  rcases split3 j a2 a3 with h | h | h
  · exact Or.inr (Or.inl ⟨h1, h⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  rcases split3 j a4 a5 with h' | h' | h'
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h'⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
  rcases split3 j a6 a7 with h'' | h'' | h''
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h', h''⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h''))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h''))))))

/-- Byte `j` of `claimBytes`, `claimByte`. -/
theorem getD_claimBytes {P R : List UInt8} (hP : P.length = 18) (hR : R.length = 18) {s : Nat}
    (hs : s ≤ 32) (m : HashSig.Message) (j : Nat) :
    (claimBytes P R s m).getD j 0 =
      claimByte (P.getD · 0) (R.getD · 0) (m.bytes.toList.getD · 0) s j := by
  simp only [claimBytes, getD_app, List.length_append, List.length_take, List.length_drop,
    Vector.length_toList, hP, hR, getD_drop, getD_take, getD_zeros, claimByte]
  rcases split8 j 2 20 32 (64 - s) 64 68 72 with h | h | h | h | h | h | h | h <;>
    simp (disch := omega) only [ite_eq_left, ite_eq_right] <;> exact congrArg (List.getD _ · 0) (by omega)

/-- `littleEndianLane` reads only its eight bytes. -/
private theorem leLane_congr {b b' : List UInt8} {i i' : Nat}
    (h : ∀ k < 8, b.getD (8 * i + k) 0 = b'.getD (8 * i' + k) 0) :
    littleEndianLane b i = littleEndianLane b' i' := by
  unfold littleEndianLane
  exact List.foldl_ext _ _ _ fun acc k hk ↦ by rw [h k (List.mem_range.mp hk)]

/-- A claim's cells' ten lanes. -/
private def claimLanes (c : Claim) : List UInt64 :=
  [(c[0].limb 0).lane, (c[0].limb 1).lane, (c[1].limb 0).lane, (c[1].limb 1).lane, (c[2].limb 0).lane,
    (c[2].limb 1).lane, (c[3].limb 0).lane, (c[3].limb 1).lane, (c[4].limb 0).lane, (c[4].limb 1).lane]

private theorem claim_eta (c : Claim) : c = #v[c[0], c[1], c[2], c[3], c[4]] :=
  Vector.ext fun i hi ↦ by interval_cases i <;> rfl

private theorem cellBytes_eq (c : Claim) : cellBytes c = lanesBytes (claimLanes c) := by
  conv_lhs => rw [claim_eta c]
  simp [cellBytes, claimLanes, K.toBytes, lanesBytes]

theorem length_cellBytes (c : Claim) : (cellBytes c).length = 80 := by
  rw [cellBytes_eq, length_lanesBytes]; rfl

theorem claimOfBytes_cellBytes {c : Claim} (h : TopsZero c) : claimOfBytes (cellBytes c) = c := by
  refine Vector.ext fun i hi ↦ ?_
  have h2 : c[i].limb 2 = 0 := h ⟨i, hi⟩
  rw [cellBytes_eq, claimOfBytes, Vector.getElem_ofFn, leLane_lanesBytes _ _ (by simp [claimLanes]; omega),
    leLane_lanesBytes _ _ (by simp [claimLanes]; omega), ← h2]
  interval_cases i <;> exact ofLimbs_limb _

theorem cellBytes_claimOfBytes {b : List UInt8} (h : b.length = 80) : cellBytes (claimOfBytes b) = b := by
  rw [cellBytes_eq]
  refine Eq.trans ?_ (lanesBytes_ofFn_leLane b 10 h)
  simp [claimLanes, claimOfBytes, List.ofFn_succ, E.limb]

theorem cellBytes_injective {c c' : Claim} (hc : TopsZero c) (hc' : TopsZero c')
    (h : cellBytes c = cellBytes c') : c = c' := by
  rw [← claimOfBytes_cellBytes hc, h, claimOfBytes_cellBytes hc']

/-- A canonical claim's bytes `72` to `80` are zero. -/
private theorem getD_cellBytes_high {c : Claim} (h : Canonical c) {j : Nat} (hj : 72 ≤ j) :
    (cellBytes c).getD j 0 = 0 := by
  by_cases hj' : j < 80
  · rw [cellBytes_eq, getD_lanesBytes _ _ (by simp [claimLanes]; omega)]
    have h9 : j / 8 = 9 := by omega
    simp only [h9, claimLanes, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [show c[4].limb 1 = 0 from h.1]
    rw [wordBytes_getD _ _ (by omega), show (0 : K).lane = 0 from rfl]
    simp
  · simp [List.getD_eq_getElem?_getD, length_cellBytes, show 80 ≤ j by omega]

/-- `claimOfBytes` of bytes whose last eight are zero is canonical. -/
private theorem canonical_claimOfBytes {b : List UInt8} (h : ∀ k < 8, b.getD (72 + k) 0 = 0) :
    Canonical (claimOfBytes b) := by
  refine ⟨?_, fun i ↦ by simp [claimOfBytes]⟩
  show K.ofLane (littleEndianLane b (2 * 4 + 1)) = K.ofLane 0
  congr 1
  exact (leLane_congr (b' := List.replicate 80 0) (i' := 9) fun k hk ↦ by
    rw [getD_zeros]; exact h k hk).trans (by decide)

theorem toList_claimOfBytes {b : List UInt8} (h : b.length = 80) :
    (claimOfBytes b).toList = LeanVM.Guest.Prover.cellsOfBytes b := by
  rw [LeanVM.Guest.Prover.cellsOfBytes, h]
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [claimOfBytes, Vector.toList_ofFn, List.getElem_ofFn, List.getElem_map, List.getElem_range,
    LeanVM.Guest.Prover.cellOfBytes]
  congr 2 <;> refine leLane_congr fun k hk ↦ ?_ <;> rw [getD_drop] <;> congr 1 <;> omega

/-- `claimBytes` keeps its pieces where `claimRootAt` and `claimMsgAt` read them. -/
private theorem claimBytes_root {P R : List UInt8} (hP : P.length = 18) (hR : R.length = 18) {s : Nat}
    (hs : s ≤ 32) (m : HashSig.Message) {k : Nat} (hk : k < 18) :
    (claimBytes P R s m).getD (claimRootAt k) 0 = R.getD k 0 := by
  rw [getD_claimBytes hP hR hs, claimByte, claimRootAt]
  rcases split3 k 12 14 with h | h | h <;>
    simp (disch := omega) only [ite_eq_left, ite_eq_right] <;> exact congrArg (List.getD _ · 0) (by omega)

private theorem claimBytes_p {P R : List UInt8} (hP : P.length = 18) (hR : R.length = 18) {s : Nat}
    (hs : s ≤ 32) (m : HashSig.Message) {k : Nat} (hk : k < 18) :
    (claimBytes P R s m).getD (k + 2) 0 = P.getD k 0 := by
  rw [getD_claimBytes hP hR hs, claimByte]
  simp (disch := omega) only [ite_eq_left, ite_eq_right]
  exact congrArg (List.getD _ · 0) (by omega)

private theorem claimBytes_msg {P R : List UInt8} (hP : P.length = 18) (hR : R.length = 18) {s : Nat}
    (hs : s ≤ 32) (m : HashSig.Message) {k : Nat} (hk : k < 36) :
    (claimBytes P R s m).getD (claimMsgAt s k) 0 = m.bytes.toList.getD k 0 := by
  rw [getD_claimBytes hP hR hs, claimByte, claimMsgAt]
  rcases split3 k s 32 with h | h | h <;>
    simp (disch := omega) only [ite_eq_left, ite_eq_right] <;> exact congrArg (List.getD _ · 0) (by omega)

/-- `80` bytes whose last eight are zero are `claimBytes` of the pieces read from them. -/
private theorem claimBytes_read {b : List UInt8} (hb : b.length = 80) (hz : ∀ j, 72 ≤ j → b.getD j 0 = 0)
    {P R : List UInt8} (hP : P.length = 18) (hR : R.length = 18) {s : Nat} (hs : s ≤ 32)
    (m : HashSig.Message) (hPb : ∀ k < 18, P.getD k 0 = b.getD (k + 2) 0)
    (hRb : ∀ k < 18, R.getD k 0 = b.getD (claimRootAt k) 0)
    (hmb : ∀ k < 36, m.bytes.toList.getD k 0 = b.getD (claimMsgAt s k) 0) :
    claimBytes P R s m = b := by
  refine ext_getD (length_claimBytes hP hR hs m) hb fun j hj ↦ ?_
  rw [getD_claimBytes hP hR hs]
  unfold claimByte
  rcases split8 j 2 20 32 (64 - s) 64 68 72 with h | h | h | h | h | h | h | h <;>
    simp (disch := omega) only [ite_eq_left, ite_eq_right, hPb, hRb, hmb, claimRootAt, claimMsgAt] <;>
    first | exact (hz j h).symm | exact congrArg (List.getD _ · 0) (by omega)

/-! ## leanXMSS -/

private theorem xmss_bytes (c : LeanXmssClaim) :
    c.bytes = claimBytes (c.1.bytes.toList.drop 18) (c.1.bytes.toList.take 18) 30 c.2 := rfl

theorem LeanXmssClaim.length_bytes (c : LeanXmssClaim) : c.bytes.length = 80 :=
  length_claimBytes (by simp) (by simp) (by omega) _

theorem LeanXmssClaim.ofBytes_bytes (c : LeanXmssClaim) : LeanXmssClaim.ofBytes c.bytes = c := by
  obtain ⟨⟨key⟩, ⟨m⟩⟩ := c
  simp only [LeanXmssClaim.ofBytes, Prod.mk.injEq, LeanXmss.PublicKey.mk.injEq, HashSig.Message.mk.injEq]
  constructor
  · refine Vector.ext fun k hk ↦ ?_
    rw [Vector.getElem_ofFn, xmss_bytes]
    by_cases h : k < 18
    · rw [ite_eq_left h, claimBytes_root (by simp) (by simp) (by omega) _ h, getD_take, ite_eq_left h, getD_toList _ hk]
    · rw [ite_eq_right h, show k - 16 = (k - 18) + 2 by omega, claimBytes_p (by simp) (by simp) (by omega) _ (by omega),
        getD_drop, show 18 + (k - 18) = k by omega, getD_toList _ hk]
  · exact Vector.ext fun k hk ↦ by
      rw [Vector.getElem_ofFn, xmss_bytes, claimBytes_msg (by simp) (by simp) (by omega) _ hk, getD_toList _ hk]

theorem LeanXmssClaim.bytes_injective : Function.Injective LeanXmssClaim.bytes := fun c c' h ↦ by
  have hb : ∀ j, (claimBytes (c.1.bytes.toList.drop 18) (c.1.bytes.toList.take 18) 30 c.2).getD j 0 =
      (claimBytes (c'.1.bytes.toList.drop 18) (c'.1.bytes.toList.take 18) 30 c'.2).getD j 0 := fun j ↦ by
    rw [← xmss_bytes, ← xmss_bytes, h]
  have hk : c.1.bytes = c'.1.bytes := Vector.ext fun k hk ↦ by
    by_cases h18 : k < 18
    · have e := hb (claimRootAt k)
      rwa [claimBytes_root (by simp) (by simp) (by omega) _ h18, claimBytes_root (by simp) (by simp) (by omega) _ h18,
        getD_take, getD_take, ite_eq_left h18, ite_eq_left h18, getD_toList _ hk, getD_toList _ hk] at e
    · have e := hb (k - 18 + 2)
      rwa [claimBytes_p (by simp) (by simp) (by omega) _ (by omega),
        claimBytes_p (by simp) (by simp) (by omega) _ (by omega), getD_drop, getD_drop,
        show 18 + (k - 18) = k by omega, getD_toList _ hk, getD_toList _ hk] at e
  have hm : c.2.bytes = c'.2.bytes := Vector.ext fun k hk ↦ by
    have e := hb (claimMsgAt 30 k)
    rwa [claimBytes_msg (by simp) (by simp) (by omega) _ hk, claimBytes_msg (by simp) (by simp) (by omega) _ hk,
      getD_toList _ hk, getD_toList _ hk] at e
  obtain ⟨⟨k⟩, ⟨m⟩⟩ := c
  obtain ⟨⟨k'⟩, ⟨m'⟩⟩ := c'
  dsimp only at hk hm
  subst hk hm
  rfl

theorem LeanXmssClaim.cellBytes_toClaim (c : LeanXmssClaim) : cellBytes c.toClaim = c.bytes :=
  cellBytes_claimOfBytes c.length_bytes

theorem LeanXmssClaim.ofClaim_toClaim (c : LeanXmssClaim) : LeanXmssClaim.ofClaim c.toClaim = c := by
  rw [LeanXmssClaim.ofClaim, LeanXmssClaim.cellBytes_toClaim, LeanXmssClaim.ofBytes_bytes]

theorem LeanXmssClaim.toClaim_injective : Function.Injective LeanXmssClaim.toClaim := fun c c' h ↦ by
  rw [← LeanXmssClaim.ofClaim_toClaim c, h, LeanXmssClaim.ofClaim_toClaim]

theorem LeanXmssClaim.canonical_toClaim (c : LeanXmssClaim) : Canonical c.toClaim :=
  canonical_claimOfBytes fun k hk ↦ by
    rw [xmss_bytes, getD_claimBytes (by simp) (by simp) (by omega), claimByte]
    simp (disch := omega) only [ite_eq_right]

theorem LeanXmssClaim.bytes_ofClaim {c : Claim} (h : Canonical c) :
    (LeanXmssClaim.ofClaim c).bytes = cellBytes c := by
  rw [xmss_bytes]
  refine claimBytes_read (length_cellBytes c) (fun j hj ↦ getD_cellBytes_high h hj) (by simp) (by simp)
    (by omega) _ (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · rw [getD_drop, LeanXmssClaim.ofClaim, LeanXmssClaim.ofBytes, getD_vector _ (by omega)]
    simp only [show ¬18 + k < 18 by omega, ite_false]
    exact congrArg (List.getD _ · 0) (by omega)
  · rw [getD_take, ite_eq_left hk, LeanXmssClaim.ofClaim, LeanXmssClaim.ofBytes, getD_vector _ (by omega)]
    simp only [hk, ite_true]
  · rw [LeanXmssClaim.ofClaim, LeanXmssClaim.ofBytes, getD_vector _ hk]

theorem LeanXmssClaim.toClaim_ofClaim {c : Claim} (h : Canonical c) :
    (LeanXmssClaim.ofClaim c).toClaim = c := by
  rw [LeanXmssClaim.toClaim, LeanXmssClaim.bytes_ofClaim h, claimOfBytes_cellBytes h.2]

theorem LeanXmssClaim.toList_toClaim (c : LeanXmssClaim) :
    c.toClaim.toList = LeanVM.Guest.Prover.cellsOfBytes c.bytes :=
  toList_claimOfBytes c.length_bytes

/-! ## leanSPHINCS -/

private theorem sphincs_bytes (c : LeanSphincsClaim) :
    c.bytes = claimBytes (c.1.bytes.toList.take 18) (c.1.bytes.toList.drop 18) 32 c.2 := rfl

theorem LeanSphincsClaim.length_bytes (c : LeanSphincsClaim) : c.bytes.length = 80 :=
  length_claimBytes (by simp) (by simp) (by omega) _

theorem LeanSphincsClaim.ofBytes_bytes (c : LeanSphincsClaim) : LeanSphincsClaim.ofBytes c.bytes = c := by
  obtain ⟨⟨key⟩, ⟨m⟩⟩ := c
  simp only [LeanSphincsClaim.ofBytes, Prod.mk.injEq, Sphincs.PublicKey.mk.injEq, HashSig.Message.mk.injEq]
  constructor
  · refine Vector.ext fun k hk ↦ ?_
    rw [Vector.getElem_ofFn, sphincs_bytes]
    by_cases h : k < 18
    · rw [ite_eq_left h, claimBytes_p (by simp) (by simp) (by omega) _ h, getD_take, ite_eq_left h, getD_toList _ hk]
    · rw [ite_eq_right h, claimBytes_root (by simp) (by simp) (by omega) _ (by omega), getD_drop,
        show 18 + (k - 18) = k by omega, getD_toList _ hk]
  · exact Vector.ext fun k hk ↦ by
      rw [Vector.getElem_ofFn, sphincs_bytes, claimBytes_msg (by simp) (by simp) (by omega) _ hk,
        getD_toList _ hk]

theorem LeanSphincsClaim.bytes_injective : Function.Injective LeanSphincsClaim.bytes := fun c c' h ↦ by
  have hb : ∀ j, (claimBytes (c.1.bytes.toList.take 18) (c.1.bytes.toList.drop 18) 32 c.2).getD j 0 =
      (claimBytes (c'.1.bytes.toList.take 18) (c'.1.bytes.toList.drop 18) 32 c'.2).getD j 0 := fun j ↦ by
    rw [← sphincs_bytes, ← sphincs_bytes, h]
  have hk : c.1.bytes = c'.1.bytes := Vector.ext fun k hk ↦ by
    by_cases h18 : k < 18
    · have e := hb (k + 2)
      rwa [claimBytes_p (by simp) (by simp) (by omega) _ h18, claimBytes_p (by simp) (by simp) (by omega) _ h18,
        getD_take, getD_take, ite_eq_left h18, ite_eq_left h18, getD_toList _ hk, getD_toList _ hk] at e
    · have e := hb (claimRootAt (k - 18))
      rwa [claimBytes_root (by simp) (by simp) (by omega) _ (by omega),
        claimBytes_root (by simp) (by simp) (by omega) _ (by omega), getD_drop, getD_drop,
        show 18 + (k - 18) = k by omega, getD_toList _ hk, getD_toList _ hk] at e
  have hm : c.2.bytes = c'.2.bytes := Vector.ext fun k hk ↦ by
    have e := hb (claimMsgAt 32 k)
    rwa [claimBytes_msg (by simp) (by simp) (by omega) _ hk, claimBytes_msg (by simp) (by simp) (by omega) _ hk,
      getD_toList _ hk, getD_toList _ hk] at e
  obtain ⟨⟨k⟩, ⟨m⟩⟩ := c
  obtain ⟨⟨k'⟩, ⟨m'⟩⟩ := c'
  dsimp only at hk hm
  subst hk hm
  rfl

theorem LeanSphincsClaim.cellBytes_toClaim (c : LeanSphincsClaim) : cellBytes c.toClaim = c.bytes :=
  cellBytes_claimOfBytes c.length_bytes

theorem LeanSphincsClaim.ofClaim_toClaim (c : LeanSphincsClaim) :
    LeanSphincsClaim.ofClaim c.toClaim = c := by
  rw [LeanSphincsClaim.ofClaim, LeanSphincsClaim.cellBytes_toClaim, LeanSphincsClaim.ofBytes_bytes]

theorem LeanSphincsClaim.toClaim_injective : Function.Injective LeanSphincsClaim.toClaim := fun c c' h ↦ by
  rw [← LeanSphincsClaim.ofClaim_toClaim c, h, LeanSphincsClaim.ofClaim_toClaim]

theorem LeanSphincsClaim.canonical_toClaim (c : LeanSphincsClaim) : Canonical c.toClaim :=
  canonical_claimOfBytes fun k hk ↦ by
    rw [sphincs_bytes, getD_claimBytes (by simp) (by simp) (by omega), claimByte]
    simp (disch := omega) only [ite_eq_right]

theorem LeanSphincsClaim.bytes_ofClaim {c : Claim} (h : Canonical c) :
    (LeanSphincsClaim.ofClaim c).bytes = cellBytes c := by
  rw [sphincs_bytes]
  refine claimBytes_read (length_cellBytes c) (fun j hj ↦ getD_cellBytes_high h hj) (by simp) (by simp)
    (by omega) _ (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · rw [getD_take, ite_eq_left hk, LeanSphincsClaim.ofClaim, LeanSphincsClaim.ofBytes, getD_vector _ (by omega)]
    simp only [hk, ite_true]
  · rw [getD_drop, LeanSphincsClaim.ofClaim, LeanSphincsClaim.ofBytes, getD_vector _ (by omega)]
    simp only [show ¬18 + k < 18 by omega, ite_false, show 18 + k - 18 = k by omega]
  · rw [LeanSphincsClaim.ofClaim, LeanSphincsClaim.ofBytes, getD_vector _ hk]

theorem LeanSphincsClaim.toClaim_ofClaim {c : Claim} (h : Canonical c) :
    (LeanSphincsClaim.ofClaim c).toClaim = c := by
  rw [LeanSphincsClaim.toClaim, LeanSphincsClaim.bytes_ofClaim h, claimOfBytes_cellBytes h.2]

theorem LeanSphincsClaim.toList_toClaim (c : LeanSphincsClaim) :
    c.toClaim.toList = LeanVM.Guest.Prover.cellsOfBytes c.bytes :=
  toList_claimOfBytes c.length_bytes

end

end LeanVM.Node
