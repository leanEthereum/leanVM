/-
  LeanVM.Guest.ClaimCells

  A claim as the guest holds it: five cells, the `80` bytes its list hashes (`claimBytes`), and the
  claim read back from them. A leanPCS statement's `48` bytes.
-/

module

public import Spec.Guest.Prover
import Common.Lanes
import LeanVM.Parameters.Field
import Mathlib.Tactic.IntervalCases

/-!
# A claim's five cells

The guest holds a leanXMSS or leanSPHINCS claim as five cells, the `80` bytes its list hashes
(`LeanXmssClaim.bytes`, `LeanSphincsClaim.bytes`: the root, `P`, the message), sixteen bytes a cell,
limb `0` the first eight, little-endian, limb `2` zero. Every byte is a claim's, so five cells are a
claim's exactly when their limbs `2` are zero (`Canonical`).

* `claimOfBytes`, `cellBytes`: `80` bytes as five cells and back (`cellBytes_claimOfBytes`).
* `LeanXmssClaim.toClaim`, `LeanSphincsClaim.toClaim`: a claim's cells.
* `LeanXmssClaim.ofBytes`, `LeanXmssClaim.ofClaim` and leanSPHINCS's: the claim read back from its
  bytes or its cells (`ofClaim_toClaim`), both schemes' key `P ‖ root` (`keyOfBytes`).
* `length_pcsStatementBytes`, `pcsStatementBytes_injective`: the `48` bytes a leanPCS statement's
  list hashes (`pcsStatementBytes`) determine it.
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

/-- `n` bytes as a vector, zero past the list's end. -/
def bytesVector (n : Nat) (bytes : List UInt8) : Vector UInt8 n :=
  Vector.ofFn fun i ↦ bytes.getD i 0

/-- **A key of a claim's `80` bytes** `root ‖ P ‖ M` (`claimBytes`): `P ‖ root`, the bytes `20` to
`39` then `0` to `19`. -/
def keyOfBytes (b : List UInt8) : Vector UInt8 40 :=
  bytesVector 40 ((b.drop 20).take 20 ++ b.take 20)

/-- **The leanXMSS claim of `80` bytes** (`LeanXmssClaim.bytes`): its key `keyOfBytes`, its message
the last `40`. -/
def LeanXmssClaim.ofBytes (b : List UInt8) : LeanXmssClaim :=
  (⟨keyOfBytes b⟩, ⟨bytesVector 40 (b.drop 40)⟩)

/-- **The leanSPHINCS claim of `80` bytes** (`LeanSphincsClaim.bytes`): its key `keyOfBytes`, its
message the last `40`. -/
def LeanSphincsClaim.ofBytes (b : List UInt8) : LeanSphincsClaim :=
  (⟨keyOfBytes b⟩, ⟨bytesVector 40 (b.drop 40)⟩)

/-- The leanXMSS claim of five cells. -/
def LeanXmssClaim.ofClaim (c : Claim) : LeanXmssClaim := LeanXmssClaim.ofBytes (cellBytes c)

/-- The leanSPHINCS claim of five cells. -/
def LeanSphincsClaim.ofClaim (c : Claim) : LeanSphincsClaim := LeanSphincsClaim.ofBytes (cellBytes c)

/-- Every cell's limb `2` is zero: the five cells are a claim's. -/
def Canonical (c : Claim) : Prop := ∀ i : Fin 5, c[i].limb 2 = 0

end

/-! ## Bytes -/

public section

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

theorem claimOfBytes_cellBytes {c : Claim} (h : Canonical c) : claimOfBytes (cellBytes c) = c := by
  refine Vector.ext fun i hi ↦ ?_
  have h2 : c[i].limb 2 = 0 := h ⟨i, hi⟩
  rw [cellBytes_eq, claimOfBytes, Vector.getElem_ofFn, leLane_lanesBytes _ _ (by simp [claimLanes]; omega),
    leLane_lanesBytes _ _ (by simp [claimLanes]; omega), ← h2]
  interval_cases i <;> exact ofLimbs_limb _

theorem cellBytes_claimOfBytes {b : List UInt8} (h : b.length = 80) : cellBytes (claimOfBytes b) = b := by
  rw [cellBytes_eq]
  refine Eq.trans ?_ (lanesBytes_ofFn_leLane b 10 h)
  simp [claimLanes, claimOfBytes, List.ofFn_succ, E.limb]

theorem cellBytes_injective {c c' : Claim} (hc : Canonical c) (hc' : Canonical c')
    (h : cellBytes c = cellBytes c') : c = c' := by
  rw [← claimOfBytes_cellBytes hc, h, claimOfBytes_cellBytes hc']

theorem canonical_claimOfBytes (b : List UInt8) : Canonical (claimOfBytes b) := fun i ↦ by
  simp [claimOfBytes]

theorem toList_claimOfBytes {b : List UInt8} (h : b.length = 80) :
    (claimOfBytes b).toList = LeanVM.Guest.Prover.cellsOfBytes b := by
  rw [LeanVM.Guest.Prover.cellsOfBytes, h]
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [claimOfBytes, Vector.toList_ofFn, List.getElem_ofFn, List.getElem_map, List.getElem_range,
    LeanVM.Guest.Prover.cellOfBytes]
  congr 2 <;> refine leLane_congr fun k hk ↦ ?_ <;> simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] <;>
    congr 2 <;> omega

/-- A vector of a list's first bytes. -/
theorem toList_bytesVector {n : Nat} {l : List UInt8} (h : n ≤ l.length) :
    (bytesVector n l).toList = l.take n := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
  have hi : i < l.length := by simp at h2; omega
  simp [bytesVector, List.getD_eq_getElem?_getD, hi]

/-- `Array.ofFn`'s loop, element by element: the entries `acc` holds, then `g`'s. Proved without
`simp` lemmas or `omega` goals that use choice, which `Array.getElem_ofFn` does: the binding of the
statement digest rests on `propext` and `Quot.sound` alone. -/
private theorem ofFn_go_getElem? (g : Nat → UInt8) (n : Nat) :
    ∀ (i : Nat) (acc : Array UInt8) (h : i ≤ n), acc.size + i = n → ∀ k,
      (Array.ofFn.go (fun j : Fin n ↦ g j.val) acc i h)[k]? =
        if k < n then (if k < acc.size then acc[k]? else some (g k)) else none := by
  intro i
  induction i with
  | zero =>
    intro acc h hs k
    rw [Array.ofFn.go]
    rcases Nat.lt_or_ge k n with hk | hk
    · have h1 : k < acc.size := by omega
      simp only [hk, h1, ↓reduceIte]
    · have h1 : ¬ k < n := by omega
      simp only [h1, ↓reduceIte]
      exact Array.getElem?_eq_none (by omega)
  | succ i ih =>
    intro acc h hs k
    rw [Array.ofFn.go, ih _ _ (by rw [Array.size_push]; omega)]
    rcases Nat.lt_or_ge k n with hk | hk
    · simp only [hk, ↓reduceIte, Array.size_push]
      rcases Nat.lt_or_ge k acc.size with h1 | h1
      · have h2 : k < acc.size + 1 := by omega
        simp only [h1, h2, ↓reduceIte]
        rw [Array.getElem?_push_lt h1, Array.getElem?_eq_getElem h1]
      · have h1' : ¬ k < acc.size := by omega
        simp only [h1', ↓reduceIte]
        rcases Nat.eq_or_lt_of_le h1 with h3 | h3
        · have h2 : k < acc.size + 1 := by omega
          simp only [h2, ↓reduceIte]
          subst h3
          rw [Array.getElem?_push_size]
          congr 2
          omega
        · have h2 : ¬ k < acc.size + 1 := by omega
          simp only [h2, ↓reduceIte]
    · have h1 : ¬ k < n := by omega
      simp only [h1, ↓reduceIte]

/-- Entry `k` of `bytesVector n l`, as `getElem_ofFn` gives it, without choice. -/
theorem getElem_bytesVector {n : Nat} (l : List UInt8) {k : Nat} (hk : k < n) :
    (bytesVector n l)[k] = l.getD k 0 := by
  have h := ofFn_go_getElem? (fun i ↦ l.getD i 0) n n (Array.emptyWithCapacity n) (Nat.le_refl n)
    (Nat.zero_add n) k
  have hz : ¬ k < (Array.emptyWithCapacity (α := UInt8) n).size := Nat.not_lt_zero k
  have h2 : (bytesVector n l).toArray[k]? = some (l.getD k 0) := by
    show (Array.ofFn.go (fun j : Fin n ↦ l.getD j.val 0) (Array.emptyWithCapacity n) n
      (Nat.le_refl n))[k]? = _
    rw [h]
    simp only [hk, hz, ↓reduceIte]
  rw [Vector.getElem?_toArray, Vector.getElem?_eq_getElem hk] at h2
  exact Option.some.inj h2

/-- A vector's bytes read back. -/
theorem bytesVector_toList {n : Nat} (v : Vector UInt8 n) : bytesVector n v.toList = v := by
  refine Vector.ext fun i hi ↦ ?_
  rw [getElem_bytesVector _ hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
  simp

/-- Three consecutive pieces of `20`, `20` and any number of bytes, read back. -/
private theorem split3 {D T M : List UInt8} (hD : D.length = 20) (hT : T.length = 20) :
    (D ++ T ++ M).take 20 = D ∧ ((D ++ T ++ M).drop 20).take 20 = T ∧ (D ++ T ++ M).drop 40 = M := by
  rw [List.append_assoc]
  refine ⟨List.take_left' hD, ?_, ?_⟩
  · rw [List.drop_left' hD, List.take_left' hT]
  · rw [show 40 = D.length + T.length by omega, ← List.drop_drop, List.drop_left, List.drop_left]

/-- A key `P ‖ root` and a message read back from their claim's bytes `root ‖ P ‖ M`. -/
private theorem ofBytes_claimBytes (k : Vector UInt8 40) (m : HashSig.Message) :
    keyOfBytes (claimBytes (k.toList.drop 20) (k.toList.take 20) m) = k ∧
      bytesVector 40 ((claimBytes (k.toList.drop 20) (k.toList.take 20) m).drop 40) = m.bytes := by
  have hk : k.toList.length = 40 := by simp
  obtain ⟨h1, h2, h3⟩ := split3 (M := m.bytes.toList) (D := k.toList.drop 20) (T := k.toList.take 20)
    (by simp [hk]) (by simp [hk])
  rw [keyOfBytes, claimBytes, h1, h2, h3, List.take_append_drop, bytesVector_toList, bytesVector_toList]
  exact ⟨rfl, rfl⟩

/-- `80` bytes `root ‖ P ‖ M` are the bytes of the key and the message read from them. -/
private theorem claimBytes_ofBytes {b : List UInt8} (hl : b.length = 80) :
    claimBytes ((keyOfBytes b).toList.drop 20) ((keyOfBytes b).toList.take 20)
      ⟨bytesVector 40 (b.drop 40)⟩ = b := by
  have h20 : ((b.drop 20).take 20).length = 20 := by simp [hl]
  rw [claimBytes, keyOfBytes]
  simp only
  rw [toList_bytesVector (by simp [hl]), toList_bytesVector (by simp [hl]), List.take_of_length_le (by simp [hl]),
    List.drop_left' h20, List.take_left' h20, List.take_of_length_le (l := b.drop 40) (by simp; omega),
    List.append_assoc, show b.drop 40 = (b.drop 20).drop 20 by simp [List.drop_drop], List.take_append_drop,
    List.take_append_drop]

/-! ## leanXMSS -/

theorem LeanXmssClaim.length_bytes (c : LeanXmssClaim) : c.bytes.length = 80 := by
  simp [LeanXmssClaim.bytes, claimBytes]

theorem LeanXmssClaim.ofBytes_bytes (c : LeanXmssClaim) : LeanXmssClaim.ofBytes c.bytes = c := by
  obtain ⟨⟨k⟩, m⟩ := c
  obtain ⟨hk, hm⟩ := ofBytes_claimBytes k m
  simp only [LeanXmssClaim.ofBytes, LeanXmssClaim.bytes, hk, hm]

theorem LeanXmssClaim.bytes_injective : Function.Injective LeanXmssClaim.bytes := fun c c' h ↦ by
  have e := congrArg LeanXmssClaim.ofBytes h
  rwa [LeanXmssClaim.ofBytes_bytes, LeanXmssClaim.ofBytes_bytes] at e

theorem LeanXmssClaim.cellBytes_toClaim (c : LeanXmssClaim) : cellBytes c.toClaim = c.bytes :=
  cellBytes_claimOfBytes c.length_bytes

theorem LeanXmssClaim.ofClaim_toClaim (c : LeanXmssClaim) : LeanXmssClaim.ofClaim c.toClaim = c := by
  rw [LeanXmssClaim.ofClaim, LeanXmssClaim.cellBytes_toClaim, LeanXmssClaim.ofBytes_bytes]

theorem LeanXmssClaim.canonical_toClaim (c : LeanXmssClaim) : Canonical c.toClaim :=
  canonical_claimOfBytes _

theorem LeanXmssClaim.bytes_ofClaim {c : Claim} (_ : Canonical c) :
    (LeanXmssClaim.ofClaim c).bytes = cellBytes c :=
  claimBytes_ofBytes (length_cellBytes c)

theorem LeanXmssClaim.toList_toClaim (c : LeanXmssClaim) :
    c.toClaim.toList = LeanVM.Guest.Prover.cellsOfBytes c.bytes :=
  toList_claimOfBytes c.length_bytes

/-! ## leanSPHINCS -/

theorem LeanSphincsClaim.length_bytes (c : LeanSphincsClaim) : c.bytes.length = 80 := by
  simp [LeanSphincsClaim.bytes, claimBytes]

theorem LeanSphincsClaim.ofBytes_bytes (c : LeanSphincsClaim) : LeanSphincsClaim.ofBytes c.bytes = c := by
  obtain ⟨⟨k⟩, m⟩ := c
  obtain ⟨hk, hm⟩ := ofBytes_claimBytes k m
  simp only [LeanSphincsClaim.ofBytes, LeanSphincsClaim.bytes, hk, hm]

theorem LeanSphincsClaim.bytes_injective : Function.Injective LeanSphincsClaim.bytes := fun c c' h ↦ by
  have e := congrArg LeanSphincsClaim.ofBytes h
  rwa [LeanSphincsClaim.ofBytes_bytes, LeanSphincsClaim.ofBytes_bytes] at e

theorem LeanSphincsClaim.cellBytes_toClaim (c : LeanSphincsClaim) : cellBytes c.toClaim = c.bytes :=
  cellBytes_claimOfBytes c.length_bytes

theorem LeanSphincsClaim.ofClaim_toClaim (c : LeanSphincsClaim) :
    LeanSphincsClaim.ofClaim c.toClaim = c := by
  rw [LeanSphincsClaim.ofClaim, LeanSphincsClaim.cellBytes_toClaim, LeanSphincsClaim.ofBytes_bytes]

theorem LeanSphincsClaim.canonical_toClaim (c : LeanSphincsClaim) : Canonical c.toClaim :=
  canonical_claimOfBytes _

theorem LeanSphincsClaim.bytes_ofClaim {c : Claim} (_ : Canonical c) :
    (LeanSphincsClaim.ofClaim c).bytes = cellBytes c :=
  claimBytes_ofBytes (length_cellBytes c)

theorem LeanSphincsClaim.toList_toClaim (c : LeanSphincsClaim) :
    c.toClaim.toList = LeanVM.Guest.Prover.cellsOfBytes c.bytes :=
  toList_claimOfBytes c.length_bytes

/-! ## leanPCS statements -/

/-- A leanPCS statement's bytes in its list's hash are `48`: three cells. -/
theorem length_pcsStatementBytes (s : LeanPcs.Statement) : (pcsStatementBytes s).length = 48 := by
  rw [pcsStatementBytes, List.length_append, Vector.length_toList, List.length_replicate]

theorem pcsStatementBytes_injective : Function.Injective pcsStatementBytes := fun _ _ h ↦
  Vector.toList_inj.mp (List.append_cancel_right h)

end

end LeanVM.Node
