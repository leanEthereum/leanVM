/-
  LeanVM.Guest.B1.Sig.SpWotsCompleteStmt

  `sp_wots` is complete against the statement (`sp_wots_complete : sp_wots_complete_Spec`): for a
  digest whose digits reach the target sum and any chain values, its body holds of a
  valuation whose arguments are `PK.seed`'s cell, the key's address cells and the digest's cell,
  returning the cell of the leaf the values recover.
-/

module

public import LeanVM.Guest.Pack.sp_wots.Core
public import LeanVM.Guest.B1.Sig.SpWotsGroups
public import LeanVM.Guest.B1.Sig.SphincsSoundWots
import LeanVM.Guest.B1.Sig.SpWotsLinksAll
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«sp_wots»

/-!
# `sp_wots`, complete, against the statement

Over cells (`sp_wots_complete_cells`): the reference function's meaning holds of the digits, any
chain values and, on a memory of `64` words, each group's digit word's range check
(`spWotsRef_sem`), so the body does (`sp_wots_sem_iff`).

The digest's digits as numbers (`spDigitsOf`, EthLib's `digits`) and the chain values as cells
(`spValsOf`) are what the cells' completeness takes; its encoding `spX` of those digits is the
digest's cell (`encoding_digest`: both numbers have the same base-4 digits, digit `k` being the
digest's digit `4 (k / 4) + 3 - k % 4`), and its leaf over cells is the statement's
(`spLeafCell_digest`, from `wotsLeafOf_cells`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open HashSig

@[expose] public section

variable {C : CallRel} {rd : Reader}

/-- The digits' base-4 number, digit `0` lowest. -/
def spDn (d : Nat → Nat) : Nat := ∑ i ∈ Finset.range 64, d i * 4 ^ i

/-- Group `p`'s digit word: its `spN p` base-4 digits from digit `3p`. -/
def spK (d : Nat → Nat) (p : Nat) : Nat := spDn d / 4 ^ (3 * p) % 4 ^ spN p

theorem spK_lt (d : Nat → Nat) (p : Nat) : spK d p < 4 ^ spN p := Nat.mod_lt _ (by positivity)

theorem spDn_digit {d : Nat → Nat} (hd : ∀ i, d i < 4) {i : Nat} (hi : i < 64) :
    spDn d / 4 ^ i % 4 = d i :=
  base4_digit hd 64 i hi

/-- **Group `p`'s digit word holds its digits and is range-checked**, on a memory of `64` words. -/
theorem spK_ok {d : Nat → Nat} (hd : ∀ i, d i < 4) (hm : MemOK rd 64) {p : Nat} (hp : p < 22) :
    spK d p < 4 ^ spN p ∧ (∀ r < spN p, d (3 * p + r) = spK d p / 4 ^ r % 4) ∧
      RangeChecked rd (ofK (addressOfIndex (spK d p))) (ofK (addressOfIndex (4 ^ spN p - 1))) := by
  have hn : 4 ^ spN p ≤ 64 := by unfold spN; split <;> norm_num
  have hw := spK_lt d p
  obtain ⟨t1, h1⟩ := load_gpow hm (show spK d p < 64 by omega)
  obtain ⟨t2, h2⟩ := load_gpow hm (show 4 ^ spN p - 1 - spK d p < 64 by omega)
  refine ⟨hw, fun r hr => ?_, _, t1, t2, h1, ?_, h2⟩
  · obtain ⟨m, e⟩ : ∃ m, spN p = r + (m + 1) := ⟨spN p - r - 1, by omega⟩
    rw [spK, e, pow_add, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add, pow_succ,
      Nat.mod_mul_left_mod, spDn_digit hd (by unfold spN at hr; split at hr <;> omega)]
  · rw [← ofK_mul, addressOfIndex, addressOfIndex, addressOfIndex, ← pow_add,
      show spK d p + (4 ^ spN p - 1 - spK d p) = 4 ^ spN p - 1 by omega]

/-- **`sp_wots` is complete**: for any `pp`, `a0`, `a1`, digits below `4` of sum `128` and chain
values, on a memory of at least `64` words, its body holds of some valuation whose arguments are
`pp`, `a0`, `a1` and the digits' encoding (`spX`), returning the one-time leaf of the values
(`spLeafCell`). -/
theorem sp_wots_complete_cells {pp a0 a1 : E} {d : Nat → Nat} (hd : ∀ i, d i < 4)
    (hsum : ∑ i ∈ Finset.range 64, d i = 128) {vals : Nat → E} (hm : MemOK rd 64) :
    ∃ σ : Val, σ (.n (val% «sp_wots» "pp")) = pp ∧ σ (.n (val% «sp_wots» "a0")) = a0 ∧ σ (.n (val% «sp_wots» "a1")) = a1 ∧ σ (.n (val% «sp_wots» "encoding")) = eOfNat128 (spX d 64) ∧
      Stmt.HoldsList C rd σ (Fn.«sp_wots».core).body False (fun rs => rs = [spLeafCell pp a0 a1 d
          vals]) := by
  obtain ⟨σ, hp, hb⟩ := (sp_wots_sem_iff (C := C) _ _).mpr ((spWotsVerified.sem () rd _ _).mpr
    ⟨pp, a0, a1, d, vals, rfl, rfl, fun i _ => hd i, hsum, fun p hp => ⟨_, spK_ok hd hm hp⟩⟩)
  have hp' : [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3)] = [pp, a0, a1, eOfNat128 (spX d 64)] := hp
  simp only [List.cons.injEq, and_true] at hp'
  exact ⟨σ, hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2, hb⟩

open EthLib.Cryptography.Sphincs (PkSeed OtsKey digits)
open EthLib.Cryptography.Sphincs.Constants renaming V → sV

/-- **The digest's digits**, as numbers (`0` past the 64 chains). -/
def spDigitsOf (digest : EthLib.Cryptography.Sphincs.Digest) (i : Nat) : Nat :=
  if h : i < sV then ((digits digest)[i]'h).val else 0

/-- **The chain values as cells** (`0` past the 64 chains). -/
def spValsOf (values : Vector EthLib.Cryptography.Sphincs.Digest sV) (i : Nat) : E :=
  if h : i < sV then dc values[i] else 0

theorem spDigitsOf_lt (digest : EthLib.Cryptography.Sphincs.Digest) (i : Nat) :
    spDigitsOf digest i < 4 := by
  unfold spDigitsOf
  split
  · exact ((digits digest)[i]).isLt
  · norm_num

theorem spDigitsOf_sum {digest : EthLib.Cryptography.Sphincs.Digest} (hT : CodewordDigest digest) :
    ∑ i ∈ Finset.range 64, spDigitsOf digest i = 128 := by
  unfold CodewordDigest at hT
  rw [EthLib.Cryptography.Sphincs.digitSum_eq_sum] at hT
  have e : ∑ i : Fin sV, (((digits digest)[i] : Fin _) : Nat) =
      ∑ i ∈ Finset.range sV, spDigitsOf digest i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => spDigitsOf digest i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [spDigitsOf, i.isLt, ↓reduceDIte, Fin.getElem_fin]
  rw [e] at hT
  exact hT

theorem sum_base4 (x : Nat) : ∀ m, ∑ i ∈ Finset.range m, x / 4 ^ i % 4 * 4 ^ i = x % 4 ^ m
  | 0 => by simp [Nat.mod_one]
  | m + 1 => by
      rw [Finset.sum_range_succ, sum_base4 x m, Nat.mod_pow_succ]
      ring

/-- The digit holding base-4 digit `k` of the digest's number. -/
def spDigitOfQuad (k : Nat) : Nat := 4 * (k / 4) + 3 - k % 4

theorem spDigitPos_quad (k : Nat) : spDigitPos (spDigitOfQuad k) = 2 * k := by
  unfold spDigitPos spDigitOfQuad; omega

/-- **Base-4 digit `k` of the digest's number** is its digit `spDigitOfQuad k`. -/
theorem digest_quad (digest : EthLib.Cryptography.Sphincs.Digest) {k : Nat} (hk : k < 64) :
    EthLib.Base.ByteOrder.ofLE digest / 4 ^ k % 4 = spDigitsOf digest (spDigitOfQuad k) := by
  have hi : spDigitOfQuad k < sV := by unfold spDigitOfQuad EthLib.Cryptography.Sphincs.Constants.V; omega
  simp only [spDigitsOf, hi, ↓reduceDIte]
  rw [EthLib.Cryptography.Sphincs.digits_getElem_val_ofLE,
    show 8 * (spDigitOfQuad k / 4) + 6 - 2 * (spDigitOfQuad k % 4) = 2 * k by
      unfold spDigitOfQuad; omega, pow_mul]
  norm_num

/-- The digest's number is its cell's. -/
theorem ofLE_eq_cellNat (digest : EthLib.Cryptography.Sphincs.Digest) :
    EthLib.Base.ByteOrder.ofLE digest = cellNat (dc digest) := by
  rw [← ofLE_sd, sd_dc]

/-- **The digits' encoding is the digest's number.** -/
theorem spX_digest (digest : EthLib.Cryptography.Sphincs.Digest) :
    spX (spDigitsOf digest) 64 = EthLib.Base.ByteOrder.ofLE digest := by
  have hd := spDigitsOf_lt digest
  have hX := spX_lt hd (m := 64) le_rfl
  have hY : EthLib.Base.ByteOrder.ofLE digest < 2 ^ 128 := by
    rw [ofLE_eq_cellNat]; exact cellNat_lt _
  rw [← Nat.mod_eq_of_lt (show spX (spDigitsOf digest) 64 < 4 ^ 64 by simpa using hX),
    ← Nat.mod_eq_of_lt (show EthLib.Base.ByteOrder.ofLE digest < 4 ^ 64 by simpa using hY),
    ← sum_base4, ← sum_base4]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < 64 := Finset.mem_range.mp hk
  have hi : spDigitOfQuad k < 64 := by unfold spDigitOfQuad; omega
  rw [digest_quad digest hk', show (4 : Nat) ^ k = 2 ^ spDigitPos (spDigitOfQuad k) by
    rw [spDigitPos_quad, pow_mul]; norm_num, spX_digit hd hi]

/-- **The digits' encoding cell is the digest's cell.** -/
theorem encoding_digest (digest : EthLib.Cryptography.Sphincs.Digest) :
    eOfNat128 (spX (spDigitsOf digest) 64) = dc digest :=
  cellVal_inj (BitVec.eq_of_toNat_eq (by
    rw [toNat_cellVal, toNat_cellVal, cellNat_eOfNat128 (spX_lt (spDigitsOf_lt digest) le_rfl),
      spX_digest, ofLE_eq_cellNat]))

/-- **The leaf over cells is the statement's**, at the digest's digits and the values' cells. -/
theorem spLeafCell_digest (pkSeed : PkSeed) (key : OtsKey)
    (digest : EthLib.Cryptography.Sphincs.Digest) (values : Vector EthLib.Cryptography.Sphincs.Digest sV) :
    spLeafCell (dc pkSeed) (adrsCell0 key.layer.toNat key.tree) (adrsCell1 0 key.leaf 0 0)
      (spDigitsOf digest) (spValsOf values) = dc (wotsLeafOf pkSeed key digest values) := by
  have e := wotsLeafOf_cells (dc pkSeed) key digest (spDigitsOf digest) (spValsOf values)
    (fun i => by simp only [spDigitsOf, i.isLt, ↓reduceDIte, Fin.getElem_fin])
  have ev : (Vector.ofFn fun i : Fin sV => sd (spValsOf values i.val)) = values := by
    ext i hi
    simp only [spValsOf, hi, ↓reduceDIte, Vector.getElem_ofFn, sd_dc]
  rw [ev, sd_dc] at e
  rw [e, dc_sd]

/-- **`sp_wots` is complete.** -/
theorem sp_wots_complete : sp_wots_complete_Spec := by
  intro C rd pkSeed key digest values hm hT
  obtain ⟨σ, h0, h1, h2, h3, hh⟩ := sp_wots_complete_cells (C := C) (rd := rd)
    (pp := dc pkSeed) (a0 := adrsCell0 key.layer.toNat key.tree)
    (a1 := adrsCell1 0 key.leaf 0 0) (vals := spValsOf values) (spDigitsOf_lt digest)
    (spDigitsOf_sum hT) hm
  refine ⟨σ, h0, by rw [h1, h2]; rfl, by rw [h3, encoding_digest], ?_⟩
  rw [← spLeafCell_digest]
  exact hh

end
end LeanVM.Guest.B1.Sig
