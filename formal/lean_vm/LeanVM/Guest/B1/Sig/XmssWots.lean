/-
  LeanVM.Guest.B1.Sig.XmssWots

  `verify_lean_xmss`'s one-time signature: the codeword's groups and the chains they walk.
-/

module

public import LeanVM.Guest.B1.Sig.XmssSig
public import LeanVM.Guest.B1.Sig.WotsChain
public import LeanVM.Guest.B1.Sig.ThPre
public import LeanVM.Guest.B1.Sig.XmssFold
public import Mathlib.Algebra.BigOperators.Fin
import LeanVM.Guest.B1.Sig.KBlock
import Common.Codec
import LeanVM.Parameters.Field
import LeanVM.Parameters.Generator
import Mathlib.Tactic.IntervalCases

/-!
# The codeword and its chains

A group's dispatch takes the arm of its byte (`group_arm`); the products and the encodings the
arms assign spell the digit sum (`digit_sum`) and the digest's bytes (`digest_bytes`). In arm `v`,
chain `i` below its top digit is `wotsChain`'s rows from its hinted start (`wotsChain_sound`), each
step `Th` over `P` and the chain's address (`kWalk_chain`): its end in the grid is the chain the
scheme recovers from the start; at its top digit the grid's value is the signature's value itself.
`xGroups_sound` gathers them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

variable {rd : Reader} {ρ : XName → E}

theorem byteDigit_lt (v j : ℕ) : byteDigit v j < 4 := Nat.mod_lt _ (by norm_num)

/-! ## The groups -/

section Group

/-- **A group's dispatch takes the arm of its byte**: below `256`, the word its power. -/
theorem group_arm {g : ℕ}
    (h : Cmd.SatList rd ρ [.match_ (.v (.grp g)) ((List.range 256).map (lxGroup g))]) :
    xArm ρ g < 256 ∧ ρ (.grp g) = ofK (addressOfIndex (xArm ρ g)) ∧
      Cmd.SatList rd ρ (lxGroup g (xArm ρ g)) := by
  obtain ⟨⟨i, hi, e, hs⟩, -⟩ := (Cmd.satList_cons).mp h |>.imp_left (Cmd.satArms_iff 0 _).mp
  simp only [List.length_map, List.length_range] at hi
  simp only [Tm.eval, Nat.zero_add] at e
  have hk : xArm ρ g = i := logG_eq hi (by norm_num) e
  rw [hk]
  refine ⟨hi, e, ?_⟩
  simpa using hs

/-- `g^s` for a digit sum `s ≤ 12`, as the guest writes `powers[s]`. -/
theorem word_pow (s : ℕ) (hs : s ≤ 12) : word (2 ^ s) 0 = ofK (addressOfIndex s) := by
  interval_cases s <;> decide +kernel

/-- A group arm's commands: its four chains, its product and its encoding. -/
theorem group_eqs {g k : ℕ} (h : Cmd.SatList rd ρ (lxGroup g k)) :
    (∀ j < 4, Cmd.SatList rd ρ (xChain (4 * g + j) k (byteDigit k j))) ∧
      ρ (.prod g) = (prodTerm g k).eval ρ ∧ ρ (.encd g) = (encTerm g k).eval ρ := by
  simp only [lxGroup, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons, Cmd.Sat] at h
  exact ⟨fun j hj => h.1 j (Nat.zero_le _) hj, h.2.1, h.2.2.1⟩

/-- The target sum in the exponent. -/
theorem xTargetW_eq_addr : xTargetW = ofK (addressOfIndex 147) := by decide +kernel

/-- **The products**: after group `g`, `g` to the digit sums of the groups so far. -/
theorem prod_eval (hp : ∀ g < 18, ρ (.prod g) = (prodTerm g (xArm ρ g)).eval ρ) :
    ∀ g < 18, ρ (.prod g) =
      ofK (addressOfIndex ((Finset.range (g + 1)).sum fun g' => digitSum4 (xArm ρ g'))) := by
  intro g hg
  induction g with
  | zero =>
    rw [hp 0 (by omega)]
    simp only [prodTerm, ↓reduceIte, Tm.eval]
    exact word_pow _ (digitSum4_le _)
  | succ g ih =>
    rw [hp (g + 1) hg]
    simp only [prodTerm, Nat.add_one_ne_zero, ↓reduceIte, Tm.eval, Nat.add_sub_cancel]
    rw [ih (by omega), word_pow _ (digitSum4_le _), ← ofK_mul, ← pow_add,
      Finset.sum_range_succ _ (g + 1)]

/-- **The digits sum to leanXMSS's target**, from the last product. -/
theorem digit_sum (hp : ∀ g < 18, ρ (.prod g) = (prodTerm g (xArm ρ g)).eval ρ)
    (ht : ρ (.prod 17) = xTargetW) :
    (Finset.range 18).sum (fun g => digitSum4 (xArm ρ g)) = 147 := by
  have h := (prod_eval hp 17 (by norm_num)).symm.trans (ht.trans xTargetW_eq_addr)
  have hle : (Finset.range 18).sum (fun g => digitSum4 (xArm ρ g)) ≤ 18 * 12 := by
    calc (Finset.range 18).sum (fun g => digitSum4 (xArm ρ g)) ≤ (Finset.range 18).sum (fun _ => 12) :=
          Finset.sum_le_sum fun g _ => digitSum4_le _
      _ = 18 * 12 := by simp
  exact gpow_injOn (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega)
    (ofK_injective h)

theorem lane_kadd (a b : K) : (a + b).lane = a.lane ^^^ b.lane := rfl

/-- Byte `j` of a byte `v` placed at byte `m`. -/
theorem byte_place {v m j : ℕ} (hv : v < 256) (hm : m < 8) (hj : j < 8) :
    byteOf (UInt64.ofNat (v * 2 ^ (8 * m))) j = if j = m then UInt8.ofNat v else 0 := by
  rw [byteOf_ofNat' _ hj]
  apply UInt8.toNat_inj.mp
  interval_cases m <;> interval_cases j <;> simp <;> omega

/-- The bytes of a group's encoding constant. -/
theorem byteOf_encConst {g v j : ℕ} (hv : v < 256) (hj : j < 8) :
    byteOf ((encConst g v).limb 0).lane j = (if g % 16 < 8 ∧ j = g % 16 then UInt8.ofNat v else 0) ∧
      byteOf ((encConst g v).limb 1).lane j =
        (if 8 ≤ g % 16 ∧ j = g % 16 - 8 then UInt8.ofNat v else 0) := by
  have hm := Nat.mod_lt g (show 0 < 16 by decide)
  have hz : byteOf (UInt64.ofNat 0) j = 0 := by rw [byteOf_ofNat' _ hj, Nat.zero_div]; rfl
  unfold encConst
  by_cases h : g % 16 < 8
  · rw [ite_eq_left h]
    refine ⟨?_, ?_⟩
    · simp only [word, E.limb, Fin.isValue, ↓reduceIte, lane_ofBits]
      rw [byte_place hv h hj]
      by_cases e : j = g % 16 <;> simp [e, h]
    · simp only [word, E.limb, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, lane_ofBits, hz]
      rw [ite_eq_right (by omega)]
  · rw [ite_eq_right h]
    refine ⟨?_, ?_⟩
    · simp only [word, E.limb, Fin.isValue, ↓reduceIte, lane_ofBits, hz]
      rw [ite_eq_right (by omega)]
    · simp only [word, E.limb, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, lane_ofBits]
      rw [byte_place hv (by omega) hj]
      by_cases e : j = g % 16 - 8 <;> simp [e]; omega

theorem encConst_zero (g : ℕ) : encConst g 0 = 0 := by
  unfold encConst; split <;> simp [word] <;> rfl

/-- A group's encoding past the cell's first: the previous one plus its constant. -/
theorem encTerm_step {g v : ℕ} (h0 : g ≠ 0) (h16 : g ≠ 16) :
    (encTerm g v).eval ρ = ρ (.encd (g - 1)) + encConst g v := by
  unfold encTerm
  rw [ite_eq_right (by omega)]
  by_cases hv : v = 0
  · subst hv; rw [ite_eq_left rfl, encConst_zero, add_zero]; rfl
  · rw [ite_eq_right hv]; rfl

/-- **The low cell's encoding**: after group `g < 16`, byte `j` of the cell is group `j`'s byte for
`j ≤ g`, zero past it. -/
theorem enc_low (henc : ∀ g < 18, ρ (.encd g) = (encTerm g (xArm ρ g)).eval ρ)
    (hk : ∀ g < 18, xArm ρ g < 256) : ∀ g < 16, ∀ j < 8,
      byteOf ((ρ (.encd g)).limb 0).lane j = (if j ≤ g then UInt8.ofNat (xArm ρ j) else 0) ∧
      byteOf ((ρ (.encd g)).limb 1).lane j = (if 8 + j ≤ g then UInt8.ofNat (xArm ρ (8 + j)) else 0) := by
  intro g hg
  induction g with
  | zero =>
    intro j hj
    rw [henc 0 (by omega)]
    simp only [encTerm, true_or, ↓reduceIte, Tm.eval]
    obtain ⟨e0, e1⟩ := byteOf_encConst (g := 0) (hk 0 (by omega)) hj
    rw [e0, e1]
    constructor
    · by_cases e : j = 0 <;> simp [e]
    · simp
  | succ g ih =>
    intro j hj
    rw [henc (g + 1) (by omega), encTerm_step (by omega) (by omega), Nat.add_sub_cancel, limb_add,
      limb_add, lane_kadd, lane_kadd, byteOf_xor, byteOf_xor]
    obtain ⟨i0, i1⟩ := ih (by omega) j hj
    obtain ⟨e0, e1⟩ := byteOf_encConst (g := g + 1) (hk (g + 1) (by omega)) hj
    rw [i0, i1, e0, e1, Nat.mod_eq_of_lt (show g + 1 < 16 by omega)]
    constructor
    · by_cases a : j ≤ g
      · rw [ite_eq_left a, ite_eq_right (by omega), ite_eq_left (by omega), UInt8.xor_zero]
      · by_cases b : j = g + 1
        · subst b; rw [ite_eq_right a, ite_eq_left ⟨by omega, rfl⟩, ite_eq_left le_rfl, UInt8.zero_xor]
        · rw [ite_eq_right a, ite_eq_right (by omega), ite_eq_right (by omega), UInt8.xor_zero]
    · by_cases a : 8 + j ≤ g
      · rw [ite_eq_left a, ite_eq_right (by omega), ite_eq_left (by omega), UInt8.xor_zero]
      · by_cases b : 8 + j = g + 1
        · rw [ite_eq_right a, ite_eq_left ⟨by omega, by omega⟩, ite_eq_left (by omega), UInt8.zero_xor,
            show g + 1 = 8 + j by omega]
        · rw [ite_eq_right a, ite_eq_right (by omega), ite_eq_right (by omega), UInt8.xor_zero]

/-- **The high cell's encoding**: groups `16` and `17`'s bytes at bytes `0` and `1`. -/
theorem enc_high (henc : ∀ g < 18, ρ (.encd g) = (encTerm g (xArm ρ g)).eval ρ)
    (hk : ∀ g < 18, xArm ρ g < 256) : ∀ j < 8,
      byteOf ((ρ (.encd 17)).limb 0).lane j = (if j = 0 then UInt8.ofNat (xArm ρ 16)
        else if j = 1 then UInt8.ofNat (xArm ρ 17) else 0) := by
  intro j hj
  rw [henc 17 (by omega), encTerm_step (by omega) (by omega), henc 16 (by omega), limb_add, lane_kadd,
    byteOf_xor]
  have e16 : (encTerm 16 (xArm ρ 16)).eval ρ = encConst 16 (xArm ρ 16) := by
    simp [encTerm, Tm.eval]
  rw [e16]
  rw [(byteOf_encConst (g := 16) (hk 16 (by omega)) hj).1, (byteOf_encConst (g := 17) (hk 17 (by omega)) hj).1]
  by_cases e0 : j = 0
  · subst e0; simp
  · by_cases e1 : j = 1
    · subst e1; simp
    · simp [e0, e1]

/-- **The digest's 18 bytes are the groups' bytes**, from `digest[0] = encoded_lo` and
`digest[1] = encoded_hi`. -/
theorem digest_bytes (henc : ∀ g < 18, ρ (.encd g) = (encTerm g (xArm ρ g)).eval ρ)
    (hk : ∀ g < 18, xArm ρ g < 256) (hd0 : ρ (.dig 0) = ρ (.encd 15)) (hd1 : ρ (.dig 1) = ρ (.encd 17)) :
    slotValue (ρ (.dig 0)) (ρ (.dig 1)) = (List.range 18).map fun g => UInt8.ofNat (xArm ρ g) := by
  have hl := fun j (hj : j < 8) => (enc_low henc hk 15 (by omega) j hj).1
  have hh := fun j (hj : j < 8) => (enc_low henc hk 15 (by omega) j hj).2
  have hx := enc_high henc hk
  rw [slotValue_eq, hd0, hd1]
  simp only [K.toBytes, wordBytes_eq_map, List.range_succ, List.range_zero, List.map_cons,
    List.map_nil, List.nil_append, List.cons_append, List.take_succ_cons, List.take_zero]
  simp [hl, hh, hx]

end Group

/-! ## The chains -/

/-- **A chain's walk, as the scheme's**: over prefixes that are `P` and chain `i`'s step addresses,
`kWalk` from step `d` is the scheme's `chainWalk` on the value's bytes. -/
theorem kWalk_chain {pre : ℕ → List UInt8} {P : HashSig.PublicParameter} {key : LeanXmss.LeafIndex}
    {i : LeanXmss.ChainIndex}
    (hpre : ∀ j < 3, pre j = HashSig.littleEndianBytes 18 P ++
      LeanXmss.addressBytes (LeanXmss.addressFields 0 key.val i.val j)) (d : ℕ) :
    ∀ n, d + n ≤ 3 → ∀ x : HashSig.Digest, kWalk pre d n (HashSig.littleEndianBytes 18 x) =
      HashSig.littleEndianBytes 18 (Id.run (LeanXmss.Verification.chainWalk (m := Id) keccakF1600 P key i d n x))
  | 0, _, x => rfl
  | n + 1, hn, x => by
    have hs := chainWalk_succ P key i d n x (Nat.lt_of_lt_of_le (show d + n < 3 by omega) (by decide))
    have hl : (pre (d + n) ++ HashSig.littleEndianBytes 18
        (Id.run (LeanXmss.Verification.chainWalk (m := Id) keccakF1600 P key i d n x))).length < 136 := by
      rw [hpre (d + n) (by omega)]
      simp [HashSig.littleEndianBytes, LeanXmss.addressBytes, HashSig.bigEndianBytes]
    rw [kWalk_succ, kWalk_chain hpre d n (by omega) x, kstep_th P _ _ (hpre (d + n) (by omega)) hl]
    exact congrArg (HashSig.littleEndianBytes 18) hs.symm

/-- **A walked chain's end**: in arm `v`, chain `i` from digit `d < 3` writes the grid's value `i`,
the scheme's chain recovered from its hinted start, given its steps' prefixes. -/
theorem xChain_end {i v d : ℕ} (hd : d < 3) (h : Cmd.SatList rd ρ (xChain i v d))
    {P : HashSig.PublicParameter} {key : LeanXmss.LeafIndex} {ci : LeanXmss.ChainIndex} (hci : ci.val = i)
    (hpre : ∀ j < 3, chainPre (ρ (.c 0)) (xTc.eval ρ) i j = HashSig.littleEndianBytes 18 P ++
      LeanXmss.addressBytes (LeanXmss.addressFields 0 key.val i j)) :
    gridAt xGrid ρ i = HashSig.littleEndianBytes 18
      (Id.run (LeanXmss.Verification.recoverChain (m := Id) keccakF1600 P key ci
        ⟨d, Nat.lt_of_lt_of_le hd (by decide)⟩
        (HashSig.ofLittleEndianBytes 18 (slotValue (ρ (.cv i v 0)) (ρ (.cv i v 1)))))) := by
  subst hci
  rw [wotsChain_sound hd h]
  simp only [LeanXmss.Verification.recoverChain]
  have hx : slotAt (fun u => Tm.v (XName.cv ci.val v u)) ρ 0 = HashSig.littleEndianBytes 18
      (HashSig.ofLittleEndianBytes 18 (slotValue (ρ (.cv ci.val v 0)) (ρ (.cv ci.val v 1)))) :=
    (HashSig.littleEndianBytes_ofLittleEndianBytes (length_slotValue _ _)).symm
  rw [hx]
  exact kWalk_chain hpre d (3 - d) (by omega) _

end
end LeanVM.Guest.B1.Sig
