/-
  LeanVM.Guest.B1.Sig.SpLayerMeaning

  `sp_layer`'s meaning: its key slot holds the WOTS+C key the layer's signature reaches from the
  slot it signs.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Guest.B1.Sig.WotsChain
public import LeanVM.Guest.B1.Sig.SpRows
public import LeanVM.Guest.B1.Sig.SphincsVerify
public import LeanVM.Guest.B1.Sig.SpAddr
public import LeanVM.Guest.B1.Sig.KStream
public import LeanVM.Semantics.KeccakBytes
import LeanVM.Guest.Value.Tower
import Mathlib.Data.List.GetD
import LeanVM.ToMathlib.List
import LeanVM.Parameters.Field
import LeanVM.Parameters.Generator
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# `sp_layer`, its meaning

`sp_layer(c0, c1, kc, m0, m1)` checks one WOTS+C signature of the value `M` in the slot `(m0, m1)`
and returns its key's slot. Its encoding row hashes `P ‖ ADRS ‖ M ‖ counter` into the encoding's two
cells. Each of the 18 digit groups dispatches on one byte (`sp_group_arm`): the arm's constants
rebuild the encoding's cells byte by byte (`sp_enc_bytes`), so the groups' bytes are the encoding's,
and multiply the digits' powers of `g` (`sp_prod_eval`), so the digits sum to the target
(`sp_digit_sum`). Each arm walks its two chains from their digits to their ends in the packed
stream (`sp_wots_sound`), and the key's six blocks hash the stream (`sp_key_sound`): the prefix,
the 40 hinted cells and the lane, closed by the padding.

The rows read `P` and their addresses from the call's words (`SpLayerCells`: the QP cells with the
layer, the chain cell `x^40 τ + e`; `sp_chainPre`, `sp_encPre`, `sp_keyPre`), so the returned slot
holds the key the layer's signature reaches (`sp_layer_sound`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

variable {rd : Reader} {ρ : LName → E}

/-! ## A group's dispatch -/

/-- **A group's dispatch takes the arm of its byte**, below `256`. -/
theorem sp_group_arm {g : ℕ}
    (h : Cmd.Sat rd ρ (.match_ (.v (.grp g)) ((List.range 256).map (spGroup g)))) :
    spGrpArm ρ g < 256 ∧ Cmd.SatList rd ρ (spGroup g (spGrpArm ρ g)) := by
  obtain ⟨i, hi, e, hs⟩ := (Cmd.satArms_iff 0 _).mp h
  simp only [List.length_map, List.length_range] at hi
  simp only [Tm.eval, Nat.zero_add] at e
  have hk : spGrpArm ρ g = i := logG_eq hi (by norm_num) e
  rw [hk]
  exact ⟨hi, by simpa using hs⟩

/-- An arm's commands: its two chains, its encoding and its product. -/
theorem sp_group_eqs {g v : ℕ} (h : Cmd.SatList rd ρ (spGroup g v)) :
    Cmd.SatList rd ρ (spChain (2 * g) v (v / 16)) ∧ Cmd.SatList rd ρ (spChain (2 * g + 1) v (v % 16)) ∧
      ρ (.encd g) = (spEncTerm g v).eval ρ ∧ ρ (.prod g) = (spProdTerm g v).eval ρ := by
  simp only [spGroup, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat,
    Tm.eval] at h
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

/-! ## The digit sum -/

theorem spDigitSum_le (v : ℕ) (hv : v < 256) : spDigitSum v ≤ 30 := by
  unfold spDigitSum; omega

/-- `g^s` for a byte's digit sum `s ≤ 30`. -/
theorem sp_word_pow (s : ℕ) (hs : s ≤ 30) : word (2 ^ s) 0 = ofK (addressOfIndex s) := by
  interval_cases s <;> decide +kernel

/-- The target sum in the exponent. -/
theorem spTargetW_eq_addr : spTargetW = ofK (addressOfIndex 340) := by decide +kernel

/-- **The products**: after group `g`, `g` to the digit sums of the groups so far. -/
theorem sp_prod_eval (hk : ∀ g < 18, spGrpArm ρ g < 256)
    (hp : ∀ g < 18, ρ (.prod g) = (spProdTerm g (spGrpArm ρ g)).eval ρ) :
    ∀ g < 18, ρ (.prod g) =
      ofK (addressOfIndex ((Finset.range (g + 1)).sum fun g' => spDigitSum (spGrpArm ρ g'))) := by
  intro g hg
  induction g with
  | zero =>
    rw [hp 0 (by omega)]
    simp only [spProdTerm, ↓reduceIte, Tm.eval]
    exact sp_word_pow _ (spDigitSum_le _ (hk 0 (by omega)))
  | succ g ih =>
    rw [hp (g + 1) hg, Finset.sum_range_succ _ (g + 1)]
    simp only [spProdTerm, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    split
    · rename_i h0
      rw [h0, Nat.add_zero]
      exact ih (by omega)
    · simp only [Tm.eval]
      rw [ih (by omega), sp_word_pow _ (spDigitSum_le _ (hk (g + 1) hg)), ← ofK_mul, ← pow_add]

/-- **The digits sum to the target**, `340`. -/
theorem sp_digit_sum (hk : ∀ g < 18, spGrpArm ρ g < 256)
    (hp : ∀ g < 18, ρ (.prod g) = (spProdTerm g (spGrpArm ρ g)).eval ρ) (ht : ρ (.prod 17) = spTargetW) :
    (Finset.range 18).sum (fun g => spDigitSum (spGrpArm ρ g)) = 340 := by
  have h := (sp_prod_eval hk hp 17 (by norm_num)).symm.trans (ht.trans spTargetW_eq_addr)
  have hle : (Finset.range 18).sum (fun g => spDigitSum (spGrpArm ρ g)) ≤ 18 * 30 := by
    calc (Finset.range 18).sum (fun g => spDigitSum (spGrpArm ρ g))
        ≤ (Finset.range 18).sum (fun _ => 30) :=
          Finset.sum_le_sum fun g hg => spDigitSum_le _ (hk g (Finset.mem_range.mp hg))
      _ = 18 * 30 := by simp
  exact gpow_injOn (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega)
    (ofK_injective h)

/-! ## The encoding's bytes -/

theorem lane_kadd (a b : K) : (a + b).lane = a.lane ^^^ b.lane := rfl

theorem lane_kofBits (n : ℕ) : (K.ofBits n).lane = UInt64.ofNat n := rfl

/-- Byte `k` of a number's word. -/
theorem byteOf_uofNat (n : ℕ) {k : ℕ} (hk : k < 8) :
    byteOf (UInt64.ofNat n) k = UInt8.ofNat (n / 256 ^ k) := by
  apply UInt8.toNat_inj.mp
  rw [byteOf_toNat _ _ hk]
  simp only [UInt64.toNat_ofNat', UInt8.toNat_ofNat']
  interval_cases k <;> omega

/-- Byte `j` of a byte `v` placed at byte `m`. -/
theorem byte_place {v m j : ℕ} (hv : v < 256) (hm : m < 8) (hj : j < 8) :
    byteOf (UInt64.ofNat (v * 2 ^ (8 * m))) j = if j = m then UInt8.ofNat v else 0 := by
  rw [byteOf_uofNat _ hj]
  apply UInt8.toNat_inj.mp
  interval_cases m <;> interval_cases j <;> simp <;> omega

/-- The bytes of a group's encoding constant. -/
theorem byteOf_spEncConst {g v j : ℕ} (hv : v < 256) (hj : j < 8) :
    byteOf ((spEncConst g v).limb 0).lane j = (if g % 16 < 8 ∧ j = g % 16 then UInt8.ofNat v else 0) ∧
      byteOf ((spEncConst g v).limb 1).lane j =
        (if 8 ≤ g % 16 ∧ j = g % 16 - 8 then UInt8.ofNat v else 0) := by
  have hm := Nat.mod_lt g (show 0 < 16 by decide)
  have hz : byteOf (UInt64.ofNat 0) j = 0 := by rw [byteOf_uofNat _ hj, Nat.zero_div]; rfl
  unfold spEncConst
  by_cases h : g % 16 < 8
  · rw [ite_eq_left h]
    refine ⟨?_, ?_⟩
    · simp only [word, E.limb, Fin.isValue, ↓reduceIte, lane_kofBits]
      rw [byte_place hv h hj]
      by_cases e : j = g % 16 <;> simp [e, h]
    · simp only [word, E.limb, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, lane_kofBits, hz]
      rw [ite_eq_right (by omega)]
  · rw [ite_eq_right h]
    refine ⟨?_, ?_⟩
    · simp only [word, E.limb, Fin.isValue, ↓reduceIte, lane_kofBits, hz]
      rw [ite_eq_right (by omega)]
    · simp only [word, E.limb, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, lane_kofBits]
      rw [byte_place hv (by omega) hj]
      by_cases e : j = g % 16 - 8 <;> simp [e]; omega

theorem spEncConst_zero (g : ℕ) : spEncConst g 0 = 0 := by
  unfold spEncConst; split <;> simp [word] <;> rfl

/-- A group's encoding past its cell's first: the one before plus its constant. -/
theorem spEncTerm_step {g v : ℕ} (h0 : g % 16 ≠ 0) :
    (spEncTerm g v).eval ρ = ρ (.encd (g - 1)) + spEncConst g v := by
  unfold spEncTerm
  rw [ite_eq_right h0]
  by_cases hv : v = 0
  · subst hv; rw [ite_eq_left rfl, spEncConst_zero, add_zero]; rfl
  · rw [ite_eq_right hv]; rfl

/-- **The low cell's encoding**: after group `g < 16`, byte `j` of the cell is group `j`'s byte for
`j ≤ g`, zero past it. -/
theorem sp_enc_low (henc : ∀ g < 18, ρ (.encd g) = (spEncTerm g (spGrpArm ρ g)).eval ρ)
    (hk : ∀ g < 18, spGrpArm ρ g < 256) : ∀ g < 16, ∀ j < 8,
      byteOf ((ρ (.encd g)).limb 0).lane j = (if j ≤ g then UInt8.ofNat (spGrpArm ρ j) else 0) ∧
      byteOf ((ρ (.encd g)).limb 1).lane j =
        (if 8 + j ≤ g then UInt8.ofNat (spGrpArm ρ (8 + j)) else 0) := by
  intro g hg
  induction g with
  | zero =>
    intro j hj
    rw [henc 0 (by omega)]
    simp only [spEncTerm, Nat.zero_mod, ↓reduceIte, Tm.eval]
    obtain ⟨e0, e1⟩ := byteOf_spEncConst (g := 0) (hk 0 (by omega)) hj
    rw [e0, e1]
    constructor
    · by_cases e : j = 0 <;> simp [e]
    · simp
  | succ g ih =>
    intro j hj
    rw [henc (g + 1) (by omega), spEncTerm_step (by omega), Nat.add_sub_cancel, limb_add,
      limb_add, lane_kadd, lane_kadd, byteOf_xor, byteOf_xor]
    obtain ⟨i0, i1⟩ := ih (by omega) j hj
    obtain ⟨e0, e1⟩ := byteOf_spEncConst (g := g + 1) (hk (g + 1) (by omega)) hj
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

/-- **The high cell's encoding**: groups `16` and `17`'s bytes at its bytes `0` and `1`. -/
theorem sp_enc_high (henc : ∀ g < 18, ρ (.encd g) = (spEncTerm g (spGrpArm ρ g)).eval ρ)
    (hk : ∀ g < 18, spGrpArm ρ g < 256) : ∀ j < 8,
      byteOf ((ρ (.encd 17)).limb 0).lane j = (if j = 0 then UInt8.ofNat (spGrpArm ρ 16)
        else if j = 1 then UInt8.ofNat (spGrpArm ρ 17) else 0) := by
  intro j hj
  rw [henc 17 (by omega), spEncTerm_step (by omega), henc 16 (by omega), limb_add, lane_kadd,
    byteOf_xor]
  have e16 : (spEncTerm 16 (spGrpArm ρ 16)).eval ρ = spEncConst 16 (spGrpArm ρ 16) := by
    simp [spEncTerm, Tm.eval]
  rw [e16]
  rw [(byteOf_spEncConst (g := 16) (hk 16 (by omega)) hj).1,
    (byteOf_spEncConst (g := 17) (hk 17 (by omega)) hj).1]
  by_cases e0 : j = 0
  · subst e0; simp
  · by_cases e1 : j = 1
    · subst e1; simp
    · simp [e0, e1]

/-- **The encoding's 18 bytes are the groups' bytes**, from `enc[0] = encoded_lo` and
`enc[1] = encoded_hi`. -/
theorem sp_enc_bytes (henc : ∀ g < 18, ρ (.encd g) = (spEncTerm g (spGrpArm ρ g)).eval ρ)
    (hk : ∀ g < 18, spGrpArm ρ g < 256) (hd0 : ρ (.enc 0) = ρ (.encd 15))
    (hd1 : ρ (.enc 1) = ρ (.encd 17)) :
    (ρ (.enc 0)).toBytes ++ (ρ (.enc 1)).toBytes.take 2 =
      (List.range 18).map fun g => UInt8.ofNat (spGrpArm ρ g) := by
  have hl := fun j (hj : j < 8) => (sp_enc_low henc hk 15 (by omega) j hj).1
  have hh := fun j (hj : j < 8) => (sp_enc_low henc hk 15 (by omega) j hj).2
  have hx := sp_enc_high henc hk
  rw [hd0, hd1]
  simp only [E.toBytes, K.toBytes, wordBytes_eq_map, List.range_succ, List.range_zero, List.map_cons,
    List.map_nil, List.nil_append, List.cons_append, List.take_succ_cons, List.take_zero]
  simp [hl, hh, hx]

/-- **The codeword**: each group's dispatch takes the arm of its byte, the encoding's 18 bytes are
the groups' bytes, the digits sum to the target, and each arm's chains hold. -/
theorem sp_groups_sound (hs : Cmd.SatList rd ρ spGroups) :
    (∀ g < 18, spGrpArm ρ g < 256 ∧ Cmd.SatList rd ρ (spChain (2 * g) (spGrpArm ρ g) (spGrpArm ρ g / 16)) ∧
      Cmd.SatList rd ρ (spChain (2 * g + 1) (spGrpArm ρ g) (spGrpArm ρ g % 16))) ∧
    (ρ (.enc 0)).toBytes ++ (ρ (.enc 1)).toBytes.take 2 =
      (List.range 18).map (fun g => UInt8.ofNat (spGrpArm ρ g)) ∧
    (Finset.range 18).sum (fun g => spDigitSum (spGrpArm ρ g)) = 340 := by
  simp only [spGroups, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons, Cmd.Sat, Tm.eval,
    Cmd.satList_nil, and_true] at hs
  obtain ⟨hg, hd0, hd1, ht⟩ := hs
  have harm := fun g (h : g < 18) => sp_group_arm (rd := rd) (ρ := ρ) (g := g) (hg g (Nat.zero_le _) h)
  have heqs := fun g (h : g < 18) => sp_group_eqs (harm g h).2
  have hk := fun g (h : g < 18) => (harm g h).1
  exact ⟨fun g h => ⟨hk g h, (heqs g h).1, (heqs g h).2.1⟩,
    sp_enc_bytes (fun g h => (heqs g h).2.2.1) hk hd0 hd1,
    sp_digit_sum hk (fun g h => (heqs g h).2.2.2) ht⟩

/-! ## The encoding row -/

/-- The encoding row's flags, read. -/
theorem spEnc_flags :
    let f : KeccakFlags := .ofBits { odd := true, w0 := true, w1 := true, trunc := true, kp := true, enc := true }
    f.enc = true ∧ f.start = false ∧ f.dig = false ∧ f.st = false ∧ f.sw = none ∧ f.w0 = true ∧ f.w1 = true ∧
      f.trunc = true := by
  decide

/-- **The encoding row**: with its prefix `pre` and the signed value `M` in its slot, the encoding's
cells hold `kstep pre (M ‖ counter)`, the counter the hinted value's first four bytes. -/
theorem sp_enc_out {pre M : List UInt8} (hp : CmdPre ρ spEncCmd pre) (hM : SlotOf (ρ (.m 0)) (ρ (.m 1)) M)
    {v : Vector UInt8 18} (hfit : CmdFits ρ spEncCmd v) :
    (ρ (.enc 0)).toBytes ++ (ρ (.enc 1)).toBytes.take 2 = kstep pre (M ++ v.toList.take 4) := by
  obtain ⟨he, hst, hd, hst', hsw, hw0, hw1, htr⟩ := spEnc_flags
  obtain ⟨input, hin, hw⟩ := hfit
  have hcells : cellsOf (.ofBits { odd := true, w0 := true, w1 := true, trunc := true, kp := true, enc := true })
      ((([.v (.c 0), .v (.c 1), .add (.v .kc) (kn spEncType), .v (.m 0), .v (.m 1), kn 0, kn 0, kn 0, kTop] ++
        capZero) : List (Tm LName)).map (Tm.eval ρ)) =
      cells13 ((([.v (.c 0), .v (.c 1), .add (.v .kc) (kn spEncType), .v (.m 0), .v (.m 1), kn 0, kn 0, kn 0,
        kTop] ++ capZero) : List (Tm LName)).map (Tm.eval ρ)) := by
    funext c
    simp [cellsOf, KeccakFlagBits.unread, hst, hd]
  have ht : OddTail (cells13 ((([.v (.c 0), .v (.c 1), .add (.v .kc) (kn spEncType), .v (.m 0), .v (.m 1), kn 0,
      kn 0, kn 0, kTop] ++ capZero) : List (Tm LName)).map (Tm.eval ρ))) (ρ (.m 0)) (ρ (.m 1)) 0 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun c hc => ?_⟩
    fin_cases c <;> first | rfl | (simp at hc)
  rw [hcells, keccakInput_enc he hp hM ht (by simp)] at hin
  rw [← Option.some.inj hin] at hw
  exact slotOf_bytes (writes_slot hst' hsw hw0 hw1 htr hw)

/-! ## The digits -/

/-- **The digits are the groups' nibbles**: the encoding's bytes are the groups' bytes. -/
theorem sp_nibbles {o : List UInt8} (ho : o = (List.range 18).map fun g => UInt8.ofNat (spGrpArm ρ g))
    (hk : ∀ g < 18, spGrpArm ρ g < 256) :
    (List.range Sphincs.chainCount).map (nibble o) = (List.range Sphincs.chainCount).map (spDigit ρ) := by
  refine List.map_congr_left fun i hi => ?_
  have hi : i < 36 := List.mem_range.mp hi
  have hb : (o.getD (i / 2) 0).toNat = spGrpArm ρ (i / 2) := by
    rw [ho, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some, UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (hk _ (by omega))
  simp only [nibble, spDigit, hb]

theorem sum_range_pairs (F : ℕ → ℕ) : ∀ n, ((List.range (2 * n)).map F).sum =
    (Finset.range n).sum fun g => F (2 * g) + F (2 * g + 1)
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.range_succ, List.range_succ, List.map_append,
      List.map_append, List.sum_append, List.sum_append, sum_range_pairs F n, Finset.sum_range_succ]
    simp
    ring

/-- **The digits sum to the target.** -/
theorem sp_digits_sum (hsum : (Finset.range 18).sum (fun g => spDigitSum (spGrpArm ρ g)) = 340) :
    ((List.range Sphincs.chainCount).map (spDigit ρ)).sum = Sphincs.targetSum := by
  rw [show Sphincs.chainCount = 2 * 18 from rfl, sum_range_pairs, show Sphincs.targetSum = 340 from rfl, ← hsum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [spDigit, spDigitSum, show 2 * g % 2 = 0 by omega, show (2 * g + 1) % 2 = 1 by omega,
    show 2 * g / 2 = g by omega, show (2 * g + 1) / 2 = g by omega, ite_true, one_ne_zero, ite_false]

/-! ## The chains -/

theorem spDigit_lt (i : ℕ) (hk : spGrpArm ρ (i / 2) < 256) : spDigit ρ i < 16 := by
  unfold spDigit; split <;> omega

/-- **A chain's end**: from its value at its digit, chain `i` reaches the stream's window
(`spEnd`): through its rows below digit `15`, as the value itself at it. -/
theorem sp_chain_end {P : Sphincs.Bytes} (hP : P.length = 18) {l tree leaf : ℕ}
    (hpre : ∀ i < 36, ChainPre (ρ (.c 0)) (ρ (.c 1)) (ρ .kc) i 15
      (fun j => P ++ Sphincs.address l tree Sphincs.AddressType.chain leaf i j))
    (hg : ∀ g < 18, spGrpArm ρ g < 256 ∧ Cmd.SatList rd ρ (spChain (2 * g) (spGrpArm ρ g) (spGrpArm ρ g / 16)) ∧
      Cmd.SatList rd ρ (spChain (2 * g + 1) (spGrpArm ρ g) (spGrpArm ρ g % 16)))
    {vals : SpSlot → Vector UInt8 18} (hfit : SpLayerFits ρ l vals) {i : ℕ} (hi : i < 36) :
    Id.run (Sphincs.chain (m := Id) keccakF1600 P l tree leaf i (vals (.chain l i)).toList (spDigit ρ i)
      (Sphincs.chainLength - 1)) = spEnd ρ i := by
  have hgi := hg (i / 2) (by omega)
  have hd := spDigit_lt i hgi.1
  have hf := hfit.2 i hi
  by_cases h15 : spDigit ρ i = 15
  · rw [ite_eq_left h15] at hf
    rw [h15, ← hf]
    simp [Sphincs.chain, Sphincs.chainLength]
  · rw [ite_eq_right h15] at hf
    have hs : Cmd.SatList rd ρ (spChain i (spGrpArm ρ (i / 2)) (spDigit ρ i)) := by
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · have e : i = 2 * (i / 2) := by omega
        have := hgi.2.1
        rwa [← e, show spGrpArm ρ (i / 2) / 16 = spDigit ρ i by simp [spDigit, h]] at this
      · have e : i = 2 * (i / 2) + 1 := by omega
        have := hgi.2.2
        rwa [← e, show spGrpArm ρ (i / 2) % 16 = spDigit ρ i by simp [spDigit, h]] at this
    have hlt : spDigit ρ i < 15 := by omega
    unfold spChainCmd spChain at hf
    unfold spChain at hs
    rw [wotsChain_head hlt] at hf
    have h := wotsChain_sound (ρ := ρ) (i := i) (steps := 15) (c0 := .v (.c 0)) (c1 := .v (.c 1)) (cell := .v .kc) hlt (hpre i hi) hs hf
    have e := sp_chain_kWalk hP l tree leaf i (15 - spDigit ρ i) (spDigit ρ i) (vals (.chain l i)).toList
      (by simp)
    rw [show spDigit ρ i + (15 - spDigit ρ i) = Sphincs.chainLength - 1 by simp [Sphincs.chainLength]; omega] at e
    rw [e, ← h]
    rfl

/-! ## The WOTS+C signature -/

theorem mapM_id {α β : Type} (f : α → Id β) : ∀ l : List α, Id.run (l.mapM f) = l.map fun a => Id.run (f a)
  | [] => rfl
  | a :: l => by
    rw [List.mapM_cons, List.map_cons, ← mapM_id f l]
    rfl

/-- **The layer's WOTS+C signature reaches the hash of the chains' ends**: with its encoding row's
and chains' prefixes, the signed value `M` in its slot and the layer's values fitting its rows, the
counter encodes `M` and each chain reaches its stream window from its value. -/
theorem sp_wots_sound {P : Sphincs.Bytes} (hP : P.length = 18) {l tree leaf : ℕ}
    (henc : CmdPre ρ spEncCmd (P ++ Sphincs.address l tree Sphincs.AddressType.encoding leaf))
    (hpre : ∀ i < 36, ChainPre (ρ (.c 0)) (ρ (.c 1)) (ρ .kc) i 15
      (fun j => P ++ Sphincs.address l tree Sphincs.AddressType.chain leaf i j))
    (hs : Cmd.SatList rd ρ spLayerRef.body) {M : List UInt8} (hM : SlotOf (ρ (.m 0)) (ρ (.m 1)) M)
    {vals : SpSlot → Vector UInt8 18} (hfit : SpLayerFits ρ l vals) :
    Id.run (Sphincs.wotsPublicKeyFromSignature (m := Id) keccakF1600 P l tree leaf M
      ((vals (.ctr l)).toList.take 4 ++ spChainBytes vals l)) =
      some (Id.run (Sphincs.tweakableHash (m := Id) keccakF1600 P
        (Sphincs.address l tree Sphincs.AddressType.wotsPublicKey leaf)
        ((List.range Sphincs.chainCount).flatMap (spEnd ρ)))) := by
  rw [show spLayerRef.body = spEncCmd :: .inK (.v .lane) (.v .lane) :: (spRanges ++ spGroups ++ spKey) from rfl,
    Cmd.satList_cons, Cmd.satList_cons, Cmd.satList_append, Cmd.satList_append] at hs
  obtain ⟨-, -, ⟨-, hgr⟩, -⟩ := hs
  obtain ⟨hg, hbytes, hsum⟩ := sp_groups_sound hgr
  have hk : ∀ g < 18, spGrpArm ρ g < 256 := fun g h => (hg g h).1
  have he := sp_enc_out henc hM hfit.1
  rw [hbytes] at he
  have hM18 := hM.length
  have hdig : Id.run (Sphincs.digits (m := Id) keccakF1600 P l tree leaf M ((vals (.ctr l)).toList.take 4)) =
      (List.range Sphincs.chainCount).map (spDigit ρ) := by
    rw [sp_digits_nibbles l tree leaf (by simp [hP, hM18]), ← sp_nibbles he.symm hk, kstep,
      List.append_assoc, List.append_assoc]
  have h4 : ((vals (.ctr l)).toList.take 4).length = 4 := by simp
  have hch : (spChainBytes vals l).length = Sphincs.chainCount * Sphincs.valueBytes := by
    simp [spChainBytes, length_valsBytes, Sphincs.chainCount, Sphincs.valueBytes, Nat.mul_comm]
  unfold Sphincs.wotsPublicKeyFromSignature
  rw [List.take_left' h4, List.drop_left' h4, Id.run_bind, hdig, sp_digits_sum hsum,
    ite_eq_right (by simp), Id.run_bind, spChainBytes, chunks_valsBytes, zipIdx_map_range,
    mapM_id, List.map_map]
  have hends : ((List.range Sphincs.chainCount).map fun i => Id.run (Sphincs.chain (m := Id) keccakF1600 P l tree
      leaf i (vals (.chain l i)).toList (((List.range Sphincs.chainCount).map (spDigit ρ)).getD i 0)
      (Sphincs.chainLength - 1))) = (List.range Sphincs.chainCount).map (spEnd ρ) := by
    refine List.map_congr_left fun i hi => ?_
    have hi : i < 36 := List.mem_range.mp hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show i < Sphincs.chainCount from hi), Option.map_some,
      Option.getD_some]
    exact sp_chain_end hP hpre hg hfit hi
  simp only [Function.comp_def]
  rw [hends, ← List.flatMap_def]
  rfl

/-! ## The layer's cells -/

/-- **The words a layer's call reads**: `P` in its QP cells, the layer at lane `2`'s byte `2`, and in
its chain cell the key's tree at `x^40` and its leaf. -/
structure SpLayerCells (ρ : LName → E) (P : List UInt8) (l tree leaf : ℕ) : Prop where
  length : P.length = 18
  low0 : (ρ (.c 0)).limb 0 = 0
  lane0 : ((ρ (.c 0)).limb 1).lane = littleEndianLane P 0
  lane1 : ((ρ (.c 1)).limb 0).lane = littleEndianLane P 1
  lane2 : ((ρ (.c 1)).limb 1).lane = littleEndianLane P 2 ^^^ UInt64.ofNat (2 ^ 16 * l)
  layer_lt : l < 256
  tree_lt : tree < 2 ^ 24
  leaf_lt : leaf < 2 ^ 32
  kc : ρ .kc = word (2 ^ 40 * tree + leaf) 0

/-- An address type between the key's tree and its leaf. -/
theorem xor_type {tree t leaf : ℕ} (ht : t < 256) (hl : leaf < 2 ^ 32) :
    (2 ^ 40 * tree + leaf) ^^^ 2 ^ 32 * t = 2 ^ 40 * tree + 2 ^ 32 * t + leaf := by
  have hm : ∀ a b : ℕ, 2 ^ 32 * a ^^^ 2 ^ 32 * b = 2 ^ 32 * (a ^^^ b) := fun a b => by
    have e : ∀ x : ℕ, 2 ^ 32 * x = x <<< 32 := fun x => by rw [Nat.shiftLeft_eq, Nat.mul_comm]
    rw [e, e, e, Nat.shiftLeft_xor_distrib]
  rw [show 2 ^ 40 * tree + leaf = 2 ^ 32 * (2 ^ 8 * tree) + leaf by ring,
    ← LeanVM.Guest.Value.two_pow_mul_xor hl, Nat.xor_assoc, Nat.xor_comm leaf, ← Nat.xor_assoc, hm,
    LeanVM.Guest.Value.two_pow_mul_xor (s := 8) (show t < 2 ^ 8 by omega), LeanVM.Guest.Value.two_pow_mul_xor hl]
  ring

/-- **The chain cell with a type**: `x^40 τ + e` plus the type `x^32 t` is `x^40 τ + x^32 t + e`. -/
theorem kc_type {tree leaf t : ℕ} (ht : t < 256) (hl : leaf < 2 ^ 32) :
    (word (2 ^ 40 * tree + leaf) 0 + word (2 ^ 32 * t) 0).limb 0 = K.ofBits (2 ^ 40 * tree + 2 ^ 32 * t + leaf) := by
  rw [limb_add, show (word (2 ^ 40 * tree + leaf) 0).limb 0 = K.ofBits (2 ^ 40 * tree + leaf) from rfl,
    show (word (2 ^ 32 * t) 0).limb 0 = K.ofBits (2 ^ 32 * t) from rfl, ← K.ofBits_xor, xor_type ht hl]

/-- A chain cell's high limb is zero. -/
theorem word_limb1_zero (n : ℕ) : (word n 0).limb 1 = 0 := K.ofBits_zero

/-- **Chain `i`'s rows read `P` and the step's address.** -/
theorem sp_chainPre {P : Sphincs.Bytes} {l tree leaf : ℕ} (hc : SpLayerCells ρ P l tree leaf) {i : ℕ}
    (hi : i < 36) : ChainPre (ρ (.c 0)) (ρ (.c 1)) (ρ .kc) i 15
      (fun j => P ++ Sphincs.address l tree Sphincs.AddressType.chain leaf i j) := by
  intro j hj f cells hk hsh e0 e1 e2
  refine rowPrefix_sp hc.length (by rw [e0]; exact hc.low0) (by rw [e0]; exact hc.lane0)
    (by rw [e1]; exact hc.lane1) (by rw [e1]; exact hc.lane2) hc.layer_lt hc.tree_lt (by decide) hc.leaf_lt
    (by omega) (by omega) (lane3_kp hk ?_) (lane4_plain hsh ?_ (by omega) (by omega))
  · rw [e2, hc.kc]
    show K.ofBits _ = _
    congr 1
  · rw [e2, hc.kc, word_limb1_zero]

/-- **A row over a typed address of the key**: the QP cells, the chain cell plus the type `x^32 t`,
no shift and a zero immediate read `P` and the address of type `t`, its words zero. -/
theorem sp_typePre {P : Sphincs.Bytes} {l tree leaf : ℕ} (hc : SpLayerCells ρ P l tree leaf) {f : KeccakFlags}
    (hk : f.kp = true) (hsh : f.shift = none) {cells : Fin 13 → E} (e0 : cells 0 = ρ (.c 0))
    (e1 : cells 1 = ρ (.c 1)) {t : ℕ} (ht : t < 256) (e2 : cells 2 = ρ .kc + word (2 ^ 32 * t) 0) :
    RowPrefix f cells (K.ofBits 0) (P ++ Sphincs.address l tree t leaf) := by
  refine rowPrefix_sp (keyPair := leaf) (w2 := 0) (w3 := 0) hc.length (by rw [e0]; exact hc.low0)
    (by rw [e0]; exact hc.lane0) (by rw [e1]; exact hc.lane1) (by rw [e1]; exact hc.lane2) hc.layer_lt hc.tree_lt
    ht hc.leaf_lt (by decide) (by decide) (lane3_kp hk ?_) ?_
  · rw [e2, hc.kc, kc_type ht hc.leaf_lt]
  · simp only [lane4, hsh, e2, hc.kc, limb_add, word_limb1_zero]
    decide

/-- **The encoding row reads `P` and the encoding's address.** -/
theorem sp_encPre {P : Sphincs.Bytes} {l tree leaf : ℕ} (hc : SpLayerCells ρ P l tree leaf) :
    CmdPre ρ spEncCmd (P ++ Sphincs.address l tree Sphincs.AddressType.encoding leaf) :=
  sp_typePre hc (by decide) (by decide) rfl rfl (by decide) rfl

/-! ## The key -/

/-- The key's stream: the 41 cells, the last the hinted lane and the padding's first byte, then the
padding's zeros and its last byte. -/
def spStream (ρ : LName → E) : List E :=
  (List.range 41).map (fun m => (spSt m).eval ρ) ++ [0, 0, 0, 0, 0, 0, 0, word (2 ^ 63) 0]

theorem getD_spStream (ρ : LName → E) {m : ℕ} (hm : m < 41) : (spStream ρ).getD m 0 = (spSt m).eval ρ := by
  rw [spStream, List.getD_append _ _ _ _ (by simpa using hm), List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hm]
  rfl

/-- The stream's hinted cells. -/
def spStreamT (ρ : LName → E) : List E := (List.range 40).map fun m => ρ (.st m)

theorem length_spStreamT (ρ : LName → E) : (spStreamT ρ).length = 40 := by simp [spStreamT]

/-- The stream's last cell: the lane, the padding's first byte at `y`. -/
theorem spSt_last (ρ : LName → E) (hl : IsInK (ρ .lane)) :
    (spSt 40).eval ρ = E.ofLimbs ((ρ .lane).limb 0) (K.ofBits 1) := by
  show ρ .lane + yW = _
  generalize ρ .lane = x at hl ⊢
  obtain ⟨a, c⟩ := x
  have hc : c = 0 := by simpa [IsInK, E.limb] using hl
  subst hc
  show E.ofLimbs (a + K.ofBits 0) (0 + K.ofBits 1) = E.ofLimbs a (K.ofBits 1)
  rw [K.ofBits_zero, add_zero, zero_add]

theorem spStream_split (ρ : LName → E) :
    spStream ρ = spStreamT ρ ++ (spSt 40).eval ρ :: [0, 0, 0, 0, 0, 0, 0, word (2 ^ 63) 0] := by
  rw [spStream, show (41 : ℕ) = 40 + 1 from rfl, List.range_succ, List.map_append, List.map_singleton,
    List.append_assoc, List.singleton_append, spStreamT]
  congr 1

/-- **The stream**: its hinted cells, the lane with the padding's first byte, the padding's rest. -/
theorem spStream_eq (ρ : LName → E) (hl : IsInK (ρ .lane)) :
    spStream ρ = spStreamT ρ ++ E.ofLimbs ((ρ .lane).limb 0) (K.ofBits 1) ::
      [0, 0, 0, 0, 0, 0, 0, word (2 ^ 63) 0] := by
  rw [spStream_split, spSt_last ρ hl]

/-- **The chains' ends tile the stream**: the hinted cells' bytes, then the lane's. -/
theorem spEnds_eq (ρ : LName → E) (hl : IsInK (ρ .lane)) :
    (List.range 36).flatMap (spEnd ρ) = cellsBytes (spStreamT ρ) ++ K.toBytes ((ρ .lane).limb 0) := by
  have hlen : (spStream ρ).length = 49 := by simp [spStream]
  have h1 : (List.range 36).flatMap (spEnd ρ) = (cellsBytes (spStream ρ)).take (18 * 36) := by
    rw [take_eq_flatMap_values]
    refine List.flatMap_congr fun i hi => ?_
    have hi := List.mem_range.mp hi
    show streamWindow _ ((spSt ((48 + 18 * i) / 16 - 3)).eval ρ) ((spSt ((48 + 18 * i) / 16 - 3 + 1)).eval ρ) = _
    rw [show (48 + 18 * i) / 16 - 3 = 18 * i / 16 by omega, ← getD_spStream ρ (m := 18 * i / 16) (by omega),
      ← getD_spStream ρ (m := 18 * i / 16 + 1) (by omega), streamWindow_cellsBytes _ _ (by rw [hlen]; omega)]
  have hT : (cellsBytes (spStreamT ρ)).length = 640 := by rw [length_cellsBytes, length_spStreamT]
  have hK : (K.toBytes ((ρ .lane).limb 0)).length = 8 := by simp [K.toBytes, length_wordBytes]
  rw [h1, spStream_eq ρ hl, cellsBytes_append, cellsBytes_cons,
    show cellBytes (E.ofLimbs ((ρ .lane).limb 0) (K.ofBits 1)) =
      K.toBytes ((ρ .lane).limb 0) ++ K.toBytes (K.ofBits 1) from rfl,
    show 18 * 36 = 640 + 8 from rfl, List.take_add, List.take_left' hT, List.drop_left' hT, List.append_assoc,
    List.take_left' hK]

/-- The message the key's blocks absorb: the prefix, then the stream. -/
def spKeyMsg (pre : List UInt8) (ρ : LName → E) : List UInt8 := pre ++ cellsBytes (spStream ρ)

/-- **The blocks' message holds the padded key input.** -/
theorem spKeyMsg_take {pre : List UInt8} (hpre : pre.length = 40) (ρ : LName → E) (hl : IsInK (ρ .lane)) :
    (spKeyMsg pre ρ).take (rate * 6) = padBytes (pre ++ (List.range 36).flatMap (spEnd ρ)) := by
  rw [spKeyMsg, spStream_eq ρ hl, spEnds_eq ρ hl, ← List.append_assoc]
  exact stream_padLane hpre _ _ 6 (by rw [length_spStreamT]; rfl)

theorem sp_parity_succ (b : ℕ) : (b % 2 == 1) = ((b + 1) % 2 == 0) :=
  Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; omega)

/-- A row that reads no value nor digest reads its thirteen words as they are. -/
theorem sp_cellsOf_eq {f : KeccakFlags} (hd : f.dig = false) (hs : f.start = false) (ws : List E) :
    cellsOf f ws = cells13 ws := by
  funext c
  simp [cellsOf, KeccakFlagBits.unread, hd, hs]

/-- The states the key's blocks compute over the message `M`: the first absorbs it into the zero
state, block `b + 1` the message's bytes from `136 (b + 1)` into block `b`'s. -/
def spKeyO (M : List UInt8) : ℕ → KeccakState
  | 0 => keccakF1600 (xorRate zeroState M)
  | b + 1 => absorbBlock (spKeyO M b) (M.drop (rate * (b + 1)))

/-- The key's first block's flags. -/
abbrev spKeyBits0 : KeccakFlagBits := { odd := true, kp := true, st := true }

/-- A middle block's flags: its parity's layout, its state written in the next block's. -/
abbrev spMidBits (b : ℕ) : KeccakFlagBits := { odd := b % 2 == 0, st := true, outOdd := b % 2 == 1 }

theorem spMidBits_valid (b : ℕ) : (spMidBits b).valid = true := by
  unfold spMidBits
  cases (b % 2 == 0) <;> cases (b % 2 == 1) <;> rfl

/-- The key's first block's read words. -/
def spKeyIns0 : List (Tm LName) :=
  [.v (.c 0), .v (.c 1), .add (.v .kc) (kn spPkType), spSt 0, spSt 1, spSt 2, spSt 3, spSt 4, spSt 5] ++ capZero

/-- Block `b`'s read words: the stream's nine cells from `(17 b + 1) / 2 - 3` XORed into the state's
rate cells, its capacity cells. -/
def spBlockIns (b : ℕ) : List (Tm LName) :=
  (List.range 9).map (fun j => .add (spSt ((17 * b + 1) / 2 - 3 + j)) (spS (13 * (b - 1) + j))) ++
    (List.range 4).map (fun j => spS (13 * (b - 1) + 9 + j))

theorem spKey_eq : spKey = .keccak spKeyIns0 (spStateRun 0) 0 (.ofBits spKeyBits0) ::
    (List.range' 1 4).map (fun b => .keccak (spBlockIns b) (spStateRun b) 0 (.ofBits (spMidBits b))) ++
    [spKeyLast] := rfl

theorem spStateRun_getD (ρ : LName → E) (b : ℕ) (c : Fin 13) :
    ((spStateRun b).map (Tm.eval ρ)).getD c.val 0 = ρ (.state (13 * b + c.val)) := by
  obtain ⟨k, hk⟩ := c
  simp [spStateRun, List.getD_eq_getElem?_getD, hk, Tm.eval]

/-- **A continued block of the key**: a plain row in block `b`'s layout whose cells are the state
block `b - 1` computed plus the stream's nine cells from `(17 b + 1) / 2 - 3` writes block `b`'s
state. -/
theorem sp_key_block {pre : List UInt8} (hpre : pre.length = 40) {b : ℕ} (hb : 1 ≤ b) {flags : KeccakFlags}
    (hf : plainFlags flags = true) (hodd : flags.odd = (b % 2 == 0)) {ins outs : List E} {v : Vector UInt8 18}
    (h : KeccakHolds flags ins outs 0 v)
    (hI : ∀ c : Fin 13, cells13 ins c = cellsOfState (spKeyO (spKeyMsg pre ρ) (b - 1)) flags.odd c +
      if c.val < 9 then (spStream ρ).getD ((17 * b + 1) / 2 - 3 + c.val) 0 else 0) :
    KeccakWrites flags (spKeyO (spKeyMsg pre ρ) b) outs := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hI
  refine h.out_stream hf hb hodd hpre (S := spStream ρ) (O := spKeyO (spKeyMsg pre ρ) b') fun c => ?_
  rw [withImmediate_zero, hI c, List.getD_drop]

/-- **The key's six blocks over the stream**, the first reading the 40-byte prefix `pre`: the last
writes into the key's slot the first 18 bytes of Keccak-256 of `pre` and the chains' ends. -/
theorem sp_key_sound (hs : Cmd.SatList rd ρ spKey) {pre : List UInt8} (hpre : pre.length = 40)
    (hl : IsInK (ρ .lane))
    (hp0 : RowPrefix (.ofBits spKeyBits0) (cells13 (spKeyIns0.map (Tm.eval ρ))) (K.ofBits 0) pre) :
    SlotOf (ρ (.key 0)) (ρ (.key 1))
      ((digestBytes (keccak256 (pre ++ (List.range 36).flatMap (spEnd ρ)))).take 18) := by
  rw [spKey_eq, Cmd.satList_append, Cmd.satList_cons] at hs
  obtain ⟨⟨h0, hB⟩, hlast⟩ := hs
  set M := spKeyMsg pre ρ
  -- the first block
  have hs0 : ∀ c : Fin 13, ρ (.state c.val) = cellsOfState (spKeyO M 0) false c := by
    obtain ⟨-, -, v, input, hin, hwr⟩ := h0
    rw [sp_cellsOf_eq (by decide) (by decide)] at hin
    have hS : ∀ c : Fin 13, 3 ≤ c.val → c.val < 9 →
        cells13 (spKeyIns0.map (Tm.eval ρ)) c = (spStream ρ).getD (c.val - 3) 0 := by
      intro c h3 h9
      obtain ⟨k, hk⟩ := c
      simp only at h3 h9
      interval_cases k <;> (rw [getD_spStream _ (by norm_num)]; rfl)
    have hcap : ∀ c : Fin 13, 9 ≤ c.val → cells13 (spKeyIns0.map (Tm.eval ρ)) c = 0 := by
      intro c h9
      obtain ⟨k, hk⟩ := c
      simp only at h9
      interval_cases k <;> rfl
    rw [keccakInput_streamHead (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hp0 hS hcap] at hin
    intro c
    have e := hwr.cell (by decide) c
    rw [← Option.some.inj hin, spStateRun_getD, show (KeccakFlags.ofBits spKeyBits0).outOdd = false by decide,
      Nat.mul_zero, Nat.zero_add] at e
    exact e
  -- the middle blocks
  have hmid : ∀ b ≤ 4, ∀ c : Fin 13, ρ (.state (13 * b + c.val)) =
      cellsOfState (spKeyO M b) (b % 2 == 1) c := by
    intro b
    induction b with
    | zero => intro _ c; simpa using hs0 c
    | succ b ih =>
      intro hb c
      obtain ⟨-, -, v, hv⟩ := (satList_map.mp hB) (b + 1) (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      have e := ofBits_bits (spMidBits_valid (b + 1))
      have hw := sp_key_block (ρ := ρ) (flags := .ofBits (spMidBits (b + 1))) hpre (b := b + 1) (by omega)
        (by simp [plainFlags, e]) (by simp [e]) hv (fun c => by
          rw [Nat.add_sub_cancel]
          have hI : cells13 ((spBlockIns (b + 1)).map (Tm.eval ρ)) c =
              if c.val < 9 then (spSt ((17 * (b + 1) + 1) / 2 - 3 + c.val)).eval ρ + ρ (.state (13 * b + c.val))
              else ρ (.state (13 * b + c.val)) := by
            fin_cases c <;> rfl
          rw [hI, ih (by omega) c]
          rw [show (KeccakFlags.ofBits (spMidBits (b + 1))).odd = (b % 2 == 1) by simp [e, sp_parity_succ]]
          by_cases h9 : c.val < 9
          · rw [ite_eq_left h9, ite_eq_left h9, getD_spStream _ (by omega), add_comm]
          · rw [ite_eq_right h9, ite_eq_right h9, add_zero])
      have e2 := hw.cell (by simp [e]) c
      rw [spStateRun_getD] at e2
      rw [e2]
      simp [e]
      rfl
  -- the last block
  have hS40 : ∀ c : Fin 13, (if c.val < 9 then (spStream ρ).getD ((17 * 5 + 1) / 2 - 3 + c.val) 0 else 0) =
      [(spSt 40).eval ρ, 0, 0, 0, 0, 0, 0, 0, word (2 ^ 63) 0].getD c.val 0 := by
    intro c
    rw [spStream_split, show (17 * 5 + 1) / 2 - 3 = 40 from rfl]
    split_ifs with h9
    · rw [List.getD_append_right _ _ _ _ (by rw [length_spStreamT]; omega), length_spStreamT,
        Nat.add_sub_cancel_left]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      rfl
  have hkey : SlotOf (ρ (.key 0)) (ρ (.key 1)) (outputValue (spKeyO M 5)) := by
    obtain ⟨-, -, v, hv⟩ := (Cmd.satList_cons.mp hlast).1
    have hw := sp_key_block (ρ := ρ) (flags := .ofBits { w0 := true, w1 := true, trunc := true }) hpre (b := 5)
      (by omega) (by decide) (by decide) hv (fun c => by
        have hp := hmid 4 le_rfl c
        rw [show ((4 : ℕ) % 2 == 1) = false from rfl] at hp
        show _ = cellsOfState (spKeyO M 4) false c + _
        rw [← hp, hS40 c]
        fin_cases c <;> first | exact add_comm _ _ | exact (add_zero _).symm)
    unfold KeccakWrites at hw
    rw [ite_eq_right (by decide)] at hw
    obtain ⟨e0, e1⟩ := hw
    have a0 := e0 (by decide)
    have a1 := e1 (by decide)
    simp only [List.map_cons, List.map_nil, Tm.eval, List.getD_cons_zero, List.getD_cons_succ] at a0 a1
    rw [a0, a1]
    exact slotOf_output _
  -- the hash
  have hlen : (pre ++ (List.range 36).flatMap (spEnd ρ)).length = 688 := by
    rw [List.length_append, hpre, spEnds_eq ρ hl, List.length_append, length_cellsBytes, length_spStreamT]
    simp [K.toBytes, length_wordBytes]
  have hd := stream_digest (pre := pre) (S := spStream ρ) (B := 6) (O := spKeyO M)
    (data := pre ++ (List.range 36).flatMap (spEnd ρ)) rfl
    (fun b hb _ => by obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩; rfl)
    (by rw [hlen]; rfl) (spKeyMsg_take hpre ρ hl)
  rw [← hd]
  exact hkey

/-! ## The layer -/

/-- The key's first block reads `P` and the key's address. -/
theorem sp_keyPre {P : Sphincs.Bytes} {l tree leaf : ℕ} (hc : SpLayerCells ρ P l tree leaf) :
    RowPrefix (.ofBits spKeyBits0) (cells13 (spKeyIns0.map (Tm.eval ρ))) (K.ofBits 0)
      (P ++ Sphincs.address l tree Sphincs.AddressType.wotsPublicKey leaf) :=
  sp_typePre hc (by decide) (by decide) rfl rfl (by decide) rfl

/-- **`sp_layer`'s meaning**: with its cells reading `P`, the layer, the key's tree and its leaf, the
signed value `M` in its slot and the layer's values fitting its rows, the layer's WOTS+C signature
reaches the key its returned slot holds. -/
theorem sp_layer_sound {P : Sphincs.Bytes} {l tree leaf : ℕ} (hc : SpLayerCells ρ P l tree leaf)
    (hs : Cmd.SatList rd ρ spLayerRef.body) {M : List UInt8} (hM : SlotOf (ρ (.m 0)) (ρ (.m 1)) M)
    {vals : SpSlot → Vector UInt8 18} (hfit : SpLayerFits ρ l vals) :
    ∃ K, Id.run (Sphincs.wotsPublicKeyFromSignature (m := Id) keccakF1600 P l tree leaf M
        ((vals (.ctr l)).toList.take 4 ++ spChainBytes vals l)) = some K ∧
      SlotOf (ρ (.key 0)) (ρ (.key 1)) K := by
  refine ⟨_, sp_wots_sound hc.length (sp_encPre hc) (fun i hi => sp_chainPre hc hi) hs hM hfit, ?_⟩
  rw [show spLayerRef.body = spEncCmd :: .inK (.v .lane) (.v .lane) :: (spRanges ++ spGroups ++ spKey) from rfl,
    Cmd.satList_cons, Cmd.satList_cons, Cmd.satList_append] at hs
  obtain ⟨-, ⟨hl, -⟩, -, hk⟩ := hs
  exact sp_key_sound hk (by simp [hc.length]) hl (sp_keyPre hc)

end
end LeanVM.Guest.B1.Sig
