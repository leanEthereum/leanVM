/-
  LeanVM.Guest.B1.Sig.XmssSoundG

  The codeword's groups and the chains they walk, from `verify_lean_xmss`'s commands: the digest's
  bytes, their digit sum and each chain's end as a walk from the signature's value.
-/

module

public import LeanVM.Guest.B1.Sig.XmssRef
public import LeanVM.Guest.B1.Sig.XmssWots
public import LeanVM.Guest.B1.Sig.Addr
public import LeanVM.Guest.B1.Sig.ClaimHint
import LeanVM.Parameters.Generator
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The groups and the chains

Each of the twenty groups' dispatches takes the arm `v` of its selector (`xgArm`: the `match` pins
`groups[g]` to `g^v`), which fixes the group's four digits, its product and its encoding. The
products multiply to `g` to the digit sums (`xgProd`), the encodings assemble the digest's two
cells (`xgEnc_low`, `xgEnc_high`), so the slot `D` the digest's cells hold has byte `g` the arm `v`
of group `g` (`xGroups_bytes`). Then `D` is a codeword (`xGroups_digest`: twenty bytes of digit sum
`160`) and every chain's end is the walk from its digit (`xGroups_chains`): in arm `v`, chain
`i = 4 g + j` is `wotsChain` from the digit `byteDigit v j`, each step a one-value row
(`thValue_sat`) over the prefix `P ‖ address 0 0 0 e i j` (`xChainPre_eval`, `thPre_address`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader} {ρ : XName → E}

/-! ## Numbers as words -/

/-- A word of a number below `2^128` is its bit pattern. -/
theorem wordN_eq_eOfNat192 {n : ℕ} (h : n < 2 ^ 128) : wordN n = eOfNat192 n := by
  unfold wordN word eOfNat192
  rw [K.ofBits_mod, Nat.div_eq_of_lt h]

/-- `x^s` as a `K` word, `s < 64`. -/
theorem word_two_pow_eq_gen {s : ℕ} (hs : s < 64) : word (2 ^ s) 0 = gen ^ s := by
  rw [word_eq_eOfNat, gen_pow_eq_eOfNat hs]

theorem digSum_eq (v : ℕ) : digSum v = digitSum4 v := by
  unfold digSum digitSum4 byteDigit
  norm_num
  omega

/-! ## A group's arm -/

/-- The arm a group's dispatch takes: the exponent of its selector. -/
noncomputable def xgArm (ρ : XName → E) (g : ℕ) : ℕ := logG (ρ (.grp g)) 256

/-- **A group's dispatch takes the arm of its selector's exponent**, below `256`. -/
theorem xgGroup_arm {g : ℕ}
    (hm : Cmd.SatList rd ρ [.match_ (.v (.grp g)) ((List.range 256).map (lxGroup g))]) :
    xgArm ρ g < 256 ∧ Cmd.SatList rd ρ (lxGroup g (xgArm ρ g)) := by
  have hm1 : Cmd.SatArms rd ρ (ρ (.grp g)) 0 ((List.range 256).map (lxGroup g)) :=
    (Cmd.satList_cons.mp hm).1
  obtain ⟨i, hi, e, hs⟩ := (Cmd.satArms_iff 0 _).mp hm1
  simp only [List.length_map, List.length_range] at hi
  have hk : xgArm ρ g = i := logG_eq hi (by norm_num) (by simpa using e)
  rw [hk]
  exact ⟨hi, by simpa using hs⟩

/-- The pieces `xGroups` gives: each group's dispatch at its arm, and the last three commands. -/
theorem xGroups_split (hg : Cmd.SatList rd ρ xGroups) :
    (∀ g < 20, xgArm ρ g < 256 ∧ Cmd.SatList rd ρ (lxGroup g (xgArm ρ g))) ∧
      ρ (.dig 0) = ρ (.encd 15) ∧ ρ (.dig 1) = ρ (.encd 19) ∧ ρ (.prod 19) = xTargetW := by
  rw [xGroups, Cmd.satList_append, Cmd.satList_unroll] at hg
  obtain ⟨hA, hB⟩ := hg
  refine ⟨fun g hg20 => xgGroup_arm (hA g (Nat.zero_le _) hg20), ?_⟩
  simpa [Cmd.SatList, Cmd.Sat, Tm.eval] using hB

/-- A group arm's commands: its four chains, its product and its encoding. -/
theorem lxGroup_split {g k : ℕ} (h : Cmd.SatList rd ρ (lxGroup g k)) :
    (∀ j < 4, Cmd.SatList rd ρ (xChain (4 * g + j) k (byteDigit k j))) ∧
      ρ (.prod g) = (prodTerm g k).eval ρ ∧ ρ (.encd g) = (encTerm g k).eval ρ := by
  simp only [lxGroup, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons, Cmd.Sat] at h
  exact ⟨fun j hj => h.1 j (Nat.zero_le _) hj, h.2.1, h.2.2.1⟩

/-! ## The products -/

/-- **The products**: after group `g`, `g` to the digit sums of the groups so far. -/
theorem xgProd (hp : ∀ g < 20, ρ (.prod g) = (prodTerm g (xgArm ρ g)).eval ρ) :
    ∀ g < 20, ρ (.prod g) = gen ^ ∑ g' ∈ Finset.range (g + 1), digitSum4 (xgArm ρ g') := by
  intro g hg
  have hw : ∀ g', word (2 ^ digSum (xgArm ρ g')) 0 = gen ^ digitSum4 (xgArm ρ g') := fun g' => by
    rw [digSum_eq, word_two_pow_eq_gen (by have := digitSum4_le (xgArm ρ g'); omega)]
  induction g with
  | zero =>
    rw [hp 0 (by omega)]
    simp only [prodTerm, ↓reduceIte, xPow, kn, Tm.eval, hw, Nat.zero_add, Finset.sum_range_one]
  | succ g ih =>
    rw [hp (g + 1) hg]
    simp only [prodTerm, Nat.add_one_ne_zero, ↓reduceIte, xPow, kn, Tm.eval, Nat.add_sub_cancel, hw]
    rw [ih (by omega), ← pow_add, Finset.sum_range_succ _ (g + 1)]

/-- **The digits sum to leanXMSS's target**, from the last product. -/
theorem xgDigitSum (hp : ∀ g < 20, ρ (.prod g) = (prodTerm g (xgArm ρ g)).eval ρ)
    (ht : ρ (.prod 19) = xTargetW) :
    ∑ g ∈ Finset.range 20, digitSum4 (xgArm ρ g) = 160 := by
  have hT : xTargetW = gen ^ 160 := by
    rw [gen_pow_eq_ofK]; rfl
  have h := (xgProd hp 19 (by norm_num)).symm.trans (ht.trans hT)
  have hle : ∑ g ∈ Finset.range 20, digitSum4 (xgArm ρ g) ≤ 20 * 12 := by
    calc ∑ g ∈ Finset.range 20, digitSum4 (xgArm ρ g) ≤ ∑ _g ∈ Finset.range 20, 12 :=
          Finset.sum_le_sum fun g _ => digitSum4_le _
      _ = 20 * 12 := by simp
  exact gen_pow_inj (by omega) (by norm_num) h

/-! ## The encodings -/

/-- The cell a group's byte is placed in, as a bit pattern. -/
noncomputable def xgByte (ρ : XName → E) (g : ℕ) : E :=
  eOfNat192 (xgArm ρ g * 2 ^ (8 * (g % 16)))

theorem wordN_encConst {g v : ℕ} (hv : v < 256) : wordN (encConst g v) = eOfNat192 (v * 2 ^ (8 * (g % 16))) := by
  apply wordN_eq_eOfNat192
  have : 2 ^ (8 * (g % 16)) ≤ 2 ^ 120 :=
    Nat.pow_le_pow_right (by norm_num) (by have := Nat.mod_lt g (show 0 < 16 by norm_num); omega)
  unfold encConst
  calc v * 2 ^ (8 * (g % 16)) ≤ 255 * 2 ^ 120 := Nat.mul_le_mul (by omega) this
    _ < 2 ^ 128 := by norm_num

/-- A group that starts a cell: its encoding is its byte. -/
theorem xgEnc_start {g : ℕ} (hg : g = 0 ∨ g = 16) (hk : xgArm ρ g < 256)
    (h : ρ (.encd g) = (encTerm g (xgArm ρ g)).eval ρ) : ρ (.encd g) = xgByte ρ g := by
  rw [h]
  simp only [encTerm, hg, ↓reduceIte, cn, Tm.eval]
  exact (wordN_encConst hk)

/-- A group past a cell's first: the encoding before it plus its byte. -/
theorem xgEnc_step {g : ℕ} (h0 : g ≠ 0) (h16 : g ≠ 16) (hk : xgArm ρ g < 256)
    (h : ρ (.encd g) = (encTerm g (xgArm ρ g)).eval ρ) :
    ρ (.encd g) = ρ (.encd (g - 1)) + xgByte ρ g := by
  rw [h]
  unfold encTerm
  rw [ite_eq_right (by omega)]
  by_cases hv : xgArm ρ g = 0
  · rw [ite_eq_left hv]
    simp only [xgByte, hv, zero_mul, eOfNat192_zero, add_zero, Tm.eval]
  · rw [ite_eq_right hv]
    simp only [Tm.eval, xgByte]
    rw [wordN_encConst hk]

/-- **The low cell**: after group `g < 16`, the sum of groups `0` to `g`'s bytes. -/
theorem xgEnc_low (hk : ∀ g < 20, xgArm ρ g < 256)
    (henc : ∀ g < 20, ρ (.encd g) = (encTerm g (xgArm ρ g)).eval ρ) :
    ∀ g < 16, ρ (.encd g) = ∑ g' ∈ Finset.range (g + 1), xgByte ρ g' := by
  intro g hg
  induction g with
  | zero =>
    rw [xgEnc_start (Or.inl rfl) (hk 0 (by omega)) (henc 0 (by omega))]
    simp
  | succ g ih =>
    rw [xgEnc_step (by omega) (by omega) (hk _ (by omega)) (henc _ (by omega)),
      Nat.add_sub_cancel, ih (by omega), Finset.sum_range_succ _ (g + 1)]

/-- **The high cell**: after group `16 + k`, `k < 4`, the sum of groups `16` to `16 + k`'s bytes. -/
theorem xgEnc_high (hk : ∀ g < 20, xgArm ρ g < 256)
    (henc : ∀ g < 20, ρ (.encd g) = (encTerm g (xgArm ρ g)).eval ρ) :
    ∀ k < 4, ρ (.encd (16 + k)) = ∑ g' ∈ Finset.range (k + 1), xgByte ρ (16 + g') := by
  intro k hk4
  induction k with
  | zero =>
    rw [xgEnc_start (Or.inr rfl) (hk 16 (by omega)) (henc 16 (by omega))]
    simp
  | succ k ih =>
    rw [xgEnc_step (by omega) (by omega) (hk _ (by omega)) (henc _ (by omega)),
      show 16 + (k + 1) - 1 = 16 + k by omega, ih (by omega), Finset.sum_range_succ _ (k + 1)]

/-- The digest's slot. -/
abbrev xgDigest (ρ : XName → E) : List UInt8 := slotValue (ρ (.dig 0)) (ρ (.dig 1))

/-- **The digest's bytes are the groups' arms**: byte `g` of the slot the digest cells hold is group
`g`'s arm. -/
theorem xGroups_bytes (hg : Cmd.SatList rd ρ xGroups) :
    xgDigest ρ = (List.range 20).map (fun g => UInt8.ofNat (xgArm ρ g)) ∧
      (∀ g < 20, ((xgDigest ρ).getD g 0).toNat = xgArm ρ g) := by
  obtain ⟨hA, hd0, hd1, -⟩ := xGroups_split hg
  have hk : ∀ g < 20, xgArm ρ g < 256 := fun g hg => (hA g hg).1
  have hs := fun g (hg : g < 20) => lxGroup_split (hA g hg).2
  have henc : ∀ g < 20, ρ (.encd g) = (encTerm g (xgArm ρ g)).eval ρ := fun g hg => (hs g hg).2.2
  have hlo := xgEnc_low hk henc 15 (by norm_num)
  have hhi := xgEnc_high hk henc 3 (by norm_num)
  have hD : xgDigest ρ = (List.range 20).map (fun g => UInt8.ofNat (xgArm ρ g)) := by
    refine digest_bytes (v := xgArm ρ) hk ?_ ?_
    · rw [hd0, hlo]; rfl
    · rw [hd1, show (19 : ℕ) = 16 + 3 from rfl, hhi]; rfl
  refine ⟨hD, fun g hg20 => ?_⟩
  rw [hD, List.getD_eq_getElem?_getD]
  simp only [List.getElem?_map, List.getElem?_range, hg20, Option.map_some, Option.getD_some,
    UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (hk g hg20)

/-- **(a) The digest is a codeword**: its slot is twenty bytes whose digit sums add to `160`. -/
theorem xGroups_digest (hg : Cmd.SatList rd ρ xGroups) :
    (xgDigest ρ).length = 20 ∧
      ∑ g ∈ Finset.range 20, digitSum4 ((xgDigest ρ).getD g 0).toNat = 160 := by
  refine ⟨length_slotValue _ _, ?_⟩
  obtain ⟨hA, -, -, ht⟩ := xGroups_split hg
  have hs := fun g (hg : g < 20) => lxGroup_split (hA g hg).2
  have hb := (xGroups_bytes hg).2
  rw [← xgDigitSum (fun g hg => (hs g hg).2.1) ht]
  exact Finset.sum_congr rfl fun g hgm => by rw [hb g (Finset.mem_range.mp hgm)]

/-! ## A chain's prefix -/

section Context

variable {h : Hint} {rn e : ℕ}

theorem pBytes_take (h : Hint) :
    h.pBytes.take 16 = leBytes (h.p 0) 4 ++ leBytes (h.p 1) 4 ++ leBytes (h.p 2) 4 ++ leBytes (h.p 3) 4 := by
  unfold Hint.pBytes
  exact List.take_left' (by simp)

theorem pBytes_drop (h : Hint) : h.pBytes.drop 16 = leBytes (h.p 4) 4 := by
  unfold Hint.pBytes
  exact List.drop_left' (by simp)

/-- **`EP0`**: `c0` holds `P`'s first sixteen bytes. -/
theorem xC0_bytes (hw : h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn) (ho : h.Ok) :
    cellBytes (xC0.eval ρ) = h.pBytes.take 16 := by
  have e0 : ρ (.h 0) = word (h.p 0) 0 := hw.p 0 (by decide)
  have e1 : ρ (.h 1) = word (h.p 1) 0 := hw.p 1 (by decide)
  have e2 : ρ (.h 2) = word (h.p 2) 0 := hw.p 2 (by decide)
  have e3 : ρ (.h 3) = word (h.p 3) 0 := hw.p 3 (by decide)
  have p0 := ho.p 0 (by decide)
  have p1 := ho.p 1 (by decide)
  have p2 := ho.p 2 (by decide)
  have p3 := ho.p 3 (by decide)
  have hc : xC0.eval ρ = cellOf (h.p 0 + 2 ^ 32 * h.p 1) (h.p 2 + 2 ^ 32 * h.p 3) := by
    simp only [xC0, xh, xPow, kn, yT, Tm.eval, e0, e1, e2, e3]
    rw [pack32 p0 p1, pack32 p2 p3, ← y_word, pack_y]
  rw [hc, cellBytes_cellOf (by omega) (by omega), leBytes_pack32 p0, leBytes_pack32 p2, pBytes_take]
  simp only [List.append_assoc]

/-- **The key pair's T cell** `tc`, as the number a row's prefix reads. -/
theorem xTc_word (hw : h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn) (ho : h.Ok) (he : e < 2 ^ 32)
    (hhis : ∀ k < 4, ρ (.his k) = word (e / 2 ^ (8 * k)) 0) :
    xTc.eval ρ = wordN (h.p 4 + 2 ^ 104 * 0 + 2 ^ 112 * (e / 2 ^ 24 % 256) + 2 ^ 120 * (e / 2 ^ 16 % 256)) := by
  have e4 : ρ (.h 4) = word (h.p 4) 0 := hw.p 4 (by decide)
  have h3 : ρ (.his 3) = word (e / 2 ^ 24 % 256) 0 := by
    rw [hhis 3 (by norm_num), Nat.mod_eq_of_lt (by omega)]
  have h2 : ρ (.his 2) + gen ^ 8 * ρ (.his 3) = word (e / 2 ^ 16 % 256) 0 := by
    have a2 : ρ (.his 2) = word (e / 2 ^ 16) 0 := hhis 2 (by norm_num)
    have a3 : ρ (.his 3) = word (e / 2 ^ 16 / 2 ^ 8) 0 := by
      rw [hhis 3 (by norm_num), Nat.div_div_eq_div_mul]
      norm_num
    rw [a2, a3, byte_word (by omega)]
    rfl
  have p4 := ho.p 4 (by decide)
  have := tc_word (p4 := h.p 4) (b3 := e / 2 ^ 24 % 256) (b2 := e / 2 ^ 16 % 256)
    (by omega) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  simp only [mul_zero, add_zero]
  rw [← this, ← e4, ← h3, ← h2]
  simp only [xTc, xh, yT, xPow, kn, xB, Tm.eval, xHis, ↓reduceIte,
    show (2 : ℕ) ≠ 3 by decide]
  simp only [Nat.reduceAdd]
  have w48 : (word (2 ^ 48) 0 : E) = gen ^ 48 := word_two_pow_eq_gen (s := 48) (by norm_num)
  have w8 : (word (2 ^ 8) 0 : E) = gen ^ 8 := word_two_pow_eq_gen (s := 8) (by norm_num)
  rw [w48, w8, show (gen : E) ^ 56 = gen ^ 8 * gen ^ 48 by rw [← pow_add], y_word]
  ring

/-- **The key pair's cell** `kp`, the word of `kpNum e`. -/
theorem xKp_word (he : e < 2 ^ 32) (hhis : ∀ k < 4, ρ (.his k) = word (e / 2 ^ (8 * k)) 0) :
    xKp.eval ρ = wordN (kpNum e) := by
  have hh : ∀ k, (fun k => if k < 4 then ρ (.his k) else word (e / 2 ^ (8 * k)) 0) k =
      word (e / 2 ^ (8 * k)) 0 := fun k => by
    by_cases hk : k < 4
    · simp only [hk, ↓reduceIte]; exact hhis k hk
    · simp only [hk, ↓reduceIte]
  have := kp_word he hh
  simp only [show (1 : ℕ) < 4 by decide, show (2 : ℕ) < 4 by decide, show (0 : ℕ) < 4 by decide,
    ↓reduceIte] at this
  rw [← this]
  simp only [xKp, xB, xHis, xPow, kn, Tm.eval, show (1 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 3 by decide,
    ↓reduceIte]
  rw [word_two_pow_eq_gen (by norm_num)]
  simp only [Nat.reduceAdd, Nat.zero_add]
  ring

/-- **A chain step's row prefix** is `P ‖ address 0 0 0 e i j`, over the key pair's cell plus
`chainAddr i j`. -/
theorem xChainPre_eval (hw : h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn) (ho : h.Ok) (he : e < 2 ^ 32)
    (hhis : ∀ k < 4, ρ (.his k) = word (e / 2 ^ (8 * k)) 0) {i j : ℕ} (hi : i < 256) (hj : j < 256) :
    thPre (xC0.eval ρ) (xTc.eval ρ)
        ((if chainAddr i j = 0 then xKp else Tm.add xKp (cn (chainAddr i j))).eval ρ) =
      xChainPre h.pBytes e i j := by
  have ha : (if chainAddr i j = 0 then xKp else Tm.add xKp (cn (chainAddr i j))).eval ρ =
      wordN (kpNum e) + wordN (chainAddr i j) := by
    by_cases hz : chainAddr i j = 0
    · rw [ite_eq_left hz, hz, xKp_word he hhis]
      have : wordN 0 = 0 := rfl
      rw [this, add_zero]
    · rw [ite_eq_right hz]
      simp only [Tm.eval, xKp_word he hhis]
  rw [ha]
  exact thPre_address (xC0_bytes hw ho)
    (tcell_thPre (pBytes_drop h) (ho.p 4 (by decide)) (by norm_num) (xTc_word hw ho he hhis))
    (chainAddr_bytes hi hj rfl)

end Context

/-! ## A chain's walk -/

/-- Every command of a mapped list holds. -/
theorem xgSatList_map {X : Type} {rd : Reader} {ρ : X → E} {α : Type} {F : α → Cmd X} :
    ∀ {l : List α}, Cmd.SatList rd ρ (l.map F) ↔ ∀ a ∈ l, (F a).Sat rd ρ
  | [] => by simp [Cmd.SatList]
  | a :: l => by
    rw [List.map_cons, Cmd.satList_cons, xgSatList_map]
    simp

/-- **A chain from a digit below the top**: the rows' last output is the walk from the first
slot's value, step `j` over the prefix `pre j`. -/
theorem wotsChain_walk {X : Type} {rd : Reader} {ρ : X → E} {c0 tc kp : Tm X}
    {slot vals grid : ℕ → Tm X} {i d : ℕ} (hd : d < 3) {pre : ℕ → List UInt8}
    (hpre : ∀ j, j < 3 →
      thPre (c0.eval ρ) (tc.eval ρ)
        ((if chainAddr i j = 0 then kp else Tm.add kp (cn (chainAddr i j))).eval ρ) = pre j)
    (h : Cmd.SatList rd ρ (wotsChain c0 tc kp slot vals grid i d 3)) :
    placedBytes (placeAt (chainEndAt i)) ((chainEndCells vals grid i).map (Tm.eval ρ)) =
      kWalk pre d (3 - d) (slotValue ((slot 0).eval ρ) ((slot 1).eval ρ)) := by
  have hne : d ≠ 3 := by omega
  rw [wotsChain, ite_eq_right hne, xgSatList_map] at h
  have hrow := fun k (hk : k < 3 - d) => h (d + k) (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  let sl : ℕ → List UInt8 := fun u => slotValue ((slot u).eval ρ) ((slot (u + 1)).eval ρ)
  have step : ∀ k, k + 1 < 3 - d → kstep (pre (d + k)) (sl (2 * k)) = sl (2 * k + 2) := by
    intro k hk
    have hr := hrow k (by omega)
    have hj : ¬ d + k + 1 = 3 := by omega
    dsimp only at hr
    rw [ite_eq_right hj, Nat.add_sub_cancel_left] at hr
    have e := thValue_sat hr
    rw [hpre (d + k) (by omega)] at e
    exact e.symm
  have walk : ∀ k, k < 3 - d → sl (2 * k) = kWalk pre d k (sl 0) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have := step k hk
      rw [kWalk_succ, ← ih (by omega), show 2 * (k + 1) = 2 * k + 2 by omega, this]
  obtain ⟨k0, hk0⟩ : ∃ k0, 3 - d = k0 + 1 := ⟨2 - d, by omega⟩
  have hr := hrow k0 (by omega)
  have hj : d + k0 + 1 = 3 := by omega
  dsimp only at hr
  rw [ite_eq_left hj, Nat.add_sub_cancel_left] at hr
  have e := thValue_sat hr
  rw [hpre (d + k0) (by omega)] at e
  rw [e, hk0, kWalk_succ, ← walk k0 (by omega)]

/-- Chain `i`'s signature value, or the grid's value at a top digit of the chains past the first
two: the start of the walk. -/
def xChainVal (ρ : XName → E) (i d : ℕ) : List UInt8 :=
  if 2 ≤ i ∧ d = 3 then gridValue (fun k => (xGrid k).eval ρ) i
  else slotValue (ρ (.start (2 * i))) (ρ (.start (2 * i + 1)))

/-- Chain `i`'s end: the first two chains' in `vals`, the others' in the grid. -/
def xChainEnd (ρ : XName → E) (i : ℕ) : List UInt8 :=
  if i < 2 then slotValue (ρ (.vals (2 * i))) (ρ (.vals (2 * i + 1)))
  else gridValue (fun k => (xGrid k).eval ρ) i

theorem placeAt_chainEndAt {i : ℕ} (hi : 2 ≤ i) : placeAt (chainEndAt i) = gridPlace i := by
  apply Fin.ext
  simp only [placeAt, chainEndAt, gridPlace, show i / 2 ≠ 0 by omega, ↓reduceIte]
  omega

/-- A chain's end cells hold its end. -/
theorem xChainEnd_cells {i : ℕ} :
    placedBytes (placeAt (chainEndAt i)) ((chainEndCells xVals xGrid i).map (Tm.eval ρ)) =
      xChainEnd ρ i := by
  by_cases hi : i < 2
  · have h0 : i / 2 = 0 := by omega
    simp only [chainEndCells, chainEndAt, xChainEnd, h0, hi, ↓reduceIte, List.map_cons, List.map_nil,
      xVals, Tm.eval]
    rfl
  · have h0 : i / 2 ≠ 0 := by omega
    simp only [chainEndCells, xChainEnd, h0, hi, ↓reduceIte, List.map_map, placeAt_chainEndAt (i := i) (by omega),
      gridValue]
    rfl

section Chain

variable {h : Hint} {rn e : ℕ}

/-- **A chain in an arm**: from a digit `d < 4`, chain `i < 80`'s end is the walk from `d` to the
top over its prefixes, from `xChainVal`. -/
theorem xChain_sound (hw : h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn) (ho : h.Ok) (he : e < 2 ^ 32)
    (hhis : ∀ k < 4, ρ (.his k) = word (e / 2 ^ (8 * k)) 0) {i v d : ℕ} (hi : i < 80) (hd : d < 4)
    (hc : Cmd.SatList rd ρ (xChain i v d)) :
    xChainEnd ρ i = kWalk (xChainPre h.pBytes e i) d (3 - d) (xChainVal ρ i d) := by
  unfold xChain at hc
  by_cases h3 : d = 3
  · subst h3
    rw [wotsChain, ite_eq_left rfl] at hc
    simp only [xChainVal, show 3 - 3 = 0 from rfl, kWalk]
    by_cases hi2 : i < 2
    · have h0 : i / 2 = 0 := by omega
      rw [ite_eq_left h0] at hc
      simp only [Cmd.SatList, Cmd.Sat, Tm.eval, xSlot, and_true] at hc
      simp only [xChainEnd, hi2, ↓reduceIte, show ¬ 2 ≤ i by omega, false_and]
      simp only [Nat.add_zero, show 0 < 2 by decide, show 1 < 2 by decide] at hc
      rw [hc.1, hc.2]
      rfl
    · simp only [xChainEnd, hi2, ↓reduceIte, show 2 ≤ i by omega, true_and]
  · have hd3 : d < 3 := by omega
    have := wotsChain_walk hd3 (pre := xChainPre h.pBytes e i)
      (fun j hj => xChainPre_eval hw ho he hhis (by omega) (by omega)) hc
    rw [xChainEnd_cells] at this
    rw [this]
    simp only [xChainVal, h3, and_false, ↓reduceIte, xSlot, Tm.eval, Nat.add_zero,
      show 0 < 2 by decide, show 1 < 2 by decide]

/-- **(b) The chains**: with `D` the digest's slot, every chain `i < 80`'s end is the walk from its
digit `xDigit D i` to the top over its prefixes, from the signature's value (or, at a top digit past
the first two chains, the grid's). -/
theorem xGroups_chains (hg : Cmd.SatList rd ρ xGroups)
    (hw : h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn) (ho : h.Ok) (he : e < 2 ^ 32)
    (hhis : ∀ k < 4, ρ (.his k) = word (e / 2 ^ (8 * k)) 0) :
    ∀ i < 80, xChainEnd ρ i =
      kWalk (xChainPre h.pBytes e i) (xDigit (xgDigest ρ) i) (3 - xDigit (xgDigest ρ) i)
        (xChainVal ρ i (xDigit (xgDigest ρ) i)) := by
  intro i hi
  obtain ⟨hA, -⟩ := xGroups_split hg
  obtain ⟨-, hbytes⟩ := xGroups_bytes hg
  have hg20 : i / 4 < 20 := by omega
  have hsp := (lxGroup_split (hA _ hg20).2).1 (i % 4) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at hsp
  have hdig : xDigit (xgDigest ρ) i = byteDigit (xgArm ρ (i / 4)) (i % 4) := by
    rw [xDigit, hbytes _ hg20]
  rw [hdig]
  exact xChain_sound hw ho he hhis hi (by unfold byteDigit; exact Nat.mod_lt _ (by norm_num)) hsp

end Chain

end
end LeanVM.Guest.B1.Sig
