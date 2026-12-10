/-
  LeanVM.Guest.B1.Sig.XmssWots

  `verify_lean_xmss`'s one-time signature, from its commands: each chain's end is the chain
  recovered from its value, and the digit groups spell the digest's bytes and sum to the target.
-/

module

public import LeanVM.Guest.B1.Sig.XmssSig
public import LeanVM.Guest.B1.Sig.WotsChain
public import LeanVM.Guest.B1.Sig.KBlock
public import Mathlib.Algebra.BigOperators.Fin
import Common.Codec
import LeanVM.Parameters.Field
import LeanVM.Parameters.Generator
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# `verify_lean_xmss`'s one-time signature

Every chain row is a fresh odd `KECCAK` over `P ‖ ADRSc ‖ value`: `chain_rowPrefix` gives its first
40 bytes (`P`'s cells, the key's cell read big endian, the immediate), so a chain's end is the walk
of its start over the steps' prefixes (`wotsChain_sound`), each step `Th`'s 18 bytes
(`chain_value`): the chain recovered from its value (`chain_sound`). A group's dispatch takes the
arm of its byte (`group_arm`); the products and the encodings the arms assign spell the digit sum
(`digit_sum`) and the digest's bytes (`digest_bytes`). `xGroups_sound` gathers them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## A chain step's prefix -/

/-- `P`'s 18 bytes then a chain step's address: chain `i`, step `j`, key `idx`. -/
def chainPre (P : HashSig.PublicParameter) (idx i j : ℕ) : List UInt8 :=
  HashSig.littleEndianBytes 18 P ++ LeanXmss.addressBytes (LeanXmss.addressFields 0 idx i j)

theorem length_chainPre (P : HashSig.PublicParameter) (idx i j : ℕ) : (chainPre P idx i j).length = 40 := by
  simp [chainPre, HashSig.littleEndianBytes, LeanXmss.addressBytes, HashSig.bigEndianBytes]

/-- **A chain row's prefix**: `P`'s cells, the key's cell read big endian, the immediate. -/
theorem chain_rowPrefix {f : KeccakFlags} (hkp : f.kp = true) (hsh : f.shift = none) {cells : Fin 13 → E}
    {P : HashSig.PublicParameter} {idx i j : ℕ}
    (h0 : cells 0 = E.ofLimbs 0 (K.ofLane (littleEndianLane (HashSig.littleEndianBytes 18 P) 0)))
    (h1 : cells 1 = E.ofLimbs (K.ofLane (littleEndianLane (HashSig.littleEndianBytes 18 P) 1))
      (K.ofLane (littleEndianLane (HashSig.littleEndianBytes 18 P) 2)))
    (h2 : cells 2 = ofK (K.ofBits idx)) (hidx : idx < 2 ^ 32) (hi : i < 256) (hj : j < 256)
    {imm : ℕ} (himm : imm = chainImm i j) :
    RowPrefix f cells (K.ofBits imm) (chainPre P idx i j) := by
  simp only [chainImm, Nat.reducePow] at himm
  have hpl : (HashSig.littleEndianBytes 18 P).length = 18 := by simp [HashSig.littleEndianBytes]
  refine ⟨length_chainPre P idx i j, by rw [h0]; rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [lane3, lane4, hkp, hsh, ↓reduceIte]
  all_goals
    apply eq_of_bytes
    intro k hk
    rw [byteOf_leLane _ _ hk]
    interval_cases k <;>
      simp [h0, h1, h2, E.limb, ofK, chainPre, byteOf_leLane, byteOf_byteSwap,
        hpl, LeanXmss.addressBytes, LeanXmss.addressFields,
        HashSig.bigEndianBytes, byteOf_ofNat', lane_ofBits] <;>
      (apply UInt8.toNat_inj.mp
       simp only [UInt8.toNat_ofNat', BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
         Nat.shiftRight_eq_div_pow, UInt8.toNat_ofBitVec, UInt8.toNat_zero, Nat.reducePow,
         Nat.pow_zero]
       omega)

/-! ## A chain row's output -/

/-- **A chain row's output value is the step's hash**: the 18 bytes of `Th(P, (CHAIN, idx, i, j),
payload)`. -/
theorem chain_value {P : HashSig.PublicParameter} {idx i j : ℕ} {payload : List UInt8}
    (hlen : payload.length = 18) :
    kstep (chainPre P idx i j) payload =
      HashSig.littleEndianBytes 18
        (Id.run (LeanXmss.th (m := Id) keccakF1600 P (LeanXmss.addressFields 0 idx i j) payload)) := by
  rw [kstep, le18_th _ _ _ (by simp [LeanXmss.thInput, HashSig.hasherInput, HashSig.littleEndianBytes,
    LeanXmss.addressBytes, HashSig.bigEndianBytes, hlen])]
  rfl

variable {P : HashSig.PublicParameter} {ρ : XName → E} {idx : ℕ}

/-- The hypotheses on `P`'s cells and the key's cell. -/
structure ChainCells (ρ : XName → E) (P : HashSig.PublicParameter) (idx : ℕ) : Prop where
  c0 : ρ (.c 0) = E.ofLimbs 0 (K.ofLane (littleEndianLane (HashSig.littleEndianBytes 18 P) 0))
  c1 : ρ (.c 1) = E.ofLimbs (K.ofLane (littleEndianLane (HashSig.littleEndianBytes 18 P) 1))
    (K.ofLane (littleEndianLane (HashSig.littleEndianBytes 18 P) 2))
  his : ρ (.his 0) = ofK (K.ofBits idx)
  lt : idx < 2 ^ 32

theorem ChainCells.key (hc : ChainCells ρ P idx) : idx < LeanXmss.lifetime := by
  unfold LeanXmss.lifetime LeanXmss.logLifetime; exact hc.lt

/-- leanXMSS's chain rows read `P` and the chain step's address. -/
theorem ChainCells.pre (hc : ChainCells ρ P idx) {i : ℕ} (hi : i < 72) :
    ChainPre (ρ (.c 0)) (ρ (.c 1)) (ρ (.his 0)) i 3 (chainPre P idx i) := by
  intro j hj f cells hk hs e0 e1 e2
  exact chain_rowPrefix hk hs (e0.trans hc.c0) (e1.trans hc.c1) (e2.trans hc.his) hc.lt (by omega)
    (by omega) rfl

/-- One step of a chain: `Th(P, (CHAIN, idx, i, j), x)`'s bytes. -/
noncomputable def chainStep (P : HashSig.PublicParameter) (idx i j : ℕ) (x : HashSig.Digest) : HashSig.Digest :=
  Id.run (LeanXmss.th (m := Id) keccakF1600 P (LeanXmss.addressFields 0 idx i j) (HashSig.littleEndianBytes 18 x))

theorem le18_le18 {v : List UInt8} (hv : v.length = 18) :
    HashSig.littleEndianBytes 18 (HashSig.ofLittleEndianBytes 18 v) = v :=
  HashSig.littleEndianBytes_ofLittleEndianBytes hv

theorem length_le18_value (x : HashSig.Digest) : (HashSig.littleEndianBytes 18 x).length = 18 := by
  simp [HashSig.littleEndianBytes]

/-- **A recovered chain, step by step**: from digit `d`, the steps `d` to `2`. -/
theorem recoverChain_steps (P : HashSig.PublicParameter) (key : LeanXmss.LeafIndex)
    (i : LeanXmss.ChainIndex) (x : HashSig.Digest) :
    Id.run (LeanXmss.Verification.recoverChain (m := Id) keccakF1600 P key i ⟨0, by decide⟩ x) =
      chainStep P key i 2 (chainStep P key i 1 (chainStep P key i 0 x)) ∧
    Id.run (LeanXmss.Verification.recoverChain (m := Id) keccakF1600 P key i ⟨1, by decide⟩ x) =
      chainStep P key i 2 (chainStep P key i 1 x) ∧
    Id.run (LeanXmss.Verification.recoverChain (m := Id) keccakF1600 P key i ⟨2, by decide⟩ x) =
      chainStep P key i 2 x ∧
    Id.run (LeanXmss.Verification.recoverChain (m := Id) keccakF1600 P key i ⟨3, by decide⟩ x) = x := by
  refine ⟨rfl, rfl, rfl, rfl⟩

theorem length_streamWindow (c : Fin 8) (a b : E) : (streamWindow c a b).length = 18 := by
  have := c.isLt
  simp [streamWindow, E.toBytes, K.toBytes, length_wordBytes]
  omega

/-- **A walk of steps that commute with an encoding.** -/
theorem kWalk_enc {Y : Type} {pre : ℕ → List UInt8} (enc : Y → List UInt8) (F : ℕ → Y → Y)
    (h : ∀ j x, kstep (pre j) (enc x) = enc (F j x)) (x : Y) :
    kWalk pre 0 3 (enc x) = enc (F 2 (F 1 (F 0 x))) ∧ kWalk pre 1 2 (enc x) = enc (F 2 (F 1 x)) ∧
      kWalk pre 2 1 (enc x) = enc (F 2 x) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [kWalk, h]

/-- A leanXMSS chain step over its prefix: `chainStep`'s bytes. -/
theorem kstep_chainPre (P : HashSig.PublicParameter) (idx i j : ℕ) (x : BitVec (8 * 18)) :
    kstep (chainPre P idx i j) (HashSig.littleEndianBytes 18 x) =
      HashSig.littleEndianBytes 18 (chainStep P idx i j x) :=
  chain_value (length_le18_value x)

/-- **Chain `i`'s end is the chain recovered from its value**: the hinted value below digit `3`,
the stream's window at it. -/
theorem chain_sound {rd : Reader} (hc : ChainCells ρ P idx) {i v d : ℕ} (hi : i < 72) (hd : d < 4)
    (hs : Cmd.SatList rd ρ (xChain i v d)) {u : Vector UInt8 18}
    (hfit : d ≠ 3 → CmdFits ρ ((xChain i v d).headD (.eq (kc 0) (kc 0))) u) :
    xEnd ρ i = HashSig.littleEndianBytes 18 (Id.run (LeanXmss.Verification.recoverChain (m := Id)
      keccakF1600 P ⟨idx, hc.key⟩
      ⟨i, by unfold LeanXmss.chainCount; omega⟩ ⟨d, hd⟩
      (HashSig.ofLittleEndianBytes 18 (if d = 3 then xEnd ρ i else u.toList)))) := by
  have hst := recoverChain_steps P ⟨idx, hc.key⟩ ⟨i, by unfold LeanXmss.chainCount; omega⟩
  by_cases h3 : d = 3
  · subst h3
    rw [ite_eq_left rfl]
    exact (le18_le18 (length_xEnd ρ i)).symm
  rw [ite_eq_right h3]
  unfold xChain at hs hfit
  rw [wotsChain_head (by omega)] at hfit
  have hw : xEnd ρ i = kWalk (chainPre P idx i) d (3 - d) u.toList :=
    wotsChain_sound (rd := rd) (ρ := ρ) (i := i) (d := d) (steps := 3) (pre := chainPre P idx i) (c0 := .v (.c 0)) (c1 := .v (.c 1)) (cell := .v (.his 0))
      (slot := fun u => .v (.cv i v u)) (stream := fun m => .v (.st m)) (by omega) (hc.pre hi) hs (hfit h3)
  rw [hw]
  have hu : u.toList.length = 18 := by simp
  conv_lhs => rw [← le18_le18 hu]
  have hk := kWalk_enc (HashSig.littleEndianBytes 18) (chainStep P idx i) (kstep_chainPre P idx i)
    (HashSig.ofLittleEndianBytes 18 u.toList)
  have hst' := hst (HashSig.ofLittleEndianBytes 18 u.toList)
  interval_cases d
  · exact hk.1.trans (congrArg _ hst'.1.symm)
  · exact hk.2.1.trans (congrArg _ hst'.2.1.symm)
  · exact hk.2.2.trans (congrArg _ hst'.2.2.1.symm)
  · exact absurd rfl h3

/-! ## A digit group -/

section Group

variable {rd : Reader}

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
      ρ (.prod g) = (prodTerm g k).eval ρ ∧ ρ (.enc g) = (encTerm g k).eval ρ := by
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

/-- **The digits sum to the target `T`**, from the last product, `g^T` the word `W`. -/
theorem digit_sumG {W : E} {T : ℕ} (hW : W = ofK (addressOfIndex T)) (hT : T ≤ 2 ^ 20)
    (hp : ∀ g < 18, ρ (.prod g) = (prodTerm g (xArm ρ g)).eval ρ) (ht : ρ (.prod 17) = W) :
    (Finset.range 18).sum (fun g => digitSum4 (xArm ρ g)) = T := by
  have h := (prod_eval hp 17 (by norm_num)).symm.trans (ht.trans hW)
  have hle : (Finset.range 18).sum (fun g => digitSum4 (xArm ρ g)) ≤ 18 * 12 := by
    calc (Finset.range 18).sum (fun g => digitSum4 (xArm ρ g)) ≤ (Finset.range 18).sum (fun _ => 12) :=
          Finset.sum_le_sum fun g _ => digitSum4_le _
      _ = 18 * 12 := by simp
  exact gpow_injOn (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega)
    (ofK_injective h)

/-- **The digits sum to leanXMSS's target.** -/
theorem digit_sum (hp : ∀ g < 18, ρ (.prod g) = (prodTerm g (xArm ρ g)).eval ρ)
    (ht : ρ (.prod 17) = xTargetW) :
    (Finset.range 18).sum (fun g => digitSum4 (xArm ρ g)) = 147 :=
  digit_sumG xTargetW_eq_addr (by norm_num) hp ht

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
    (encTerm g v).eval ρ = ρ (.enc (g - 1)) + encConst g v := by
  unfold encTerm
  rw [ite_eq_right (by omega)]
  by_cases hv : v = 0
  · subst hv; rw [ite_eq_left rfl, encConst_zero, add_zero]; rfl
  · rw [ite_eq_right hv]; rfl

/-- **The low cell's encoding**: after group `g < 16`, byte `j` of the cell is group `j`'s byte for
`j ≤ g`, zero past it. -/
theorem enc_low (henc : ∀ g < 18, ρ (.enc g) = (encTerm g (xArm ρ g)).eval ρ)
    (hk : ∀ g < 18, xArm ρ g < 256) : ∀ g < 16, ∀ j < 8,
      byteOf ((ρ (.enc g)).limb 0).lane j = (if j ≤ g then UInt8.ofNat (xArm ρ j) else 0) ∧
      byteOf ((ρ (.enc g)).limb 1).lane j = (if 8 + j ≤ g then UInt8.ofNat (xArm ρ (8 + j)) else 0) := by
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
theorem enc_high (henc : ∀ g < 18, ρ (.enc g) = (encTerm g (xArm ρ g)).eval ρ)
    (hk : ∀ g < 18, xArm ρ g < 256) : ∀ j < 8,
      byteOf ((ρ (.enc 17)).limb 0).lane j = (if j = 0 then UInt8.ofNat (xArm ρ 16)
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
theorem digest_bytes (henc : ∀ g < 18, ρ (.enc g) = (encTerm g (xArm ρ g)).eval ρ)
    (hk : ∀ g < 18, xArm ρ g < 256) (hd0 : ρ (.dig 0) = ρ (.enc 15)) (hd1 : ρ (.dig 1) = ρ (.enc 17)) :
    (ρ (.dig 0)).toBytes ++ (ρ (.dig 1)).toBytes.take 2 =
      (List.range 18).map fun g => UInt8.ofNat (xArm ρ g) := by
  have hl := fun j (hj : j < 8) => (enc_low henc hk 15 (by omega) j hj).1
  have hh := fun j (hj : j < 8) => (enc_low henc hk 15 (by omega) j hj).2
  have hx := enc_high henc hk
  rw [hd0, hd1]
  simp only [E.toBytes, K.toBytes, wordBytes_eq_map, List.range_succ, List.range_zero, List.map_cons,
    List.map_nil, List.nil_append, List.cons_append, List.take_succ_cons, List.take_zero]
  simp [hl, hh, hx]

end Group

/-! ## The codeword -/

theorem xDigit_lt (ρ : XName → E) (i : ℕ) : xDigit ρ i < HashSig.chainLength :=
  byteDigit_lt _ _

/-- **`verify_lean_xmss`'s one-time signature**: each group's dispatch takes the arm of its byte,
the digest's 18 bytes are the groups' bytes, the digits sum to the target, and each chain's end
(the stream's window) is the chain recovered from its value: the hinted value fitting its row
below digit `3`, the window itself at it. -/
theorem xGroups_sound {rd : Reader} (hc : ChainCells ρ P idx) (hs : Cmd.SatList rd ρ xGroups)
    {vals : XSlot → Vector UInt8 18}
    (hfit : ∀ i < LeanXmss.chainCount, xDigit ρ i ≠ 3 → CmdFits ρ (xChainCmd ρ i) (vals (.chain i))) :
    (∀ g < 18, xArm ρ g < 256 ∧ ρ (.grp g) = ofK (addressOfIndex (xArm ρ g))) ∧
    (ρ (.dig 0)).toBytes ++ (ρ (.dig 1)).toBytes.take 2 =
      (List.range 18).map (fun g => UInt8.ofNat (xArm ρ g)) ∧
    (Finset.range 18).sum (fun g => digitSum4 (xArm ρ g)) = 147 ∧
    ∀ (i : ℕ) (hi : i < LeanXmss.chainCount), xEnd ρ i = HashSig.littleEndianBytes 18
      (Id.run (LeanXmss.Verification.recoverChain (m := Id) keccakF1600 P ⟨idx, hc.key⟩ ⟨i, hi⟩
        ⟨xDigit ρ i, xDigit_lt ρ i⟩
        (HashSig.ofLittleEndianBytes 18 (if xDigit ρ i = 3 then xEnd ρ i else (vals (.chain i)).toList)))) := by
  simp only [xGroups, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons, Cmd.Sat, Tm.eval,
    Cmd.satList_nil, and_true] at hs
  obtain ⟨hg, hd0, hd1, ht⟩ := hs
  have harm := fun g (h : g < 18) => group_arm (rd := rd) (ρ := ρ) (g := g) ⟨hg g (Nat.zero_le _) h, trivial⟩
  have heqs := fun g (h : g < 18) => group_eqs (harm g h).2.2
  have hk := fun g (h : g < 18) => (harm g h).1
  refine ⟨fun g h => ⟨(harm g h).1, (harm g h).2.1⟩,
    digest_bytes (fun g h => (heqs g h).2.2) hk hd0 hd1,
    digit_sum (fun g h => (heqs g h).2.1) ht, fun i hi => ?_⟩
  have hi' : i < 72 := hi
  have hg4 : i / 4 < 18 := by omega
  have hch := (heqs (i / 4) hg4).1 (i % 4) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod] at hch
  exact chain_sound hc hi' (byteDigit_lt _ _) hch (hfit i hi)


/-! ## The digest's digits -/

/-- Digit `i` of a digest is digit `i mod 4` of its byte `i / 4`, most significant first. -/
theorem digestDigits_val (D : HashSig.Digest) {i : ℕ} (hi : i < 72) :
    (HashSig.digestDigits D (⟨i, hi⟩ : Fin 72)).val = byteDigit (D.toNat / 2 ^ (8 * (i / 4)) % 256) (i % 4) := by
  change (BitVec.extractLsb' (8 * (i / 4) + 6 - 2 * (i % 4)) 2 D).toNat = _
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hj := Nat.mod_lt i (show 0 < 4 by norm_num)
  rw [show 8 * (i / 4) + 6 - 2 * (i % 4) = 8 * (i / 4) + (6 - 2 * (i % 4)) by omega, pow_add,
    ← Nat.div_div_eq_div_mul, byteDigit]
  generalize D.toNat / 2 ^ (8 * (i / 4)) = n
  generalize i % 4 = j at hj ⊢
  interval_cases j <;> simp <;> omega

/-- Sums over the `4 n` digits of `n` groups. -/
theorem sum_digits (f : ℕ → ℕ → ℕ) : ∀ n, ∑ i ∈ Finset.range (4 * n), f (i / 4) (i % 4) =
    ∑ g ∈ Finset.range n, (f g 0 + f g 1 + f g 2 + f g 3)
  | 0 => by simp
  | n + 1 => by
    rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, sum_digits f n,
      Finset.sum_range_succ]
    simp only [show (4 * n) / 4 = n by omega, show (4 * n + 1) / 4 = n by omega,
      show (4 * n + 1 + 1) / 4 = n by omega, show (4 * n + 1 + 1 + 1) / 4 = n by omega,
      show (4 * n) % 4 = 0 by omega, show (4 * n + 1) % 4 = 1 by omega,
      show (4 * n + 1 + 1) % 4 = 2 by omega, show (4 * n + 1 + 1 + 1) % 4 = 3 by omega]
    ring

/-- A codeword's digits summed by byte. -/
theorem digitSum_bytes (D : HashSig.Digest) :
    HashSig.digitSum (HashSig.digestDigits D : LeanXmss.Encoding) =
      ∑ g ∈ Finset.range 18, digitSum4 (D.toNat / 2 ^ (8 * g) % 256) := by
  rw [HashSig.digitSum, List.sum_ofFn]
  have h := sum_digits (fun q j => byteDigit (D.toNat / 2 ^ (8 * q) % 256) j) 18
  simp only [show (4 * 18 : ℕ) = 72 from rfl] at h
  rw [← Fin.sum_univ_eq_sum_range] at h
  simp only [digitSum4]
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => digestDigits_val D i.isLt

end
end LeanVM.Guest.B1.Sig
