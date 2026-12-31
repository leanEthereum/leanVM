/-
  LeanVM.Guest.B1.Sig.XmssSoundG

  The codeword's groups, the chains they walk and the one-time key, from `verify_lean_xmss`'s commands:
  the digest's bytes, their digit sum, each chain's end as a walk from the signature's value, and the
  key's hash of the ends.
-/

module

public import LeanVM.Guest.B1.Sig.XmssRows
public import LeanVM.Guest.B1.Sig.ChainRows
public import LeanVM.Guest.B1.Sig.KeyStream
import LeanVM.Parameters.Generator
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The groups, the chains and the key

Each of the twenty groups' dispatches takes the arm `v` of its selector (`xgArm`: the `match` pins
`groups[g]` to `g^v`), which fixes the group's four digits, its product and its encoding. The
products multiply to `g` to the digit sums (`xgProd`), the encodings assemble the digest's word
(`xgEnc`), whose byte `g` is so the arm `v` of group `g` (`xGroups_bytes`). Then the digest is a
codeword (`xGroups_digest`: digit sum `160`) and every chain's end is the walk from its digit
(`xGroups_chains`): in arm `v`, chain `i = 4 g + j` is `wotsChain` from the digit `byteDigit v j`
(`wotsChain_iff`). A chain at its top digit has no row: its end is the value the stream holds, which is
its value in the signature read off the words (`xChainVal`).

`xKey_sound`: the leaf is the hash of `P ‖ address 0 0 1 e` and the eighty ends.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader} {ρ : XName → E}

theorem digSum_eq (v : ℕ) : digSum v = digitSum4 v := by
  unfold digSum digitSum4 byteDigit
  norm_num
  omega

theorem xTargetW_eq : xTargetW = gen ^ 160 := by
  rw [gen_pow_eq_ofK]; rfl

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

/-- The pieces `xGroups` gives: each group's dispatch at its arm, and the last two commands. -/
theorem xGroups_split (hg : Cmd.SatList rd ρ xGroups) :
    (∀ g < 20, xgArm ρ g < 256 ∧ Cmd.SatList rd ρ (lxGroup g (xgArm ρ g))) ∧
      ρ .dig = ρ (.encd 19) ∧ ρ (.prod 19) = xTargetW := by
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
  have h := (xgProd hp 19 (by norm_num)).symm.trans (ht.trans xTargetW_eq)
  have hle : ∑ g ∈ Finset.range 20, digitSum4 (xgArm ρ g) ≤ 20 * 12 := by
    calc ∑ g ∈ Finset.range 20, digitSum4 (xgArm ρ g) ≤ ∑ _g ∈ Finset.range 20, 12 :=
          Finset.sum_le_sum fun g _ => digitSum4_le _
      _ = 20 * 12 := by simp
  exact gen_pow_inj (by omega) (by norm_num) h

/-! ## The encodings -/

/-- **The digest's word**: after group `g`, the sum of groups `0` to `g`'s bytes at their places. -/
theorem xgEnc (henc : ∀ g < 20, ρ (.encd g) = (encTerm g (xgArm ρ g)).eval ρ) :
    ∀ g < 20, ρ (.encd g) = ∑ g' ∈ Finset.range (g + 1), eOfNat192 (xgArm ρ g' * 2 ^ (8 * g')) := by
  intro g hg
  induction g with
  | zero =>
    rw [henc 0 hg, Finset.sum_range_one, ← wordN_eq]
    rfl
  | succ g ih =>
    rw [henc (g + 1) hg, Finset.sum_range_succ, ← ih (by omega), encTerm, ite_eq_right (by omega), Nat.add_sub_cancel]
    split
    · rename_i h0
      rw [h0, Nat.zero_mul, eOfNat192_zero, add_zero]
      rfl
    · rw [← wordN_eq]
      rfl

/-- The digest's bytes. -/
abbrev xgDigest (ρ : XName → E) : List UInt8 := wordValue (ρ .dig)

/-- **The digest's bytes are the groups' arms**: byte `g` of the digest is group `g`'s arm. -/
theorem xGroups_bytes (hg : Cmd.SatList rd ρ xGroups) :
    ∀ g < 20, ((xgDigest ρ).getD g 0).toNat = xgArm ρ g := by
  obtain ⟨hA, hd, -⟩ := xGroups_split hg
  have hk : ∀ g < 20, xgArm ρ g < 256 := fun g hg => (hA g hg).1
  have hD := digest_word hk (hd.trans (xgEnc (fun g hg ↦ (lxGroup_split (hA g hg).2).2.2) 19 (by norm_num)))
  intro g hg20
  rw [xgDigest, ((eq_valueWord_iff (by simp)).mp hD).2, List.getD_eq_getElem?_getD]
  simp only [List.getElem?_map, List.getElem?_range, hg20, Option.map_some, Option.getD_some,
    UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (hk g hg20)

/-- **The digest is a codeword**: its bytes' digit sums add to `160`. -/
theorem xGroups_digest (hg : Cmd.SatList rd ρ xGroups) :
    ∑ g ∈ Finset.range 20, digitSum4 ((xgDigest ρ).getD g 0).toNat = 160 := by
  obtain ⟨hA, -, ht⟩ := xGroups_split hg
  rw [← xgDigitSum (fun g hg => (lxGroup_split (hA g hg).2).2.1) ht]
  exact Finset.sum_congr rfl fun g hgm => by rw [xGroups_bytes hg g (Finset.mem_range.mp hgm)]

/-! ## The chains -/

/-- Chain `i`'s end: value `i` of the key's stream. -/
def xChainEnd (ρ : XName → E) (i : ℕ) : List UInt8 := streamValue (fun k ↦ ρ (.st k)) i

/-- Chain `i`'s value in the signature: its hinted start, or its end when its digit is the top one. -/
def xChainVal (ρ : XName → E) (i d : ℕ) : List UInt8 :=
  if d = 3 then xChainEnd ρ i else wordValue (ρ (.start i))

theorem length_xChainVal (ρ : XName → E) (i d : ℕ) : (xChainVal ρ i d).length = 20 := by
  unfold xChainVal
  split
  · exact length_streamValue _ _
  · exact length_wordValue _

variable {h : Hint} {rn e : ℕ}

/-- **A chain in an arm**: from a digit `d < 4`, chain `i < 80`'s end is the walk from `d` to the
top over its prefixes, from its value in the signature. -/
theorem xChain_sound (c : XmssWords ρ h rn e) {i v d : ℕ} (hi : i < 80) (hd : d < 4)
    (hc : Cmd.SatList rd ρ (xChain i v d)) :
    xChainEnd ρ i = kWalk (xChainPre h.pBytes e i) d (3 - d) (xChainVal ρ i d) := by
  by_cases h3 : d = 3
  · subst h3
    rw [xChainVal, ite_eq_left rfl]
    rfl
  · have := ((wotsChain_iff (by omega) (fun j _ ↦ c.chain_holds (by omega) j)
      (fun j _ ↦ c.chain_pre (by omega) j)).mp hc).2.2
    rw [streamCells_map] at this
    rw [xChainEnd, streamValue, show streamCells (fun k ↦ ρ (.st k)) i = _ from this, xChainVal, ite_eq_right h3,
      cutValue_cutWords (streamCut_le i) (length_kWalk (length_wordValue _) _ _)]
    rfl

/-- **The chains**: every chain `i < 80`'s end is the walk from its digit `xDigit D i` in the digest `D`
to the top over its prefixes, from its value in the signature. -/
theorem xGroups_chains (c : XmssWords ρ h rn e) (hg : Cmd.SatList rd ρ xGroups) :
    ∀ i < 80, xChainEnd ρ i =
      kWalk (xChainPre h.pBytes e i) (xDigit (xgDigest ρ) i) (3 - xDigit (xgDigest ρ) i)
        (xChainVal ρ i (xDigit (xgDigest ρ) i)) := by
  intro i hi
  have hg20 : i / 4 < 20 := by omega
  have hsp := (lxGroup_split ((xGroups_split hg).1 _ hg20).2).1 (i % 4) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at hsp
  rw [show xDigit (xgDigest ρ) i = byteDigit (xgArm ρ (i / 4)) (i % 4) by rw [xDigit, xGroups_bytes hg _ hg20]]
  exact xChain_sound c hi (Nat.mod_lt _ (by norm_num)) hsp

/-! ## The one-time key -/

/-- **The one-time key**: the leaf's word is the hash of `P ‖ address 0 0 1 e` and the chain ends. -/
theorem xKey_sound (c : XmssWords ρ h rn e) (hk : Cmd.SatList rd ρ xKey) :
    ρ (.cur 0) = valueWord (kHash (xLeafPre h.pBytes e ++ (List.range 80).flatMap (xChainEnd ρ))) := by
  have := streamHash_sound streamOk_80 hk
  rwa [keyInput, c.leaf_pre] at this

end
end LeanVM.Guest.B1.Sig
