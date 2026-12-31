/-
  LeanVM.Guest.B1.Sig.XmssHonestG

  `verify_lean_xmss`'s codeword and one-time key at the honest words: the groups' range checks,
  dispatches, products and encodings, the chains' rows and the key's.
-/

module

public import LeanVM.Guest.B1.Sig.XmssHonestP
public import LeanVM.Guest.B1.Sig.XmssSoundG
public import LeanVM.Guest.B1.Sig.KeyStreamHint
import LeanVM.Core.Value.Tower
import LeanVM.Parameters.Generator
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The groups, the chains and the key, honestly

Chain `i` in the arm its group's byte takes starts from its digit `d` (`xDigit`): its words between
the steps are the walk's values, and the key's stream holds its end (`wotsChain_iff`,
`streamCells_keyStream`); at the top digit it has no row. `xGroups_holds` is the groups' dispatches,
the digest and the digit sum, from a verifying signature, `xGroupRanges_holds` their range checks,
`xKey_holds` the key's rows.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open HashSig LeanXmss
open LeanVM.Guest.Prover hiding valueWord

@[expose] public section

/-! ## Range checks -/

/-- **An 8-bit range check at the honest witnesses.** -/
theorem xh_rangeW_sat {rd : Reader} {ρ : XName → E} (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true)
    {a : ℕ} (ha : a < 256) {x y t1 t2 : XName} (hx : ρ x = gen ^ a) (hy : ρ y = rangeW rd a 0)
    (h1 : ρ t1 = rangeW rd a 1) (h2 : ρ t2 = rangeW rd a 2) :
    Cmd.Sat rd ρ (.range (.v x) (.v y) (.v t1) (.v t2) (.const xBound)) := by
  have hy : ρ y = gen ^ (255 - a) := by simpa [rangeW] using hy
  have h1 : ρ t1 = memWord rd a := by simpa [rangeW] using h1
  have h2 : ρ t2 = memWord rd (255 - a) := by simpa [rangeW] using h2
  refine range_honest (a := a) (n := 255) (by omega) (hm a ha) (hm _ (by omega)) ?_ ?_ h1 h2 rfl
  · rw [Tm.eval, hx, gen_pow_eq_ofK]
  · rw [Tm.eval, hy, gen_pow_eq_ofK]

variable {rd : Reader} {p : E} {pk : PublicKey} {e : LeafIndex} {m : Message} {sig : Signature}

theorem xdByte_lt (g : ℕ) : xdByte pk e m sig g < 256 := UInt8.toNat_lt _

/-- **A group's range check.** -/
theorem xh_groupRange (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true) (g : ℕ) :
    Cmd.Sat rd (xHonestAt rd p pk e m sig) (xGroupRange g) :=
  xh_rangeW_sat hm (xdByte_lt g) rfl rfl rfl rfl

/-- **A window's range check.** -/
theorem xh_windowRange (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true) (w : ℕ) :
    Cmd.Sat rd (xHonestAt rd p pk e m sig)
      (.range (.v (.win w)) (.v (.rcw w 0)) (.v (.rcw w 1)) (.v (.rcw w 2)) (.const xBound)) :=
  xh_rangeW_sat hm (Nat.mod_lt _ (by norm_num)) rfl rfl rfl rfl

/-- **The groups' range checks hold.** -/
theorem xGroupRanges_holds (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true) :
    Cmd.SatList rd (xHonestAt rd p pk e m sig) (unroll 0 20 fun g ↦ [xGroupRange g]) := by
  rw [Cmd.satList_unroll]
  exact fun g _ _ ↦ ⟨xh_groupRange hm g, trivial⟩

/-! ## The products and the encodings -/

/-- **The product after group `g`** in arm `f g`, given the one before. -/
theorem xh_prodTerm_eval {ρ : XName → E} {f : ℕ → ℕ} {g : ℕ}
    (hp : 0 < g → ρ (.prod (g - 1)) = gen ^ ∑ j ∈ Finset.range g, digitSum4 (f j)) :
    (prodTerm g (f g)).eval ρ = gen ^ ∑ j ∈ Finset.range (g + 1), digitSum4 (f j) := by
  have h12 := digitSum4_le (f g)
  have hw : word (2 ^ digSum (f g)) 0 = gen ^ digitSum4 (f g) := by
    rw [digSum_eq, word_two_pow_eq_gen (by omega)]
  unfold prodTerm
  split
  · rename_i h0
    subst h0
    simp only [Tm.eval, hw, Nat.zero_add, Finset.sum_range_one]
  · rename_i h0
    simp only [Tm.eval, hp (Nat.pos_of_ne_zero h0), hw, ← pow_add, Finset.sum_range_succ]

/-- **A group's product** in the arm its byte takes. -/
theorem xh_prodTerm (g : ℕ) :
    (prodTerm g (xdByte pk e m sig g)).eval (xHonestAt rd p pk e m sig) =
      xHonestAt rd p pk e m sig (.prod g) :=
  xh_prodTerm_eval (f := xdByte pk e m sig) fun hg ↦ by
    show gen ^ _ = _
    rw [Nat.sub_add_cancel hg]

theorem leNat_append_single (l : List UInt8) (b : UInt8) :
    leNat (l ++ [b]) = leNat l + 256 ^ l.length * b.toNat := by
  induction l with
  | nil => simp [leNat]
  | cons a l ih =>
    simp only [leNat, List.foldr_cons, List.cons_append, List.length_cons] at ih ⊢
    rw [ih, pow_succ]
    ring

/-- The encoding's number after group `g + 1`. -/
theorem encN_succ {D : List UInt8} {g : ℕ} (hg : g + 1 < D.length) :
    encN D (g + 1) = 2 ^ (8 * (g + 1)) * (D.getD (g + 1) 0).toNat + encN D g ∧ encN D g < 2 ^ (8 * (g + 1)) := by
  have hl : (D.take (g + 1)).length = g + 1 := by simp; omega
  have h256 : 256 ^ (g + 1) = 2 ^ (8 * (g + 1)) := by rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]
  constructor
  · rw [encN, List.take_add_one (i := g + 1), List.getElem?_eq_getElem hg, Option.toList_some, leNat_append_single, hl,
      h256, List.getD_eq_getElem _ _ hg, Nat.add_comm]
    rfl
  · have := leNat_lt (D.take (g + 1))
    rwa [hl, h256] at this

/-- **A group's encoding** in the arm its byte takes. -/
theorem xh_encTerm {g : ℕ} (hg : g < 20) :
    (encTerm g (xdByte pk e m sig g)).eval (xHonestAt rd p pk e m sig) =
      xHonestAt rd p pk e m sig (.encd g) := by
  have hD := length_xdD pk e m sig
  show _ = wordN (encN (xdD pk e m sig) g)
  unfold encTerm
  rcases g with _ | g
  · rw [ite_eq_left rfl]
    refine congrArg wordN ?_
    rw [encN, List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp [encConst, xdByte, leNat, List.getD_eq_getElem?_getD, hD]
  · obtain ⟨hs, hlt⟩ := encN_succ (D := xdD pk e m sig) (g := g) (by omega)
    rw [ite_eq_right (by omega), Nat.add_sub_cancel, hs]
    split
    · rename_i h0
      rw [show ((xdD pk e m sig).getD (g + 1) 0).toNat = 0 from h0, Nat.mul_zero, Nat.zero_add]
      rfl
    · show wordN (encN (xdD pk e m sig) g) + wordN (encConst (g + 1) (xdByte pk e m sig (g + 1))) = _
      rw [wordN_add, Nat.xor_comm, encConst, Nat.mul_comm, two_pow_mul_xor hlt]
      rfl

/-- **The digest's word** is the encoding after the last group. -/
theorem wordN_encN {D : List UInt8} (hD : D.length = 20) : wordN (encN D 19) = valueWord D := by
  have hlt := leNat_lt D
  rw [hD] at hlt
  rw [encN, List.take_of_length_le (by omega), eq_valueWord_iff hD, wordValue, firstBytes_wordN _ (by norm_num)]
  exact ⟨wordHolds_wordN (by norm_num) hlt, hD ▸ leBytes_leNat D⟩

/-! ## The chains -/

/-- **The honest stream holds the chains' ends.** -/
theorem xh_stream {i : ℕ} (hi : i < 80) : streamCells (fun k ↦ xHonestAt rd p pk e m sig (.st k)) i =
    cutWords (streamCut i) (xdEnd pk e m sig i) := by
  refine (streamCells_keyStream (vs := xdEnds pk e m sig) (i := i) (by simpa [xdEnds] using hi)).trans ?_
  simp [xdEnds]

/-- **Chain `i` in the arm its group's byte takes**, from its digit. -/
theorem xh_chain_arm {i : ℕ} (hi : i < 80) : Cmd.SatList rd (xHonestAt rd p pk e m sig)
    (xChain i (xdByte pk e m sig (i / 4)) (xDigit (xdD pk e m sig) i)) := by
  have hd4 : xDigit (xdD pk e m sig) i < 4 := Nat.mod_lt _ (by norm_num)
  by_cases h3 : xDigit (xdD pk e m sig) i = 3
  · rw [h3]
    trivial
  · have c := xdWords (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig)
    obtain ⟨hh, hv⟩ := holds_valueWord (length_xdVal sig hi)
    refine (wotsChain_iff (by omega) (fun j _ ↦ c.chain_holds (by omega) j)
      (fun j _ ↦ c.chain_pre (by omega) j)).mpr ⟨hh, fun k h0 _ ↦ ?_, ?_⟩
    · have : (xCv i (xdByte pk e m sig (i / 4)) k).eval (xHonestAt rd p pk e m sig) =
          valueWord (xdWalk pk e m sig i k) := by
        rw [xCv, ite_eq_right (by omega)]
        exact ite_eq_left rfl
      rw [this, xdHint_pBytes]
      exact congrArg (fun v ↦ valueWord (kWalk _ _ k v)) hv.symm
    · rw [streamCells_map]
      refine (xh_stream hi).trans ?_
      rw [xdHint_pBytes]
      exact congrArg (fun v ↦ cutWords _ (kWalk _ _ _ v)) hv.symm

/-! ## A group -/

/-- **A match takes the honest arm** `a`, its scrutinee `g^a`. -/
theorem xh_match_honest {c : Tm XName} {arms : List (List (Cmd XName))} {a : ℕ} (ha : a < arms.length)
    (hc : c.eval (xHonestAt rd p pk e m sig) = gen ^ a)
    (h : Cmd.SatList rd (xHonestAt rd p pk e m sig) arms[a]) :
    Cmd.Sat rd (xHonestAt rd p pk e m sig) (.match_ c arms) := by
  show Cmd.SatArms rd _ _ 0 arms
  rw [Cmd.satArms_iff]
  exact ⟨a, ha, by rw [hc, gen_pow_eq_ofK, Nat.zero_add], h⟩

/-- **Group `g`'s arm** at the honest words: its four chains, its product and its encoding. -/
theorem xh_lxGroup {g : ℕ} (hg : g < 20) :
    Cmd.SatList rd (xHonestAt rd p pk e m sig) (lxGroup g (xdByte pk e m sig g)) := by
  rw [lxGroup, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨fun j _ hj ↦ ?_, (xh_prodTerm g).symm, (xh_encTerm hg).symm, trivial⟩
  have h := xh_chain_arm (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig) (i := 4 * g + j) (by omega)
  rw [xDigit, byteDigit, show (4 * g + j) / 4 = g by omega, show (4 * g + j) % 4 = j by omega] at h
  exact h

/-- **The groups** at the honest words: each dispatch takes the digest's byte, the digest is the last
encoding, and a verifying signature's digit sum is the target. -/
theorem xGroups_holds (hv : verifyWithKeccak pk m sig = true) (hidx : sig.fields.leafIndex = e) :
    Cmd.SatList rd (xHonestAt rd p pk e m sig) xGroups := by
  rw [xGroups, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨fun g _ hg ↦ ⟨xh_match_honest (a := xdByte pk e m sig g) (by simpa using xdByte_lt g) rfl ?_, trivial⟩,
    (wordN_encN (length_xdD pk e m sig)).symm, ?_, trivial⟩
  · rw [List.getElem_map, List.getElem_range]
    exact xh_lxGroup hg
  · show gen ^ _ = xTargetW
    rw [xTargetW_eq]
    exact congrArg _ (xd_check pk e m sig hv hidx).1

/-! ## The one-time key -/

/-- **The one-time key's rows hold** at the honest words: the blocks' states are the input's, and the
leaf is its hash. -/
theorem xKey_holds : Cmd.SatList rd (xHonestAt rd p pk e m sig) xKey := by
  have c := xdWords (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig)
  have hst : ∀ i < 80, streamValue (fun k ↦ xHonestAt rd p pk e m sig (.st k)) i = xdEnd pk e m sig i := fun i hi ↦ by
    rw [streamValue, xh_stream hi, cutValue_cutWords (streamCut_le i) (length_xdEnd pk e m sig hi)]
  have hin : keyInput (xC0.eval (xHonestAt rd p pk e m sig)) (xTpk.eval (xHonestAt rd p pk e m sig))
      (fun k ↦ (xSt k).eval (xHonestAt rd p pk e m sig)) 80 = xdKeyInput pk e m sig := by
    rw [keyInput, c.leaf_pre, xdHint_pBytes, xdKeyInput]
    exact congrArg _ (List.flatMap_congr fun i hi ↦ hst i (List.mem_range.mp hi))
  refine streamHash_complete streamOk_80 c.c0_holds c.tpk_holds (fun i hi ↦ ⟨_, length_xdEnd pk e m sig hi, ?_⟩)
    (fun j _ ↦ ?_) ?_
  · rw [streamCells_map]
    exact xh_stream hi
  · rw [hin]; rfl
  · rw [hin]; rfl

end
end LeanVM.Guest.B1.Sig
