/-
  LeanVM.Guest.B1.Sig.SphincsHonestP

  `verify_lean_sphincs`'s prologue at the honest words: the hinted words, the range rows, the
  ranges, the claim's stores.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestVerify
public import LeanVM.Guest.B1.Sig.ClaimHint
public import LeanVM.Guest.B1.Sig.SphincsDigest
public import LeanVM.Guest.B1.Sig.SphincsHonestFors
public import LeanVM.Guest.B1.Sig.DigestRow
public import LeanVM.Guest.B1.Sig.SphincsHonestHyper
public import LeanVM.Guest.B1.Sig.IfaceBase
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

/-!
# The prologue, honestly

The hinted words are in `K` (`spInK_holds`), the two range rows hold (`spRangeRows_holds`), the
window, junk and FORS range checks hold on a memory holding its first `256` words
(`spWinRanges_holds`, `spJunkRanges_holds`, `spForsRanges_holds`), and the claim's stores hold when
the words at the pointer are the claim's cells (`spStores_holds`). `H_msg`'s row writes the digest
(`spDigCmd_holds`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol.KeccakHash
open HashSig (Message)

@[expose] public section

section P

variable {pk : Sphincs.PublicKey} {m : Message} {σ : Sphincs.Signature} {rd : Reader} {bb p : E}

/-! ## The hinted words -/

theorem shH_word {i : ℕ} (hi : i < 5) : ∃ n < 2 ^ 32, shHintE pk m i = word n 0 :=
  ⟨_, (shHint_ok (pk := pk) (m := m)).p i hi, (Hint.ofBytes_words length_shRoot.le (rn := 0) rfl).p i hi⟩

theorem shJunk0_word : ∃ n < 2 ^ 32, shJunk pk m σ 0 = word n 0 := lowBytesWord_lt (by simp)

theorem shCtr_word (l : ℕ) : ∃ n < 2 ^ 32, shCtrE σ l = word n 0 := lowBytesWord_lt (by simp)

theorem shRnd1_word : ∃ n < 2 ^ 32, shRndE σ 1 = word n 0 := lowBytesWord_lt (by simp [length_shR])

theorem spInK_holds : Cmd.SatList rd (sphHonest pk m σ rd bb p) spInK := by
  have hH : ∀ k, IsInK (sphHonest pk m σ rd bb p (.h k)) := isInK_claimHint length_shRoot.le
  have hC : ∀ l, IsInK (sphHonest pk m σ rd bb p (.ctr l)) := fun _ => isInK_lowBytesWord _
  simp only [spInK, Cmd.satList_append, Cmd.satList_unroll]
  exact ⟨fun k _ _ => ⟨⟨hH _, hH _⟩, trivial⟩, ⟨hH _, isInK_lowBytesWord _⟩, ⟨isInK_lowBytesWord _, hC 0⟩, ⟨hC 1, hC 2⟩,
    trivial⟩

/-! ## The range rows -/

/-- **The range rows hold.** -/
theorem spRangeRows_holds : Cmd.SatList rd (sphHonest pk m σ rd bb p) spRangeRows := by
  refine ⟨rangeRow_complete (by simp) ?_ rfl, rangeRow_complete (by simp) ?_ rfl, trivial⟩
  · have h : ∀ i < 5, ∃ n < 2 ^ 32, (spH i).eval (sphHonest pk m σ rd bb p) = word n 0 := fun _ hi => shH_word hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), shRnd1_word⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨shJunk0_word, shCtr_word 0, shCtr_word 1, shCtr_word 2⟩

/-! ## The ranges -/

theorem shWin_lt {j : ℕ} (hj : j < 5) : shWin pk m σ j < spWinArms j := by
  have h0 := shL0_lt (pk := pk) (m := m) (σ := σ)
  have h1 := shL1_lt (pk := pk) (m := m) (σ := σ)
  interval_cases j <;> simp [shWin, spWinArms] <;> omega

/-- **The index windows' range checks hold.** -/
theorem spWinRanges_holds (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome) :
    Cmd.SatList rd (sphHonest pk m σ rd bb p) spWinRanges := by
  rw [spWinRanges, Cmd.satList_unroll]
  exact fun j _ hj => ⟨range_honest hm (shWin_lt hj) (spWinArms_le j) rfl rfl rfl rfl, trivial⟩

theorem shJunkN_lt_arms : ∀ i < 4, shJunkN pk m σ (i + 1) < spJunkArms i := by
  have b : ∀ k, shByte pk m σ k < 256 := fun k => UInt8.toNat_lt _
  intro i hi
  interval_cases i <;> simp only [shJunkN, spJunkArms, List.getD_cons_zero, List.getD_cons_succ] <;>
    have := b 31 <;> have := b 21 <;> have := b 22 <;> have := b 26 <;> omega

/-- **The junk's range checks hold.** -/
theorem spJunkRanges_holds (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome) :
    Cmd.SatList rd (sphHonest pk m σ rd bb p) spJunkRanges := by
  rw [spJunkRanges, Cmd.satList_unroll]
  exact fun i _ hi => ⟨range_honest hm (shJunkN_lt_arms i hi) (by interval_cases i <;> decide) rfl rfl rfl rfl, trivial⟩

theorem shFw_lt {i : ℕ} (hi : i < 2 * spTrees) : shFw pk m σ i < spArms := by
  have hs := shS_lt_1024 (pk := pk) (m := m) (σ := σ) (ch := i / 2) (by simp only [spTrees] at hi; omega)
  show _ < 32
  unfold shFw
  split_ifs <;> omega

/-- **The FORS windows' range checks hold.** -/
theorem spForsRanges_holds (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome) :
    Cmd.SatList rd (sphHonest pk m σ rd bb p) (unroll 0 (2 * spTrees) fun i =>
      [.range (sv (.fw i)) (sv (.rcf i 0)) (sv (.rcf i 1)) (sv (.rcf i 2)) (.const (rangeBound spArms))]) := by
  rw [Cmd.satList_unroll]
  exact fun i _ hi => ⟨range_honest hm (shFw_lt hi) (by decide) rfl rfl rfl rfl, trivial⟩

/-! ## The claim's stores -/

/-- **The claim's stores hold** when the five words at the pointer are the claim's cells. -/
theorem spStores_holds (hc : ClaimCellsAt rd p (Prover.cellsOfBytes (Node.LeanSphincsClaim.bytes (pk, m)))) :
    Cmd.SatList rd (sphHonest pk m σ rd bb p) spStores := by
  simp only [spStores, Cmd.satList_unroll]
  intro k _ hk
  simp only [Cmd.SatList, Cmd.Sat, and_true]
  have hg := (shHint_words (pk := pk) (m := m) (σ := σ)).gsig_eq (shHint_ok (pk := pk) (m := m))
  rw [← Hint.ofBytes_cells length_shRoot length_shP length_shMsg] at hg
  have := hc k (by omega)
  rw [show Node.LeanSphincsClaim.bytes (pk, m) = shRoot pk ++ shP pk ++ shMsg m from rfl, ← hg] at this
  rw [spRawTms_eval k (by omega)]
  exact this

/-! ## `H_msg`'s row -/

theorem shR_bytes : cellBytes (shRndE σ 0) ++ leBytes (shRn σ) 4 = shR σ := by
  rw [show shRndE σ 0 = Prover.cellOfBytes ((shR σ).take 16) from rfl, cellBytes_cellOfBytes (by simp [length_shR]),
    List.take_take, Nat.min_self, shRn_spec.2, List.take_append_drop]

/-- **`H_msg`'s row holds.** -/
theorem spDigCmd_holds : Cmd.Sat rd (sphHonest pk m σ rd bb p) spDigCmd := by
  refine (spDigCmd_iff (ρ := sphHonest pk m σ rd bb p) (shHint_words (pk := pk) (m := m)) shHint_ok
    shRn_spec.1).mpr ⟨rfl, ?_⟩
  rw [show sphHonest pk m σ rd bb p (.rnd 0) = shRndE σ 0 from rfl, shR_bytes, Hint.ofBytes_pBytes length_shP,
    Hint.ofBytes_rootBytes length_shRoot, Hint.ofBytes_msgBytes length_shMsg]
  rfl

end P

end
end LeanVM.Guest.B1.Sig
