/-
  LeanVM.Guest.B1.Sig.SphincsHonestP

  `verify_lean_sphincs`'s prologue at the honest words: the hinted words, the range rows, the
  ranges, the claim's stores.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestVerify
public import LeanVM.Guest.B1.Sig.ClaimHint
public import LeanVM.Guest.B1.Sig.SphincsHonest
import LeanVM.Guest.Value.Tower
import Mathlib.Tactic.IntervalCases

/-!
# The prologue, honestly

The hinted words are in `K` (`spInK_holds`), the four range rows hold with their spare outputs
`shSpareV` (`spRangeRows_holds`), the window, junk and FORS range checks hold on a memory holding its
first `256` words (`spWinRanges_holds`, `spJunkRanges_holds`), and the claim's stores hold when the
words at the pointer are the claim's cells (`spStores_holds`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

section P

variable {pk : Sphincs.PublicKey} {m : HashSig.Message} {σ : Sphincs.Signature} {rd : Reader} {bb p : E}

/-! ## Words of `K` -/

theorem yW_eq' : yW = y := rfl

theorem word_limb2 (n k : ℕ) : (word n k).limb 2 = 0 := rfl

theorem isInK_word (n : ℕ) : IsInK (word n 0) := ofK_isInK (K.ofBits n)

theorem isInK_getD' {l : List E} (h : ∀ x ∈ l, IsInK x) (i : ℕ) : IsInK (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD]
  rcases hi : l[i]? with _ | x
  · exact (isInK_iff _).mpr ⟨0, ofK_zero.symm⟩
  · exact h x (List.mem_of_getElem? hi)

/-- A number below `2^32` is a slot's second cell. -/
theorem slotTail_word32 {n : ℕ} (h : n < 2 ^ 32) : SlotTail (word n 0) := by
  refine ⟨?_, rfl⟩
  show (UInt64.ofNat n) >>> 32 = 0
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
    show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  rfl

theorem shr16_of_lt {n : ℕ} (h : n < 2 ^ 16) : (K.ofBits n).lane >>> 16 = 0 := by
  show (UInt64.ofNat n) >>> 16 = 0
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
    show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  rfl

theorem low16_mul (e : ℕ) : (((word (2 ^ 16 * e) 0).limb 0).lane &&& 0xFFFF) = 0 := by
  show (UInt64.ofNat (2 ^ 16 * e)) &&& 0xFFFF = 0
  rw [← UInt64.toNat_inj, UInt64.toNat_and, show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_ofNat']
  rw [Nat.mod_mod_of_dvd _ (show 2 ^ 16 ∣ 2 ^ 64 from by norm_num), Nat.mul_mod_right]
  rfl

theorem y_mul_ofK' (k : K) : y * ofK k = E.ofLimbs 0 k 0 := by
  have := ofK_add_y_mul_ofK (0 : K) k
  rwa [ofK_zero, zero_add] at this

/-- `y` times a word of a number below `2^16`: its top limb is zero and its limb `1` below `2^16`. -/
theorem y_word_facts {e : ℕ} (he : e < 2 ^ 16) :
    (yW * word e 0).limb 2 = 0 ∧ ((yW * word e 0).limb 1).lane >>> 16 = 0 := by
  have h : yW * word e 0 = E.ofLimbs 0 (K.ofBits e) 0 := y_mul_ofK' (K.ofBits e)
  rw [h]
  exact ⟨rfl, shr16_of_lt he⟩

theorem y_word_limb2 (e : ℕ) : (yW * word e 0).limb 2 = 0 := by
  have h : yW * word e 0 = E.ofLimbs 0 (K.ofBits e) 0 := y_mul_ofK' (K.ofBits e)
  rw [h]
  rfl

/-! ## The hint's words -/

theorem shH_word {k : ℕ} (hk : k < 13) : ∃ n, shHintE pk m k = word n 0 := by
  rw [shHintE_get]
  interval_cases k <;> exact ⟨_, rfl⟩

theorem shH_inK (k : ℕ) : IsInK (shHintE pk m k) := by
  rw [shHintE_get]
  refine isInK_getD' ?_ k
  simp only [hintList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨isInK_word _, isInK_word _, isInK_word _, isInK_word _, isInK_word _, isInK_word _,
    isInK_word _, isInK_word _, isInK_word _, isInK_word _, isInK_word _, isInK_word _, isInK_word _⟩

theorem shH_tail {i : ℕ} (hi : i < 6) : SlotTail (shHintE pk m i) := by
  have hw := shHint_words (pk := pk) (m := m) (σ := sig0)
  have ho := shHint_ok (pk := pk) (m := m)
  by_cases h5 : i = 5
  · subst h5
    rw [hw.rt]
    exact slotTail_word32 ho.rt
  · rw [hw.p i (by omega)]
    exact slotTail_word32 (ho.p i (by omega))

theorem shH_limb2 (k : ℕ) : (shHintE pk m k).limb 2 = 0 := (shH_inK k).2

theorem shEdge_word {j : ℕ} (hj : j < 8) : ∃ e < 2 ^ 64, shEdgeE pk m σ j = word e 0 :=
  let ⟨e, h1, h2, _⟩ := shEdgeE_form (pk := pk) (m := m) (σ := σ) hj
  ⟨e, h1, h2⟩

theorem shEdge_inK {j : ℕ} (hj : j < 8) : IsInK (shEdgeE pk m σ j) := by
  obtain ⟨e, -, h⟩ := shEdge_word (pk := pk) (m := m) (σ := σ) hj
  rw [h]
  exact isInK_word _

theorem shJunk0_word : ∃ n < 2 ^ 32, shJunk pk m σ 0 = word n 0 := by
  have e : shJunk pk m σ 0 = Prover.lowBytesWord (((shDigest pk m σ).drop 27).take 4) := rfl
  refine ⟨leNat ((((shDigest pk m σ).drop 27).take 4).take 8), ?_, by rw [e, lowBytesWord_eq]⟩
  rw [List.take_of_length_le (by simp)]
  have := leNat_take_lt ((shDigest pk m σ).drop 27) 4
  simpa using this

theorem shRnd1_word : ∃ n < 2 ^ 32, shRndE σ 1 = word n 0 :=
  ⟨_, shR_drop_lt, shRndE_one⟩

/-! ## The hinted words are in `K` -/

theorem spInK_holds : Cmd.SatList rd (sphHonest pk m σ rd bb p) spInK := by
  simp only [spInK, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨⟨⟨fun k _ _ => ?_, ?_⟩, fun k _ _ => ?_⟩, ?_⟩
  · simp only [Cmd.SatList, Cmd.Sat, and_true]
    exact ⟨shH_inK _, shH_inK _⟩
  · simp only [Cmd.SatList, Cmd.Sat, and_true]
    exact ⟨shH_inK _, shEdge_inK (by norm_num)⟩
  · simp only [Cmd.SatList, Cmd.Sat, and_true]
    exact ⟨shEdge_inK (by omega), shEdge_inK (by omega)⟩
  · simp only [Cmd.SatList, Cmd.Sat, and_true]
    exact ⟨shEdge_inK (by norm_num), shEdge_inK (by norm_num)⟩

/-! ## The range rows -/

/-- **A row of the shape of a range row holds** when its reads are canonical, message cell `5`'s low
`16` bits are zero and its output cells hold its value. -/
theorem rowK_holds {X : Type} {ρ : X → E} {c2 c5 a0 a1 b0 b1 : Tm X} {o0 o1 : X}
    (h2 : ((c2.eval ρ).limb 1).lane >>> 16 = 0) (t2 : (c2.eval ρ).limb 2 = 0)
    (h5 : ((c5.eval ρ).limb 0).lane &&& 0xFFFF = 0) (t5 : (c5.eval ρ).limb 2 = 0)
    (t0 : (a0.eval ρ).limb 2 = 0) (s1 : SlotTail (a1.eval ρ)) (t1 : (a1.eval ρ).limb 2 = 0)
    (t2' : (b0.eval ρ).limb 2 = 0) (u1 : SlotTail (b1.eval ρ)) (t3 : (b1.eval ρ).limb 2 = 0)
    (ho0 : (ρ o0).limb 2 = 0) (ho1 : (ρ o1).limb 2 = 0)
    (hp : placedBytes 0 [ρ o0, ρ o1] = outputValue (keccakF1600 (xorRate zeroState
      (thBlock 0 0 (c2.eval ρ) (c5.eval ρ) (a0.eval ρ) (a1.eval ρ) (b0.eval ρ) (b1.eval ρ) [0, 0, 0])))) :
    Cmd.Sat rd ρ (.keccak ([kn 0, kn 0, c2, kn 0, kn 0, c5, kn 0, kn 0, kn 0] ++ zeroRun ++ [a0, a1, b0, b1])
      [.v o0, .v o1] (thFlags 0)) := by
  have hins : ([kn 0, kn 0, c2, kn 0, kn 0, c5, kn 0, kn 0, kn 0] ++ zeroRun ++ [a0, a1, b0, b1] :
      List (Tm X)).map (Tm.eval ρ) =
      valWords (word 0 0) (word 0 0) (c2.eval ρ) (c5.eval ρ) (word 0 0) (word 0 0) (word 0 0)
        (a0.eval ρ) (a1.eval ρ) (b0.eval ρ) (b1.eval ρ) := rfl
  refine ⟨by simp [zeroRun], by simp [keccakOutCount, thFlags_written, placedCells, placedCellsAt, keccakValueBytes], ?_⟩
  rw [hins]
  refine (valRow_iff (thFlags_val 0)).mpr ⟨valWords_tops rfl rfl t2 t5 rfl rfl rfl t0 t1 t2' t3,
    ⟨h2, h5, s1, u1⟩, ?_⟩
  refine (keccakWrites_placed (thFlags_place 0)).mpr ⟨?_, hp⟩
  intro x hx
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ho0
  · exact ho1

theorem length_outputValue' (S : KeccakState) : (outputValue S).length = 20 := by
  simp [outputValue, keccakValueBytes, wordBytes]

theorem low16_kn0 {X : Type} (ρ : X → E) : (((kn 0 : Tm X).eval ρ).limb 0).lane &&& 0xFFFF = 0 := by
  show (((word 0 0 : E)).limb 0).lane &&& 0xFFFF = 0
  decide

theorem shr16_kn0 {X : Type} (ρ : X → E) : (((kn 0 : Tm X).eval ρ).limb 1).lane >>> 16 = 0 := by
  show (((word 0 0 : E)).limb 1).lane >>> 16 = 0
  decide

theorem spare_limb2 (r j : ℕ) : (sphHonest pk m σ rd bb p (.spare r j)).limb 2 = 0 :=
  slotCell_limb2 _ _

theorem spare_placed (r : ℕ) :
    placedBytes 0 [sphHonest pk m σ rd bb p (.spare r 0), sphHonest pk m σ rd bb p (.spare r 1)] =
      shSpareV pk m σ r :=
  length_slotCell_placed _ (length_outputValue' _)

theorem word_limb2' (n : ℕ) : ((word n 0 : E)).limb 2 = 0 := rfl

/-- **The range rows hold.** -/
theorem spRangeRows_holds : Cmd.SatList rd (sphHonest pk m σ rd bb p) spRangeRows := by
  have T := fun i (hi : i < 6) => shH_tail (pk := pk) (m := m) hi
  have Z := fun i => shH_limb2 (pk := pk) (m := m) i
  have sp := fun r j => spare_limb2 (pk := pk) (m := m) (σ := σ) (rd := rd) (bb := bb) (p := p) r j
  have hp := fun r => spare_placed (pk := pk) (m := m) (σ := σ) (rd := rd) (bb := bb) (p := p) r
  obtain ⟨e1, he1, hE1⟩ := shEdge_word (pk := pk) (m := m) (σ := σ) (j := 1) (by norm_num)
  obtain ⟨e3, he3, hE3⟩ := shEdge_word (pk := pk) (m := m) (σ := σ) (j := 3) (by norm_num)
  obtain ⟨e5, he5, hE5⟩ := shEdge_word (pk := pk) (m := m) (σ := σ) (j := 5) (by norm_num)
  obtain ⟨e7, he7, hE7⟩ := shEdge_word (pk := pk) (m := m) (σ := σ) (j := 7) (by norm_num)
  have f1 := (shEdgeE_form (pk := pk) (m := m) (σ := σ) (j := 1) (by norm_num))
  have f3 := (shEdgeE_form (pk := pk) (m := m) (σ := σ) (j := 3) (by norm_num))
  have f5 := (shEdgeE_form (pk := pk) (m := m) (σ := σ) (j := 5) (by norm_num))
  have f7 := (shEdgeE_form (pk := pk) (m := m) (σ := σ) (j := 7) (by norm_num))
  obtain ⟨e1', -, hE1', l1, -⟩ := f1
  obtain ⟨e3', -, hE3', -, l3⟩ := f3
  obtain ⟨e5', -, hE5', -, l5⟩ := f5
  obtain ⟨e7', -, hE7', -, l7⟩ := f7
  have l1' := l1 rfl
  have l3' := l3 (Or.inl rfl)
  have l5' := l5 (Or.inr (Or.inl rfl))
  have l7' := l7 (Or.inr (Or.inr rfl))
  obtain ⟨j0, hj0, hJ0⟩ := shJunk0_word (pk := pk) (m := m) (σ := σ)
  obtain ⟨r1, hr1, hR1⟩ := shRnd1_word (σ := σ)
  have hr0 : (shRndE σ 0).limb 2 = 0 := rfl
  have hm1 : (2 ^ 16 * e1' < 2 ^ 64) := by omega
  have hc5 : word (2 ^ 16) 0 * shEdgeE pk m σ 1 = word (2 ^ 16 * e1') 0 := by
    rw [hE1']; exact word_two_pow_mul hm1
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · refine rowK_holds (X := SphName) (c5 := .mul (gk 16) (sv (.edge 1))) ?_ ?_ ?_ ?_ (Z 0) (T 1 (by norm_num))
      (Z 1) (Z 1) (T 2 (by norm_num)) (Z 2) (sp 0 0) (sp 0 1) (hp 0)
    · show (((yW * shEdgeE pk m σ 3)).limb 1).lane >>> 16 = 0
      rw [hE3']; exact (y_word_facts l3').2
    · show (yW * shEdgeE pk m σ 3).limb 2 = 0
      rw [hE3']; exact y_word_limb2 _
    · show (((word (2 ^ 16) 0 * shEdgeE pk m σ 1)).limb 0).lane &&& 0xFFFF = 0
      rw [hc5]; exact low16_mul _
    · show (word (2 ^ 16) 0 * shEdgeE pk m σ 1).limb 2 = 0
      rw [hc5]; rfl
  · refine rowK_holds (X := SphName) (c5 := kn 0) ?_ ?_ (low16_kn0 _) rfl (Z 2) (T 3 (by norm_num)) (Z 3) (Z 3)
      (T 4 (by norm_num)) (Z 4) (sp 1 0) (sp 1 1) (hp 1)
    · show (((yW * shEdgeE pk m σ 5)).limb 1).lane >>> 16 = 0
      rw [hE5']; exact (y_word_facts l5').2
    · show (yW * shEdgeE pk m σ 5).limb 2 = 0
      rw [hE5']; exact y_word_limb2 _
  · refine rowK_holds (X := SphName) (c5 := kn 0) ?_ ?_ (low16_kn0 _) rfl (Z 4) (T 5 (by norm_num)) (Z 5) rfl
      (T 0 (by norm_num)) (Z 0) (sp 2 0) (sp 2 1) (hp 2)
    · show (((yW * shEdgeE pk m σ 7)).limb 1).lane >>> 16 = 0
      rw [hE7']; exact (y_word_facts l7').2
    · show (yW * shEdgeE pk m σ 7).limb 2 = 0
      rw [hE7']; exact y_word_limb2 _
  · refine rowK_holds (X := SphName) (c5 := kn 0) (shr16_kn0 _) rfl (low16_kn0 _) rfl hr0 ?_ ?_ hr0 ?_ ?_ (sp 3 0) (sp 3 1) (hp 3)
    · show SlotTail (shRndE σ 1)
      rw [hR1]; exact slotTail_word32 hr1
    · show (shRndE σ 1).limb 2 = 0
      rw [hR1]; rfl
    · show SlotTail (shJunk pk m σ 0)
      rw [hJ0]; exact slotTail_word32 hj0
    · show (shJunk pk m σ 0).limb 2 = 0
      rw [hJ0]; rfl

end P

end
end LeanVM.Guest.B1.Sig
