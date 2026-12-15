/-
  LeanVM.Guest.B1.Sig.SphincsHonestP

  `verify_lean_sphincs`'s prologue at the honest words: the hinted words, the range rows, the
  ranges, the claim's stores.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestVerify
public import LeanVM.Guest.B1.Sig.ClaimHint
public import LeanVM.Guest.B1.Sig.SphincsHonest
public import LeanVM.Guest.B1.Sig.SphincsHonestFors
public import LeanVM.Guest.B1.Sig.KBlock
public import LeanVM.Guest.B1.Sig.SphincsHonestHyper
public import LeanVM.Guest.B1.Sig.IfaceBase
import LeanVM.Guest.Value.Tower
import LeanVM.Facts.Lanes
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

/-!
# The prologue, honestly

The hinted words are in `K` (`spInK_holds`), the four range rows hold with their spare outputs
`shSpareV` (`spRangeRows_holds`), the window, junk and FORS range checks hold on a memory holding its
first `256` words (`spWinRanges_holds`, `spJunkRanges_holds`), and the claim's stores hold when the
words at the pointer are the claim's cells (`spStores_holds`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

section P

variable {pk : Sphincs.PublicKey} {m : HashSig.Message} {σ : Sphincs.Signature} {rd : Reader} {bb p : E}

/-! ## Words of `K` -/

/-- A list's first `k n` bytes are its `n` chunks of `k` bytes. -/
theorem sh_take_eq_flatMap_chunks (bs : List UInt8) (k n : ℕ) :
    bs.take (k * n) = (List.range n).flatMap fun i ↦ (bs.drop (k * i)).take k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ← ih, List.flatMap_singleton,
      Nat.mul_succ k n, List.take_add]

theorem length_pBytes (h : Hint) : h.pBytes.length = 20 := by simp [Hint.pBytes]

theorem length_rootBytes (h : Hint) : h.rootBytes.length = 20 := by simp [Hint.rootBytes]

theorem length_msgBytes (h : Hint) : h.msgBytes.length = 40 := by simp [Hint.msgBytes]

theorem yW_eq' : yW = y := rfl

theorem word_limb2 (n k : ℕ) : (word n k).limb 2 = 0 := rfl

theorem shIsInK_word (n : ℕ) : IsInK (word n 0) := ofK_isInK (K.ofBits n)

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
  exact ⟨shIsInK_word _, shIsInK_word _, shIsInK_word _, shIsInK_word _, shIsInK_word _, shIsInK_word _,
    shIsInK_word _, shIsInK_word _, shIsInK_word _, shIsInK_word _, shIsInK_word _, shIsInK_word _, shIsInK_word _⟩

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
  exact shIsInK_word _

theorem shJunk0_word : ∃ n < 2 ^ 32, shJunk pk m σ 0 = word n 0 := by
  have e : shJunk pk m σ 0 = Prover.lowBytesWord (((shDigest pk m σ).drop 27).take 4) := rfl
  refine ⟨leNat ((((shDigest pk m σ).drop 27).take 4).take 8), ?_, by rw [e, sph_lowBytesWord_eq]⟩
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

/-! ## Cells read back -/

/-- **A cell's bytes read back**: `Prover.cellOfBytes` of a cell's bytes and more is the cell, its
top limb zero. -/
theorem sh_cellOfBytes_cellBytes {c : E} (h : c.limb 2 = 0) (rest : List UInt8) :
    Prover.cellOfBytes (cellBytes c ++ rest) = c := by
  have e : cellBytes c ++ rest =
      wordBytes (c.limb 0).lane ++ (wordBytes (c.limb 1).lane ++ rest) := by
    simp [cellBytes, K.toBytes, List.append_assoc]
  rw [Prover.cellOfBytes, e, littleEndianLane_eq_drop _ 1, Nat.mul_one,
    List.drop_left' (by simp [wordBytes_eq]), littleEndianLane_wordBytes_append,
    littleEndianLane_wordBytes_append]
  conv_rhs => rw [eq_ofLimbs_of_limb2 h]

/-- **Cells read back from their bytes**. -/
theorem sh_cellsOfBytes_cellsBytes : ∀ cs : List E, (∀ c ∈ cs, c.limb 2 = 0) →
    Prover.cellsOfBytes (cellsBytes cs) = cs
  | [], _ => rfl
  | c :: cs, h => by
    have ih := sh_cellsOfBytes_cellsBytes cs fun c hc => h c (List.mem_cons_of_mem _ hc)
    have hc16 : (cellBytes c).length = 16 := by simp [cellBytes, K.toBytes, wordBytes_eq]
    have hl : (cellBytes c ++ cellsBytes cs).length / 16 = cs.length + 1 := by
      simp only [List.length_append, hc16, length_cellsBytes]
      omega
    have hb : ∀ i, (cellBytes c ++ cellsBytes cs).drop (16 * (i + 1)) = (cellsBytes cs).drop (16 * i) :=
      fun i => by
        rw [show 16 * (i + 1) = 16 + 16 * i by omega, ← List.drop_drop, List.drop_left' hc16]
    rw [cellsBytes_cons, Prover.cellsOfBytes, hl, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ (· :: ·) ?_ ?_
    · simpa using sh_cellOfBytes_cellBytes (h c List.mem_cons_self) (cellsBytes cs)
    · rw [Prover.cellsOfBytes, show (cellsBytes cs).length / 16 = cs.length by simp] at ih
      refine Eq.trans ?_ ih
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp, hb]

/-! ## The digest's block -/

/-- The frame's first four bytes, as the number whose `x^32` multiple the guest's constant is. -/
abbrev shdF : ℕ := spFrame0 / 2 ^ 32

theorem shd_frame0_word : wordN spFrame0 = word (2 ^ 32 * shdF) 0 := by decide +kernel

/-- **The frame's bytes**: the first four, then the frame cell's sixteen. -/
theorem shd_frame_bytes : leBytes shdF 4 ++ cellBytes (wordN spFrame) = Sphincs.messageFrame := by
  decide +kernel

/-- **The digest's padded block**: the cells `dg[0..9]` the hint builds, with `R`'s first sixteen
bytes `d0` and its last four's number `rn`, hold the padded block of `R ‖ P ‖ root ‖ M'`. -/
theorem shd_digest_block {h : Hint} (ho : h.Ok) {rn : ℕ} (hrn : rn < 2 ^ 32) (d0 : E) :
    (cellsBytes [d0, cellOf (rn + 2 ^ 32 * h.p 0) (h.p 1 + 2 ^ 32 * h.p 2),
      cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0, cellOf h.l1 (h.rt + 2 ^ 32 * shdF), wordN spFrame,
      cellOf (h.m 0) (h.m 1), cellOf (h.m 2) (h.m 3), cellOf (h.m 4) 1, word (2 ^ 63) 0]).take 136 =
    padBlock (Sphincs.messageDigestInput (cellBytes d0 ++ leBytes rn 4) h.pBytes h.rootBytes h.msgBytes) := by
  have e8 := digestCells_bytes ho d0 (wordN spFrame) hrn (f := shdF) (T := 1) (by decide +kernel)
    (by norm_num)
  have hc : [d0, cellOf (rn + 2 ^ 32 * h.p 0) (h.p 1 + 2 ^ 32 * h.p 2),
      cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0, cellOf h.l1 (h.rt + 2 ^ 32 * shdF), wordN spFrame,
      cellOf (h.m 0) (h.m 1), cellOf (h.m 2) (h.m 3), cellOf (h.m 4) 1, word (2 ^ 63) 0] =
      [d0, cellOf (rn + 2 ^ 32 * h.p 0) (h.p 1 + 2 ^ 32 * h.p 2),
      cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0, cellOf h.l1 (h.rt + 2 ^ 32 * shdF), wordN spFrame,
      cellOf (h.m 0) (h.m 1), cellOf (h.m 2) (h.m 3), cellOf (h.m 4) 1] ++ [word (2 ^ 63) 0] := rfl
  have hD : Sphincs.messageDigestInput (cellBytes d0 ++ leBytes rn 4) h.pBytes h.rootBytes h.msgBytes =
      cellBytes d0 ++ (leBytes rn 4 ++ h.pBytes ++ h.rootBytes ++ leBytes shdF 4 ++
        cellBytes (wordN spFrame) ++ h.msgBytes) := by
    simp only [Sphincs.messageDigestInput, ← shd_frame_bytes, List.append_assoc]
  have htail : leBytes 1 8 ++ cellBytes (word (2 ^ 63) 0) =
      [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  have hl : (Sphincs.messageDigestInput (cellBytes d0 ++ leBytes rn 4) h.pBytes h.rootBytes
      h.msgBytes).length = 120 := by
    rw [hD]
    simp [length_pBytes, length_rootBytes, length_msgBytes, cellBytes, K.toBytes, wordBytes_eq]
  have hfull : cellsBytes [d0, cellOf (rn + 2 ^ 32 * h.p 0) (h.p 1 + 2 ^ 32 * h.p 2),
      cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0, cellOf h.l1 (h.rt + 2 ^ 32 * shdF), wordN spFrame,
      cellOf (h.m 0) (h.m 1), cellOf (h.m 2) (h.m 3), cellOf (h.m 4) 1, word (2 ^ 63) 0] =
      Sphincs.messageDigestInput (cellBytes d0 ++ leBytes rn 4) h.pBytes h.rootBytes h.msgBytes ++
        [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0] := by
    rw [hc, cellsBytes_append, e8, hD, ← htail]
    simp [cellsBytes, List.append_assoc]
  rw [hfull]
  generalize Sphincs.messageDigestInput (cellBytes d0 ++ leBytes rn 4) h.pBytes h.rootBytes h.msgBytes = Dt
    at hl ⊢
  have hr : rate = 136 := rfl
  have hlenL : ((Dt ++
      [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0]).take 136).length = 136 := by
    simp [hl]
  have hlenR := length_padBlock Dt (by omega)
  refine ext_getD (hlenL.trans (hr ▸ hlenR).symm) fun j hj => ?_
  have hj' : j < 136 := hlenL ▸ hj
  have htl : ∀ k < 16, ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0] : List UInt8).getD k 0 =
      if k = 0 then 1 else if k = 15 then 128 else 0 := by decide
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj',
    ← List.getD_eq_getElem?_getD, padBlock_getD _ (by omega) hj']
  by_cases h120 : j < 120
  · rw [getD_append_left' (show j < Dt.length by omega), ite_eq_left (show j < Dt.length by omega)]
  · rw [getD_append_right' (by omega), hl, htl (j - 120) (by omega), ite_eq_right (show ¬ j < 120 by omega)]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- **The digest row's reads**: the words `H_msg`'s row reads are the guest's sums over the hint. -/
theorem shd_dig_ins (ρ : SphName → E) :
    ([ρ (.rnd 0), (spDg1.eval ρ), spDg2.eval ρ, spDg3.eval ρ, (cn spFrame : Tm SphName).eval ρ, spDg5.eval ρ,
        spDg6.eval ρ, spDg7.eval ρ, (kClose : Tm SphName).eval ρ] ++ [0, 0, 0, 0] ++ [0, 0, 0, 0]) =
    [ρ (.rnd 0), gdg1 (fun k => ρ (.h k)) (ρ (.rnd 1)), gdg2 (fun k => ρ (.h k)),
      gdg3 (fun k => ρ (.h k)) (word (2 ^ 32 * shdF) 0), wordN spFrame, gdg5 (fun k => ρ (.h k)),
      gdg6 (fun k => ρ (.h k)), gdg7 (fun k => ρ (.h k)) (word 1 0), word (2 ^ 63) 0] ++ [0, 0, 0, 0] ++
        [0, 0, 0, 0] := by
  rw [← shd_frame0_word]
  simp only [spDg1, spDg2, spDg3, spDg5, spDg6, spDg7, gdg1, gdg2, gdg3, gdg5, gdg6, gdg7, gq, spQ, spH, sv, Tm.eval]
  simp only [yW_eq', show (word 1 0 : E) = 1 from rfl, mul_one]


/-! ## The ranges -/

theorem sh_bound32 : bound32W = ofK (addressOfIndex 31) := by decide +kernel
theorem sh_bound64 : bound64W = ofK (addressOfIndex 63) := by decide +kernel
theorem sh_bound128 : bound128W = ofK (addressOfIndex 127) := by decide +kernel
theorem sh_bound8 : bound8W = ofK (addressOfIndex 7) := by decide +kernel
theorem sh_bound256 : bound256W = ofK (addressOfIndex 255) := by decide +kernel

theorem shWin_le' {j : ℕ} (hj : j < 5) : shWin pk m σ j ≤ spWinMax' j := by
  have h0 := shL0_lt (pk := pk) (m := m) (σ := σ)
  have h1 := shL1_lt (pk := pk) (m := m) (σ := σ)
  interval_cases j <;> simp [shWin, spWinMax'] <;> omega

/-- **The index windows' range checks hold.** -/
theorem spWinRanges_holds (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome) :
    Cmd.SatList rd (sphHonest pk m σ rd bb p) spWinRanges := by
  simp only [spWinRanges, Cmd.satList_unroll]
  intro j _ hj
  simp only [Cmd.SatList, and_true]
  have hle := shWin_le' (pk := pk) (m := m) (σ := σ) (by omega)
  refine sh_range_rc hm hle (by unfold spWinMax'; split_ifs <;> omega) rfl rfl rfl rfl ?_
  show spWinBound j = Prover.count (spWinMax' j)
  rw [count_eq]
  unfold spWinBound spWinMax'
  split_ifs
  · exact sh_bound32
  · exact sh_bound128
  · exact sh_bound64

theorem shJunkN_le : ∀ i < 4, shJunkN pk m σ (i + 1) ≤ spJunkMax i := by
  have b : ∀ k, shByte pk m σ k < 256 := fun k => UInt8.toNat_lt _
  intro i hi
  interval_cases i <;> simp only [shJunkN, spJunkMax, List.getD_cons_zero, List.getD_cons_succ] <;>
    have := b 31 <;> have := b 21 <;> have := b 22 <;> have := b 26 <;> omega

/-- **The junk's range checks hold.** -/
theorem spJunkRanges_holds (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome) :
    Cmd.SatList rd (sphHonest pk m σ rd bb p) spJunkRanges := by
  have key : ∀ i < 4, ∀ (x y t1 t2 : SphName) (k : Tm SphName), x = .junk (i + 1) →
      y = .rcj i 0 → t1 = .rcj i 1 → t2 = .rcj i 2 → k.eval (sphHonest pk m σ rd bb p) = Prover.count (spJunkMax i) →
      Cmd.Sat rd (sphHonest pk m σ rd bb p) (.range (.v x) (.v y) (.v t1) (.v t2) k) := by
    intro i hi x y t1 t2 k hx hy ht1 ht2 hk
    subst hx hy ht1 ht2
    refine sh_range_rc hm (shJunkN_le i hi) (by interval_cases i <;> norm_num [spJunkMax]) ?_ rfl rfl rfl hk
    show shJunk pk m σ (i + 1) = _
    simp [shJunk]
  refine ⟨key 0 (by norm_num) _ _ _ _ _ rfl rfl rfl rfl ?_, key 1 (by norm_num) _ _ _ _ _ rfl rfl rfl rfl ?_,
    key 2 (by norm_num) _ _ _ _ _ rfl rfl rfl rfl ?_, key 3 (by norm_num) _ _ _ _ _ rfl rfl rfl rfl ?_, trivial⟩
  · show bound256W = _; rw [count_eq, sh_bound256]; rfl
  · show bound64W = _; rw [count_eq, sh_bound64]; rfl
  · show bound128W = _; rw [count_eq, sh_bound128]; rfl
  · show bound8W = _; rw [count_eq, sh_bound8]; rfl

theorem shFw_le {i : ℕ} (hi : i < 34) : shFw pk m σ i ≤ 31 := by
  have hs := shS_lt_1024 (pk := pk) (m := m) (σ := σ) (ch := i / 2) (by omega)
  unfold shFw
  split_ifs <;> omega

/-- **The FORS windows' range checks hold.** -/
theorem spForsRanges_holds (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome) :
    Cmd.SatList rd (sphHonest pk m σ rd bb p)
      (unroll 0 (2 * spTrees) (fun i =>
        [.range (sv (.fw i)) (sv (.rcf i 0)) (sv (.rcf i 1)) (sv (.rcf i 2)) (.const bound32W)])) := by
  simp only [Cmd.satList_unroll]
  intro i _ hi
  simp only [Cmd.SatList, and_true]
  have : spTrees = 17 := rfl
  refine sh_range_rc hm (shFw_le (by omega)) (by norm_num) rfl rfl rfl rfl ?_
  show bound32W = Prover.count 31
  rw [count_eq, sh_bound32]

/-! ## The claim's stores -/

theorem shHint_pBytes : (shHint pk m).pBytes = shP pk := by
  have hl : ∀ i < 5, (((shP pk).drop (4 * i)).take 4).length = 4 := fun i hi => by
    simp [length_shP]; omega
  have h : ∀ i < 5, leBytes (shPn pk i) 4 = ((shP pk).drop (4 * i)).take 4 := fun i hi => by
    have := leBytes_leNat (((shP pk).drop (4 * i)).take 4)
    rwa [hl i hi] at this
  have hc := sh_take_eq_flatMap_chunks (shP pk) 4 5
  rw [List.take_of_length_le (by rw [length_shP])] at hc
  simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append] at hc
  refine Eq.trans ?_ hc.symm
  show leBytes (shPn pk 0) 4 ++ leBytes (shPn pk 1) 4 ++ leBytes (shPn pk 2) 4 ++ leBytes (shPn pk 3) 4 ++
    leBytes (shPn pk 4) 4 = _
  rw [h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num), h 4 (by norm_num)]
  simp only [List.append_assoc]

theorem shHint_msgBytes : (shHint pk m).msgBytes = shMsg m := by
  have hl : ∀ i < 5, (((shMsg m).drop (8 * i)).take 8).length = 8 := fun i hi => by
    simp [length_shMsg]; omega
  have h : ∀ i < 5, leBytes (leNat (((shMsg m).drop (8 * i)).take 8)) 8 = ((shMsg m).drop (8 * i)).take 8 :=
    fun i hi => by
      have := leBytes_leNat (((shMsg m).drop (8 * i)).take 8)
      rwa [hl i hi] at this
  have hc := sh_take_eq_flatMap_chunks (shMsg m) 8 5
  rw [List.take_of_length_le (by rw [length_shMsg])] at hc
  simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append] at hc
  refine Eq.trans ?_ hc.symm
  show leBytes (leNat (((shMsg m).drop (8 * 0)).take 8)) 8 ++ leBytes (leNat (((shMsg m).drop (8 * 1)).take 8)) 8 ++
    leBytes (leNat (((shMsg m).drop (8 * 2)).take 8)) 8 ++ leBytes (leNat (((shMsg m).drop (8 * 3)).take 8)) 8 ++
    leBytes (leNat (((shMsg m).drop (8 * 4)).take 8)) 8 = _
  rw [h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num), h 4 (by norm_num)]
  simp only [List.append_assoc]

/-- **The claim's cells** are the hint's. -/
theorem shClaim_cells :
    Prover.cellsOfBytes (Node.LeanSphincsClaim.bytes (pk, m)) = (shHint pk m).claimCells := by
  have e : Node.LeanSphincsClaim.bytes (pk, m) = shRoot pk ++ shP pk ++ shMsg m := rfl
  rw [e, ← shHint_rootBytes, ← shHint_pBytes, ← shHint_msgBytes, ← Hint.claimCells_bytes (shHint_ok (pk := pk) (m := m))]
  exact sh_cellsOfBytes_cellsBytes _ fun c hc => by
    simp only [Hint.claimCells, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem shRawTms_eval (i : ℕ) (hi : i < 5) :
    (spRawTms.getD i (kn 0)).eval (sphHonest pk m σ rd bb p) =
      (gsig (fun k => sphHonest pk m σ rd bb p (.h k)) (sphHonest pk m σ rd bb p (.rnd 1))).getD i 0 := by
  interval_cases i <;> rfl

/-- **The claim's stores hold** when the five words at the pointer are the claim's cells. -/
theorem spStores_holds (hc : ClaimCellsAt rd p (Prover.cellsOfBytes (Node.LeanSphincsClaim.bytes (pk, m)))) :
    Cmd.SatList rd (sphHonest pk m σ rd bb p) spStores := by
  simp only [spStores, Cmd.satList_unroll]
  intro k _ hk
  simp only [Cmd.SatList, Cmd.Sat, and_true]
  have hg := (shHint_words (pk := pk) (m := m) (σ := σ)).gsig_eq (shHint_ok (pk := pk) (m := m))
  rw [← shClaim_cells] at hg
  have := hc k (by omega)
  rw [← hg] at this
  rw [shRawTms_eval k (by omega)]
  exact this


/-! ## `H_msg`'s row -/

/-- **A fresh even row holds** over cells with zero top limbs whose bytes begin the padded block of
`data`, its two output cells the digest's halves. -/
theorem spFreshRow_mpr {cells : List E} (hlen : cells.length = 9) (ht : ∀ c ∈ cells, c.limb 2 = 0)
    {o0 o1 : E} {data : List UInt8} (hd : data.length < 136)
    (hblk : (cellsBytes cells).take 136 = padBlock data) (h : (o0, o1) = digestHalves (keccak256 data)) :
    KeccakHolds (.mk { two := true } rfl) (cells ++ [0, 0, 0, 0] ++ [0, 0, 0, 0]) [o0, o1] := by
  have hv : (KeccakFlags.mk { two := true } rfl).val = false := rfl
  rw [keccakHolds_noVal hv]
  have hI : ∀ c : Fin 13, cells13 (cells ++ [0, 0, 0, 0] ++ [0, 0, 0, 0]) c =
      cellsOfState zeroState false c + if c.val < 9 then cells.getD c 0 else 0 := by
    intro c
    rw [show cellsOfState zeroState false c = 0 from cellsOfState_zero false c, zero_add]
    by_cases hc : c.val < 9
    · rw [ite_eq_left hc]
      simp only [cells13, List.append_assoc]
      rw [List.getD_append _ _ _ _ (by omega)]
    · rw [ite_eq_right hc]
      simp only [cells13, List.append_assoc]
      rw [List.getD_append_right _ _ _ _ (by omega)]
      have : c.val - cells.length < 4 := by omega
      interval_cases hk : c.val - cells.length <;> rfl
  have e := stateOfCells_xor (odd := false) hI
  have hmem : ∀ x ∈ cells ++ [0, 0, 0, 0] ++ [0, 0, 0, 0], x.limb 2 = 0 := by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | hx) | hx
    · exact ht x hx
    · rcases hx with rfl | rfl | rfl | rfl <;> rfl
    · rcases hx with rfl | rfl | rfl | rfl <;> rfl
  refine ⟨fun c => ?_, fun k => ?_, ?_⟩
  · show ((cells ++ [0, 0, 0, 0] ++ [0, 0, 0, 0]).getD c.val 0).limb 2 = 0
    rw [List.getD_eq_getElem?_getD]
    rcases hi : (cells ++ [0, 0, 0, 0] ++ [0, 0, 0, 0])[c.val]? with _ | x
    · rfl
    · exact hmem x (List.mem_of_getElem? hi)
  · rw [List.getD_append_right _ _ _ _ (by simp [hlen])]
    simp only [List.length_append, hlen]
    have : 13 + k.val - (9 + 4) < 4 := by omega
    interval_cases hk : 13 + k.val - (9 + 4) <;> rfl
  · show KeccakWrites _ (keccakF1600 (stateOfCells (cells13 (cells ++ [0, 0, 0, 0] ++ [0, 0, 0, 0])) false)) _
    rw [e]
    rw [keccak256_one _ hd, ← hblk, show (136 : ℕ) = rate from rfl, xorRate_take, digestHalves_digestOf] at h
    exact (keccakWrites_two rfl rfl).mpr (Prod.mk.inj h)

theorem shR_bytes : cellBytes (shRndE σ 0) ++ leBytes (leNat ((shR σ).drop 16)) 4 = shR σ := by
  have h1 : cellBytes (shRndE σ 0) = (shR σ).take 16 := by
    show cellBytes (Prover.cellOfBytes ((shR σ).take 16)) = _
    rw [sph_cellBytes_cellOfBytes (by simp [length_shR])]
    exact List.take_of_length_le (by simp [length_shR])
  have h2 : leBytes (leNat ((shR σ).drop 16)) 4 = (shR σ).drop 16 := by
    have := leBytes_leNat ((shR σ).drop 16)
    rwa [show ((shR σ).drop 16).length = 4 by simp [length_shR]] at this
  rw [h1, h2, List.take_append_drop]

/-- **`H_msg`'s row holds.** -/
theorem spDigCmd_holds : Cmd.Sat rd (sphHonest pk m σ rd bb p) spDigCmd := by
  set ρ := sphHonest pk m σ rd bb p with hρ
  have hw := shHint_words (pk := pk) (m := m) (σ := σ)
  have ho := shHint_ok (pk := pk) (m := m)
  have hrn := shR_drop_lt (σ := σ)
  obtain ⟨g1, g2, g3, g5, g6, g7⟩ := hw.gdg_eq ho hrn (f := shdF) (T := 1)
  have hins : List.map (Tm.eval ρ) ([sv (SphName.rnd 0), spDg1, spDg2, spDg3, cn spFrame, spDg5, spDg6, spDg7,
      kClose] ++ zeroRun ++ [kn 0, kn 0, kn 0, kn 0]) =
      [ρ (.rnd 0), cellOf (leNat ((shR σ).drop 16) + 2 ^ 32 * (shHint pk m).p 0)
          ((shHint pk m).p 1 + 2 ^ 32 * (shHint pk m).p 2),
        cellOf ((shHint pk m).p 3 + 2 ^ 32 * (shHint pk m).p 4) (shHint pk m).l0,
        cellOf (shHint pk m).l1 ((shHint pk m).rt + 2 ^ 32 * shdF), wordN spFrame,
        cellOf ((shHint pk m).m 0) ((shHint pk m).m 1), cellOf ((shHint pk m).m 2) ((shHint pk m).m 3),
        cellOf ((shHint pk m).m 4) 1, word (2 ^ 63) 0] ++ [0, 0, 0, 0] ++ [0, 0, 0, 0] := by
    have := shd_dig_ins ρ
    have e1 : (fun k => ρ (.h k)) = shHintE pk m := rfl
    have e2 : ρ (.rnd 1) = shRndE σ 1 := rfl
    rw [e1, e2, g1, g2, g3, g5, g6, g7] at this
    rw [← this]
    rfl
  refine ⟨by simp [zeroRun], by simp [keccakOutCount, KeccakFlagBits.written], ?_⟩
  show KeccakHolds _ (List.map (Tm.eval ρ) _) _
  rw [hins]
  have hR := shR_bytes (σ := σ)
  have hblk := shd_digest_block ho hrn (ρ (.rnd 0))
  have hr0 : ρ (.rnd 0) = shRndE σ 0 := rfl
  rw [hr0, hR, shHint_pBytes, shHint_rootBytes, shHint_msgBytes] at hblk
  refine spFreshRow_mpr (by rfl) ?_ (data := shInput pk m σ) ?_ hblk rfl
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp [shInput, Sphincs.messageDigestInput, length_shR, length_shP, length_shRoot, length_shMsg,
      Sphincs.messageFrame, Sphincs.contextString]

end P

end
end LeanVM.Guest.B1.Sig
