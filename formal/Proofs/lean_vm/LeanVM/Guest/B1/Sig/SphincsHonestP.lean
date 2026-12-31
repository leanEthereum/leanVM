/-
  LeanVM.Guest.B1.Sig.SphincsHonestP

  `verify_lean_sphincs`'s prologue at the honest words: the hinted words, the range rows, the
  ranges, the claim's stores.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestVerify
public import LeanVM.Guest.B1.Sig.ClaimHint
public import LeanVM.Guest.B1.Sig.SphincsDigest
public import LeanVM.Guest.B1.Sig.SphincsHonest
public import LeanVM.Guest.B1.Sig.SphincsHonestFors
public import LeanVM.Guest.B1.Sig.DigestRow
public import LeanVM.Guest.B1.Sig.SphincsHonestHyper
public import LeanVM.Guest.B1.Sig.IfaceBase
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

/-!
# The prologue, honestly

The hinted words are in `K` (`spInK_holds`), the two range rows hold (`spRangeRows_holds`), the window, junk and FORS range checks hold on a memory holding its
first `256` words (`spWinRanges_holds`, `spJunkRanges_holds`), and the claim's stores hold when the
words at the pointer are the claim's cells (`spStores_holds`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol.KeccakHash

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

theorem shIsInK_word (n : ℕ) : IsInK (word n 0) := ofK_isInK (K.ofBits n)

theorem isInK_getD' {l : List E} (h : ∀ x ∈ l, IsInK x) (i : ℕ) : IsInK (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD]
  rcases hi : l[i]? with _ | x
  · exact (isInK_iff _).mpr ⟨0, ofK_zero.symm⟩
  · exact h x (List.mem_of_getElem? hi)

/-! ## The hint's words -/

theorem shH_inK (k : ℕ) : IsInK (shHintE pk m k) := by
  rw [shHintE_get]
  refine isInK_getD' ?_ k
  simp only [hintList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨shIsInK_word _, shIsInK_word _, shIsInK_word _, shIsInK_word _, shIsInK_word _, shIsInK_word _,
    shIsInK_word _, shIsInK_word _, shIsInK_word _, shIsInK_word _, shIsInK_word _, shIsInK_word _, shIsInK_word _⟩

theorem shH_word {i : ℕ} (hi : i < 5) : ∃ n < 2 ^ 32, shHintE pk m i = word n 0 :=
  ⟨_, (shHint_ok (pk := pk) (m := m)).p i hi, (shHint_words (σ := sig0)).p i hi⟩

/-- A hinted word of at most four bytes is the word of a number below `2^32`. -/
theorem lowBytes_word32 {b : List UInt8} (hb : b.length ≤ 4) : ∃ n < 2 ^ 32, Prover.lowBytesWord b = word n 0 := by
  refine ⟨leNat b, ?_, by rw [sph_lowBytesWord_eq, List.take_of_length_le (by omega)]⟩
  calc leNat b < 256 ^ b.length := leNat_lt b
    _ ≤ 256 ^ 4 := Nat.pow_le_pow_right (by norm_num) hb
    _ = 2 ^ 32 := by norm_num

theorem shJunk0_word : ∃ n < 2 ^ 32, shJunk pk m σ 0 = word n 0 := lowBytes_word32 (by simp)

theorem shCtr_word (l : ℕ) : ∃ n < 2 ^ 32, shCtrE σ l = word n 0 := lowBytes_word32 (by simp)

theorem shRnd1_word : ∃ n < 2 ^ 32, shRndE σ 1 = word n 0 :=
  ⟨_, shR_drop_lt, shRndE_one⟩

/-! ## The hinted words are in `K` -/

/-- A word of a number is in `K`. -/
theorem inK_of_word {x : E} (h : ∃ n < 2 ^ 32, x = word n 0) : IsInK x := by
  obtain ⟨n, -, rfl⟩ := h
  exact shIsInK_word n

theorem spInK_holds : Cmd.SatList rd (sphHonest pk m σ rd bb p) spInK := by
  simp only [spInK, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨fun k _ _ => ?_, ?_⟩
  · simp only [Cmd.SatList, Cmd.Sat, and_true]
    exact ⟨shH_inK _, shH_inK _⟩
  · simp only [Cmd.SatList, Cmd.Sat, and_true]
    exact ⟨⟨shH_inK _, inK_of_word shRnd1_word⟩, ⟨inK_of_word shJunk0_word, inK_of_word (shCtr_word 0)⟩,
      inK_of_word (shCtr_word 1), inK_of_word (shCtr_word 2)⟩

/-! ## The range rows -/

/-- **The range rows hold.** -/
theorem spRangeRows_holds : Cmd.SatList rd (sphHonest pk m σ rd bb p) spRangeRows := by
  refine ⟨rangeRow_complete (by simp) ?_ rfl, rangeRow_complete (by simp) ?_ rfl, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨shH_word (by norm_num), shH_word (by norm_num), shH_word (by norm_num), shH_word (by norm_num),
      shH_word (by norm_num), shRnd1_word⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨shJunk0_word, shCtr_word 0, shCtr_word 1, shCtr_word 2⟩

/-! ## The digest's block -/

/-- The frame's first four bytes, as the number whose `x^32` multiple the guest's constant is. -/
abbrev shdF : ℕ := spFrame0 / 2 ^ 32

theorem shd_frame0_word : wordN spFrame0 = word (2 ^ 32 * shdF) 0 := by decide +kernel

/-- **The frame's bytes**: the first four, then the frame cell's sixteen. -/
theorem shd_frame_bytes : leBytes shdF 4 ++ cellBytes (wordN spFrame) = (HashSig.frame Sphincs.contextString) := by
  decide +kernel

/-- **The digest's padded block**: the cells `dg[0..9]` the hint builds, with `R`'s first sixteen
bytes `d0` and its last four's number `rn`, hold the padded block of `R ‖ P ‖ root ‖ M'`. -/
theorem shd_digest_block {h : Hint} (ho : h.Ok) {rn : ℕ} (hrn : rn < 2 ^ 32) (d0 : E) :
    (cellsBytes [d0, cellOf (rn + 2 ^ 32 * h.p 0) (h.p 1 + 2 ^ 32 * h.p 2),
      cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0, cellOf h.l1 (h.rt + 2 ^ 32 * shdF), wordN spFrame,
      cellOf (h.m 0) (h.m 1), cellOf (h.m 2) (h.m 3), cellOf (h.m 4) 1, word (2 ^ 63) 0]).take 136 =
    padBlock (Sphincs.OverPermutation.messageDigestInput (cellBytes d0 ++ leBytes rn 4) h.pBytes h.rootBytes h.msgBytes) := by
  have e8 := digestCells_bytes ho d0 (wordN spFrame) hrn (f := shdF) (T := 1) (by decide +kernel)
    (by norm_num)
  have hc : [d0, cellOf (rn + 2 ^ 32 * h.p 0) (h.p 1 + 2 ^ 32 * h.p 2),
      cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0, cellOf h.l1 (h.rt + 2 ^ 32 * shdF), wordN spFrame,
      cellOf (h.m 0) (h.m 1), cellOf (h.m 2) (h.m 3), cellOf (h.m 4) 1, word (2 ^ 63) 0] =
      [d0, cellOf (rn + 2 ^ 32 * h.p 0) (h.p 1 + 2 ^ 32 * h.p 2),
      cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0, cellOf h.l1 (h.rt + 2 ^ 32 * shdF), wordN spFrame,
      cellOf (h.m 0) (h.m 1), cellOf (h.m 2) (h.m 3), cellOf (h.m 4) 1] ++ [word (2 ^ 63) 0] := rfl
  have hD : Sphincs.OverPermutation.messageDigestInput (cellBytes d0 ++ leBytes rn 4) h.pBytes h.rootBytes h.msgBytes =
      cellBytes d0 ++ (leBytes rn 4 ++ h.pBytes ++ h.rootBytes ++ leBytes shdF 4 ++
        cellBytes (wordN spFrame) ++ h.msgBytes) := by
    simp only [Sphincs.OverPermutation.messageDigestInput, ← shd_frame_bytes, List.append_assoc]
  have htail : leBytes 1 8 ++ cellBytes (word (2 ^ 63) 0) =
      [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  have hl : (Sphincs.OverPermutation.messageDigestInput (cellBytes d0 ++ leBytes rn 4) h.pBytes h.rootBytes
      h.msgBytes).length = 120 := by
    rw [hD]
    simp [length_pBytes, length_rootBytes, length_msgBytes, cellBytes, K.toBytes, wordBytes_eq]
  have hfull : cellsBytes [d0, cellOf (rn + 2 ^ 32 * h.p 0) (h.p 1 + 2 ^ 32 * h.p 2),
      cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0, cellOf h.l1 (h.rt + 2 ^ 32 * shdF), wordN spFrame,
      cellOf (h.m 0) (h.m 1), cellOf (h.m 2) (h.m 3), cellOf (h.m 4) 1, word (2 ^ 63) 0] =
      Sphincs.OverPermutation.messageDigestInput (cellBytes d0 ++ leBytes rn 4) h.pBytes h.rootBytes h.msgBytes ++
        [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0] := by
    rw [hc, cellsBytes_append, e8, hD, ← htail]
    simp [cellsBytes, List.append_assoc]
  rw [hfull]
  generalize Sphincs.OverPermutation.messageDigestInput (cellBytes d0 ++ leBytes rn 4) h.pBytes h.rootBytes h.msgBytes = Dt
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
        spDg6.eval ρ, spDg7.eval ρ, (kClose : Tm SphName).eval ρ] ++ [0, 0, 0, 0]) =
    [ρ (.rnd 0), gdg1 (fun k => ρ (.h k)) (ρ (.rnd 1)), gdg2 (fun k => ρ (.h k)),
      gdg3 (fun k => ρ (.h k)) (word (2 ^ 32 * shdF) 0), wordN spFrame, gdg5 (fun k => ρ (.h k)),
      gdg6 (fun k => ρ (.h k)), gdg7 (fun k => ρ (.h k)) (word 1 0), word (2 ^ 63) 0] ++ [0, 0, 0, 0] := by
  rw [← shd_frame0_word]
  simp only [spDg1, spDg2, spDg3, spDg5, spDg6, spDg7, gdg1, gdg2, gdg3, gdg5, gdg6, gdg7, gq, spQ, spH, sv, Tm.eval]
  simp only [show (yT : Tm SphName) = .const y from rfl, Tm.eval, show (word 1 0 : E) = 1 from rfl, mul_one]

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
  exact cellsOfBytes_cellsBytes _ fun c hc => by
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
      kClose] ++ zeroRun) =
      [ρ (.rnd 0), cellOf (leNat ((shR σ).drop 16) + 2 ^ 32 * (shHint pk m).p 0)
          ((shHint pk m).p 1 + 2 ^ 32 * (shHint pk m).p 2),
        cellOf ((shHint pk m).p 3 + 2 ^ 32 * (shHint pk m).p 4) (shHint pk m).l0,
        cellOf (shHint pk m).l1 ((shHint pk m).rt + 2 ^ 32 * shdF), wordN spFrame,
        cellOf ((shHint pk m).m 0) ((shHint pk m).m 1), cellOf ((shHint pk m).m 2) ((shHint pk m).m 3),
        cellOf ((shHint pk m).m 4) 1, word (2 ^ 63) 0] ++ [0, 0, 0, 0] := by
    have := shd_dig_ins ρ
    have e1 : (fun k => ρ (.h k)) = shHintE pk m := rfl
    have e2 : ρ (.rnd 1) = shRndE σ 1 := rfl
    rw [e1, e2, g1, g2, g3, g5, g6, g7] at this
    rw [← this]
    rfl
  refine ⟨rfl, rfl, ?_⟩
  show KeccakHolds _ (List.map (Tm.eval ρ) _) _
  rw [hins]
  have hR := shR_bytes (σ := σ)
  have hblk := shd_digest_block ho hrn (ρ (.rnd 0))
  have hr0 : ρ (.rnd 0) = shRndE σ 0 := rfl
  rw [hr0, hR, shHint_pBytes, shHint_rootBytes, shHint_msgBytes] at hblk
  refine (evenRow_iff rfl).mpr ⟨⟨?_, rfl⟩, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have hd : (shInput pk m σ).length < 136 := by
      simp [shInput, Sphincs.OverPermutation.messageDigestInput, length_shR, length_shP, length_shRoot, length_shMsg,
        HashSig.frame, Sphincs.contextString]
    have h : ([ρ (.d 0), ρ (.d 1)] : List E) = [(digestHalves (keccak256 (shInput pk m σ))).1,
      (digestHalves (keccak256 (shInput pk m σ))).2] := rfl
    rw [keccak256_one _ hd, digestHalves_digestOf] at h
    rw [← xorRate_take, show rate = 136 from rfl, hblk]
    exact (keccakWrites_two rfl).mpr (by simpa using h)

end P

end
end LeanVM.Guest.B1.Sig
