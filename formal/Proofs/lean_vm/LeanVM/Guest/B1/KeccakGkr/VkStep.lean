/-
  LeanVM.Guest.B1.KeccakGkr.VkStep

  A step of `verify_keccak`: the claim's segment weights, its `ι` term, the layer.
-/

module

import LeanVM.Core.StmtsAppend
public import LeanVM.Guest.B1.KeccakGkr.VkT
public import LeanVM.Guest.B1.KeccakGkr.Interface
import LeanVM.Guest.B1.KeccakGkr.FormT
import LeanVM.Guest.B1.KeccakGkr.VkSpec
import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Guest.B1.KeccakGkr.VkFirst
import LeanVM.Protocol.Keccak.Multilinear
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_keccak"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-! ## The tables -/

/-- The round constant bits of a step's segment are the positions `2^i - 1` of `iotaIdx`. -/
theorem iota_bits : ∀ s < 12, ∀ m < 2,
    (List.range 64).filter (fun z ↦ (keccakRC.getD (12 * (m + 1) - s - 1) 0).toNat.testBit z) =
      (iotaIdx s m).map (fun i ↦ 2 ^ i - 1) := by decide +kernel

theorem iotaIdx_ne : ∀ s < 12, ∀ m < 2, iotaIdx s m ≠ [] := by decide +kernel

theorem iotaIdx_sub : ∀ s < 12, ∀ m < 2, ∀ i ∈ iotaIdx s m, i ∈ iotaUsed s ∧ i < 7 := by
  decide +kernel

/-- The word of `g^22`, a claim record's size (`KC_SIZE`). -/
theorem word_g22 : word 4194304 0 = gen ^ 22 := by
  rw [show (4194304 : ℕ) = 2 ^ 22 from rfl]; exact word_two_pow (by decide)

/-! ## Chains of additions -/

theorem addChainT_holds {vs : List ℕ} (hne : vs ≠ []) {b : ℕ} {next : Prop}
    {kret : List E → Prop} (h : Stmt.HoldsList C rd σ (addChainT vs b) next kret) :
    σ (.n (addChainV vs b)) = (vs.map fun v ↦ σ (.n v)).sum ∧ next := by
  rw [addChainT, holdsList_map_atoms] at h
  obtain ⟨hall, hn⟩ := h
  refine ⟨?_, hn⟩
  have step : ∀ k, k + 1 < vs.length →
      σ (.n (b + k)) = ((vs.take (k + 2)).map fun v ↦ σ (.n v)).sum := by
    intro k
    induction k with
    | zero =>
      intro hk
      have := hall 0 (by omega)
      simp only [Atom.Holds, ↓reduceIte, Nat.add_zero] at this
      rw [Nat.add_zero, this]
      rcases vs with _ | ⟨a, _ | ⟨b', rest⟩⟩
      · simp at hk
      · simp at hk
      · simp
    | succ k ih =>
      intro hk
      have := hall (k + 1) (by omega)
      simp only [Atom.Holds, show k + 1 ≠ 0 by omega, ↓reduceIte,
        show b + (k + 1) - 1 = b + k by omega] at this
      rw [show b + (k + 1) = b + (k + 1) from rfl, this, ih (by omega),
        List.take_add_one (i := k + 2), List.map_append, List.sum_append]
      simp [List.getElem?_eq_getElem (show k + 2 < vs.length by omega),
        List.getD_eq_getElem?_getD]
  rcases vs with _ | ⟨a, rest⟩
  · exact absurd rfl hne
  · rcases rest with _ | ⟨a', rest'⟩
    · simp [addChainV]
    · have := step (rest'.length) (by simp)
      rw [show (a :: a' :: rest').take (rest'.length + 2) = a :: a' :: rest' by simp] at this
      simp only [addChainV, List.length_cons, show ¬ (rest'.length + 1 + 1 ≤ 1) by omega,
        ↓reduceIte, show b + (rest'.length + 1 + 1) - 2 = b + rest'.length by omega]
      exact this

/-! ## The `ι` term from the flips -/

/-- **The `ι` term**: per segment the flips of its bits summed, times the segment's
weight (the values `w0`, `w1`). -/
theorem iotaSegT_holds {s b c w0 w1 : ℕ} (hs : s < 12) {F : ℕ → E} {g0 g1 : E}
    (hF : ∀ i ∈ iotaUsed s, σ (.n (flipOf s b i)) = F i)
    (hg0 : σ (.n w0) = g0) (hg1 : σ (.n w1) = g1) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (iotaSegT s b c w0 w1) next kret) :
    σ (.n (iotaSegEnd s c - 1)) = g0 * ((iotaIdx s 0).map F).sum +
      g1 * ((iotaIdx s 1).map F).sum ∧ next := by
  have hne0 := iotaIdx_ne s hs 0 (by omega)
  have hne1 := iotaIdx_ne s hs 1 (by omega)
  have hsum : ∀ m < 2, (((iotaIdx s m).map (flipOf s b)).map fun v ↦ σ (.n v)).sum =
      ((iotaIdx s m).map F).sum := by
    intro m hm
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    exact hF i (iotaIdx_sub s hs m hm i hi).1
  simp only [iotaSegT, holdsList_append] at h
  obtain ⟨a0, h⟩ := addChainT_holds (by simpa using hne0) h
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨m0, h⟩ := h
  obtain ⟨a1, h⟩ := addChainT_holds (by simpa using hne1) h
  obtain ⟨m1, e, hn⟩ := h
  refine ⟨?_, hn⟩
  simp only [List.length_map] at m0 m1 e a0 a1
  rw [show iotaSegEnd s c - 1 = c + (iotaIdx s 0).length + (iotaIdx s 1).length
    by simp only [iotaSegEnd]; omega, e, m0, m1, hg0, hg1, a0, a1, hsum 0 (by omega),
    hsum 1 (by omega)]

/-! ## The `ι` term as the specification writes it -/

theorem filterMap_ite_eq {p : ℕ → Bool} (f : ℕ → E) (l : List ℕ) :
    l.filterMap (fun z ↦ if p z = true then some (f z) else none) = (l.filter p).map f := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

/-- **`keccakIota`** through the bit positions `2^i - 1` of the round constants. -/
theorem keccakIota_eq {τ s : ℕ} (hs : s < 12) (hτ : 4 ≤ τ) {c : KeccakClaim}
    (hpt : c.point.length = τ - 3) :
    keccakIota τ s c = (eqKernel [c.point.getD (τ - 4) 0]).getD 0 0 *
        ((iotaIdx s 0).map fun i ↦ c.weights.getD (2 ^ i - 1) 0).sum +
      (eqKernel [c.point.getD (τ - 4) 0]).getD 1 0 *
        ((iotaIdx s 1).map fun i ↦ c.weights.getD (2 ^ i - 1) 0).sum := by
  have hd : c.point.drop (τ - 4) = [c.point.getD (τ - 4) 0] := by
    rw [List.drop_eq_getElem_cons (by omega), List.getD_eq_getElem _ _ (by omega)]
    simp [show τ - 4 + 1 = c.point.length by omega]
  have hm : ∀ m < 2, sumE ((List.range 64).filterMap fun z ↦
      if (keccakRC.getD (keccakDepth * (m + 1) - s - 1) 0).toNat.testBit z then
        some (c.weights.getD z 0) else none) =
      ((iotaIdx s m).map fun i ↦ c.weights.getD (2 ^ i - 1) 0).sum := by
    intro m hm
    rw [filterMap_ite_eq, show keccakDepth = 12 from rfl, iota_bits s hs m hm, List.map_map,
      vk_sumE_eq_sum]
    rfl
  simp only [keccakIota, keccakSegments_eq, hd]
  rw [vk_sumE_eq_sum, listSum_range, Finset.sum_range_succ,
    Finset.sum_range_one]
  rw [hm 0 (by omega), hm 1 (by omega)]

/-! ## The flips -/

/-- A scaled weight's value. -/
theorem scaleT_holds {w sc b : ℕ} {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (scaleT w sc b).1 next kret) :
    σ (.n (scaleT w sc b).2.2) = σ (.n w) * word sc 0 ∧ next := by
  by_cases hsc : sc = 1
  · simp only [scaleT, hsc, ↓reduceIte, Stmt.HoldsList] at h ⊢
    exact ⟨by rw [word_one, mul_one], h⟩
  · simp only [scaleT, hsc, ↓reduceIte, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h ⊢
    obtain ⟨e0, e1, hn⟩ := h
    exact ⟨by rw [e1, e0], hn⟩

theorem flip0Sum_noRet : ∀ (ks : List ℕ) (b acc : ℕ), Stmt.noRetList (flip0Sum ks b acc).1 = true
  | [], _, _ => rfl
  | k :: ks, b, acc => by
    simp only [flip0Sum, List.cons_append, Stmt.noRetList, Core.noRetList_append, flip0Sum_noRet ks, scaleT]
    split <;> rfl

theorem flip0T_noRet (i b : ℕ) : Stmt.noRetList (flip0T i b) = true := by
  rw [flip0T, Core.noRetList_append, Core.noRetList_append, flip0Sum_noRet]
  rfl

/-- The size of the windows' statements does not depend on where they start. -/
theorem flip0Sum_next : ∀ (ks : List ℕ) (b b' acc acc' : ℕ),
    (flip0Sum ks b acc).2.1 + b' = (flip0Sum ks b' acc').2.1 + b
  | [], b, b', _, _ => Nat.add_comm _ _
  | k :: ks, b, b', acc, acc' => by
    have hs : (scaleT b (owinScale.getD k 0) (b + 1)).2.1 + b' =
        (scaleT b' (owinScale.getD k 0) (b' + 1)).2.1 + b := by
      unfold scaleT; split <;> simp only <;> omega
    have := flip0Sum_next ks ((scaleT b (owinScale.getD k 0) (b + 1)).2.1 + 1)
      ((scaleT b' (owinScale.getD k 0) (b' + 1)).2.1 + 1) (scaleT b (owinScale.getD k 0) (b + 1)).2.1
      (scaleT b' (owinScale.getD k 0) (b' + 1)).2.1
    simp only [flip0Sum]
    omega

theorem flipsT_noRet (s b : ℕ) (j : ℕ) :
    Stmt.noRetList (flipT s ((iotaUsed s).getD j 0) (flipB s b j)) = true := by
  unfold flipT
  split
  · exact flip0T_noRet _ _
  · rfl

theorem flipOf_mem {s b i : ℕ} (hi : i ∈ iotaUsed s) :
    flipOf s b i = flipV s b ((iotaUsed s).idxOf i) ∧ (iotaUsed s).idxOf i < (iotaUsed s).length ∧
      (iotaUsed s).getD ((iotaUsed s).idxOf i) 0 = i := by
  refine ⟨rfl, List.idxOf_lt_length_of_mem hi, ?_⟩
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hi), List.getElem_idxOf]

theorem iotaUsed_lt {s i : ℕ} (hi : i ∈ iotaUsed s) : i < 7 :=
  List.mem_range.1 (List.mem_filter.1 hi).1

/-- The windows' words are output words. -/
theorem owinWord_lt : ∀ k < owinWord.length, owinWord.getD k 0 < keccakOutputWords := by
  decide +kernel

theorem owinsAt_lt {z k : ℕ} (hk : k ∈ owinsAt z) : k < owinWord.length :=
  List.mem_range.1 (List.mem_filter.1 hk).1

/-- **The windows' sum**, from the word weights `cs` at `weights` (`4`). -/
theorem flip0Sum_holds {cs : List E} (hcsL : cs.length = keccakOutputWords) (hcs : ReadsAt rd (σ (.n v% "weights")) cs)
    :
    ∀ (ks : List ℕ) (b acc : ℕ) {next : Prop} {kret : List E → Prop}, (∀ k ∈ ks, k < owinWord.length) →
      Stmt.HoldsList C rd σ (flip0Sum ks b acc).1 next kret →
      σ (.n (flip0Sum ks b acc).2.2) = σ (.n acc) +
          (ks.map fun k ↦ cs.getD (owinWord.getD k 0) 0 * word (owinScale.getD k 0) 0).sum ∧ next
  | [], _, _, _, _, _, h => ⟨by simp [flip0Sum], h⟩
  | k :: ks, b, acc, next, kret, hk, h => by
    have hw := owinWord_lt k (hk k List.mem_cons_self)
    simp only [flip0Sum, List.cons_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
    obtain ⟨lw, h⟩ := h
    rw [holdsList_append] at h
    obtain ⟨es, h⟩ := scaleT_holds h
    simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
    obtain ⟨ea, h⟩ := h
    obtain ⟨e, hn⟩ := flip0Sum_holds hcsL hcs ks _ _ (fun k' h' ↦ hk k' (List.mem_cons_of_mem _ h')) h
    have el : σ (.n b) = cs.getD (owinWord.getD k 0) 0 := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact loadHolds_unique lw (hcs _ (by omega))
    refine ⟨?_, hn⟩
    simp only [flip0Sum]
    rw [e, ea, es, el, List.map_cons, List.sum_cons, add_assoc]

/-- **The first claim's flip `i`**: `flip0W cs (2^i - 1)·x^(2^i - 1)`, from the word weights `cs`
at `weights` (`4`). -/
theorem flip0T_holds {i b : ℕ} (hi : i < 7) {cs : List E} (hcsL : cs.length = keccakOutputWords)
    (hcs : ReadsAt rd (σ (.n v% "weights")) cs) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (flip0T i b) next kret) :
    σ (.n (b + flipSz 0 i - 1)) = flip0W cs (2 ^ i - 1) * gen ^ (2 ^ i - 1) ∧ next := by
  rw [flip0T, holdsList_append, holdsList_append] at h
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨l0, h⟩ := h
  obtain ⟨es, ec, em, hn⟩ := flip0Sum_holds hcsL hcs _ _ _ (fun k hk ↦ owinsAt_lt hk) h
  have e0 : σ (.n b) = cs.getD 0 0 := by
    rw [List.getD_eq_getElem _ _ (by rw [hcsL]; decide)]
    exact loadHolds_unique l0 (hcs 0 (by rw [hcsL]; decide))
  have hz : 2 ^ i - 1 < 64 := by
    have : 2 ^ i ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨?_, hn⟩
  have hb := flip0Sum_next (owinsAt (2 ^ i - 1)) (b + 1) 1 b 0
  rw [show b + flipSz 0 i - 1 = (flip0Sum (owinsAt (2 ^ i - 1)) (b + 1) b).2.1 + 1 by
    simp only [flipSz, ↓reduceIte]; omega, em, ec, es, e0, word_two_pow hz]
  rfl

/-- **The first claim's flips.** -/
theorem flipsT_holds0 {b : ℕ} {cs : List E} (hcsL : cs.length = keccakOutputWords)
    (hcs : ReadsAt rd (σ (.n v% "weights")) cs) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (flipsT 0 b) next kret) :
    (∀ i ∈ iotaUsed 0, σ (.n (flipOf 0 b i)) = flip0W cs (2 ^ i - 1) * gen ^ (2 ^ i - 1)) ∧
      next := by
  rw [flipsT, holdsList_range_flatten _ _ (flipsT_noRet 0 b)] at h
  obtain ⟨hall, hn⟩ := h
  refine ⟨fun i hi ↦ ?_, hn⟩
  obtain ⟨e, hj, hgi⟩ := flipOf_mem (b := b) hi
  have hb := hall _ hj
  simp only [flipT, ↓reduceIte, hgi] at hb
  rw [e, flipV, hgi]
  exact (flip0T_holds (iotaUsed_lt hi) hcsL hcs hb).1

/-- **A later claim's flips**: its weights at `2^i - 1`, read from its record's
`KC_FLIPS` table. -/
theorem flipsT_holdsL {s b : ℕ} (hs : s ≠ 0) {fl : E} {ws : List E}
    (hfl : LoadHolds rd (σ (.n v% "claims")) (22 * s + 5) fl) (hws : ReadsAt rd fl (flipsOf ws))
    {next : Prop} {kret : List E → Prop} (h : Stmt.HoldsList C rd σ (flipsT s b) next kret) :
    (∀ i ∈ iotaUsed s, σ (.n (flipOf s b i)) = ws.getD (2 ^ i - 1) 0) ∧ next := by
  rw [flipsT, holdsList_range_flatten _ _ (flipsT_noRet s b)] at h
  obtain ⟨hall, hn⟩ := h
  refine ⟨fun i hi ↦ ?_, hn⟩
  obtain ⟨e, hj, hgi⟩ := flipOf_mem (b := b) hi
  have hb := hall _ hj
  simp only [flipT, hs, ↓reduceIte, Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true, hgi] at hb
  obtain ⟨l1, l2⟩ := hb
  rw [loadHolds_unique l1 hfl] at l2
  have hi7 := iotaUsed_lt hi
  have := hws i (by simp [flipsOf]; omega)
  simp only [flipsOf, List.getElem_map, List.getElem_range] at this
  rw [e, flipV, hgi, show flipSz s i = 2 by simp [flipSz, hs], show flipB s b ((iotaUsed s).idxOf i) + 2 - 1 =
    flipB s b ((iotaUsed s).idxOf i) + 1 by omega]
  exact loadHolds_unique l2 this

/-! ## A later step -/

theorem claimRec_loads {P : ℕ} {k : ℕ} {v : E} (h : LoadHolds rd (σ (.n v% "claims") * gen ^ (22 * k)) P v) :
    LoadHolds rd (σ (.n v% "claims")) (22 * k + P) v := (loadHolds_mul_gen_pow rd _ _ _ _).1 h

/-- The step's segment weights (`eqtree_frame` of one coordinate): the claim's last
coordinate `r` read through `pt·pack_g`, `1 + r` and `r` at `b + 4`, `b + 5`. -/
theorem stepSeg_holds {b off : ℕ} {pp : E} {pt : List E} {τ : ℕ} (hτ : 4 ≤ τ)
    (hptL : pt.length = τ - 3) (hpt : ReadsAt rd pp pt) (h12 : σ (.n v% "pack_g") = gen ^ (τ - 4))
    (hpp : LoadHolds rd (σ (.n v% "claims")) off pp) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ ([.atom (.load (.n b) (.n v% "claims") off),
      .atom (.mul (.n (b + 1)) (.n b) (.n v% "pack_g"))] ⧺ eqfLevel0T (.n (b + 1)) 0 (b + 2)) next kret) :
    (σ (.n (b + 4)) = (eqKernel [pt.getD (τ - 4) 0]).getD 0 0 ∧
      σ (.n (b + 5)) = (eqKernel [pt.getD (τ - 4) 0]).getD 1 0) ∧ next := by
  rw [holdsList_append] at h
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨lcp, ecp, h⟩ := h
  obtain ⟨⟨lr, hseg⟩, hn⟩ := eqfLevel0T_holds h
  rw [ecp, loadHolds_unique lcp hpp, h12, loadHolds_mul_gen_pow, Nat.add_zero] at lr
  have hr : σ (.n (b + 2)) = pt.getD (τ - 4) 0 := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact loadHolds_unique lr (hpt _ (by omega))
  refine ⟨⟨?_, ?_⟩, hn⟩
  · have := hseg 0 (by norm_num)
    rw [hr] at this
    rw [eqKernel_getD]
    simpa using this
  · have := hseg 1 (by norm_num)
    rw [hr] at this
    rw [eqKernel_getD]
    simpa using this

/-- **Step `s ≥ 1`**: the claim at `claims·g^(22 s)` (`cb·g^22`), its `ι` term, and
`keccak_layer` on it from the pointer `tok` naming `S`, writing the next claim at
`claims·g^(22 (s + 1))` (`pn·g^22`, the value `stepEnd s b - 3`); the returned pointer and cursor
are the last two values. -/
theorem stepT_holdsL {s b : ℕ} (hs1 : 1 ≤ s)
    (hs : s < 12) {tok cur cb pn : ℕ} {S : KeccakState} (ht : PtrOf rd (σ (.n tok)) S)
    {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28) (h12 : σ (.n v% "pack_g") = gen ^ (τ - 4))
    (h28 : σ (.n v% "step_g@2") = gen ^ ((τ - 3) / krStep)) (h42 : σ (.n v% "rem_g@3") = gen ^ ((τ - 3) % krStep))
    (hcb : σ (.n cb) = σ (.n v% "claims") * gen ^ (22 * (s - 1)))
    (hpn : σ (.n pn) = σ (.n v% "claims") * gen ^ (22 * s)) {c : KeccakClaim}
    (hcr : ClaimRec rd ((0 : ℕ) = 1) (σ (.n v% "claims") * gen ^ (22 * s)) c (τ - 3))
    (hK : keccak_layer_Spec rd)
    {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList (coreProgram.Rel rd) rd σ (stepT s b tok cur cb pn) next kret) :
    ∃ (xs : List E) (c' : KeccakClaim) (S' : KeccakState), ReadsAt rd (σ (.n cur)) xs ∧
      RunsTo (verifyKeccakLayer τ s c) ⟨S, []⟩ xs c' ⟨S', []⟩ ∧
      PtrOf rd (σ (.n (stepEnd s b - 2))) S' ∧
      ClaimRec rd ((0 : ℕ) = 1) (σ (.n v% "claims") * gen ^ (22 * (s + 1))) c' (τ - 3) ∧
      σ (.n (stepEnd s b - 3)) = σ (.n v% "claims") * gen ^ (22 * (s + 1)) ∧
      σ (.n (stepEnd s b - 1)) = σ (.n cur) * gen ^ xs.length ∧ next := by
  have hs0 : s ≠ 0 := by omega
  have hcr0 := hcr
  obtain ⟨hmuL, hptL, hval, hkap, hmus, ⟨pp, hpp, hpt⟩, lp, lanes, hlp, hlanes, hlen, hrest⟩ := hcr
  obtain ⟨lc, fl, loc, hlc, hlocL, hloc, hfl, hflips, hw⟩ := hrest
  simp only [stepT] at h
  rw [holdsList_append, holdsList_append, holdsList_append] at h
  -- the segment weights
  obtain ⟨⟨hg0, hg1⟩, h⟩ := stepSeg_holds (by omega) hptL hpt h12 (claimRec_loads hpp) h
  -- the flips
  obtain ⟨hfls, h⟩ := flipsT_holdsL hs0 (claimRec_loads hfl) hflips h
  -- the ι term
  obtain ⟨hio, h⟩ := iotaSegT_holds (F := fun i ↦ c.weights.getD (2 ^ i - 1) 0) hs hfls hg0 hg1 h
  rw [← keccakIota_eq hs (by omega) hptL] at hio
  -- the call
  set T := iotaSegEnd s (flipsEnd s (b + 6)) with hT
  simp only [stepTailT, hs0, ↓reduceIte, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨z0, z1, e2, e3, e4, e5, e6, e7, hc, hn⟩ := h
  have hyg : σ (.n (T + 3)) = gen ^ (τ - 3) := by
    rw [e3, h12, e2, word_gen, ← pow_succ]; congr 1; omega
  have hcl : σ (.n (T + 5)) = σ (.n v% "claims") * gen ^ (22 * s) := by
    rw [e5, e4, word_g22, hcb, mul_assoc, ← pow_add]; congr 2; omega
  have hout : σ (.n (T + 7)) = σ (.n v% "claims") * gen ^ (22 * (s + 1)) := by
    rw [e7, e6, word_g22, hpn, mul_assoc, ← pow_add, Nat.mul_succ]
  have hm := hK 0 (by norm_num) _ _ hc
  simp only [List.map_cons, List.map_nil, z0, z1, word_zero, hyg, h28, h42, hcl, hout, hio] at hm
  simp only [MeaningKeccakLayer] at hm
  obtain ⟨xs, c', S', t', hxs, hrun, htok, hcr', hrets⟩ := hm S ht (τ - 3) s c 0
    (by omega) (by omega) rfl rfl rfl hcr0 (fun h ↦ absurd h (by decide)) rfl
  rw [show τ - 3 + 3 = τ by omega] at hrun
  have hE : stepEnd s b = T + 10 := by simp only [stepEnd, ← hT]
  simp only [List.cons.injEq, and_true] at hrets
  refine ⟨xs, c', S', hxs, by simpa [plainStart] using hrun, ?_, hcr', ?_, ?_, hn⟩
  · rw [hE, show T + 10 - 2 = T + 8 by omega, hrets.1]; exact htok
  · rw [hE, show T + 10 - 3 = T + 7 by omega]; exact hout
  · rw [hE, show T + 10 - 1 = T + 9 by omega, hrets.2]

/-! ## The first step -/

/-- `fs_pack`'s two cells on its hinted top limb `l` in `K`, as `keccak_layer` takes them. -/
theorem fsPack_pinned {x : V} {b t : ℕ} (h : FsPackOk σ x b t) :
    ∃ l, IsInK l ∧ σ (.n (b + 5)) = σ x + y * y * l ∧ σ (.n (b + 7)) = l + word 0 t := by
  obtain ⟨-, -, hk, h3, h4, h5, h6, h7⟩ := h
  exact ⟨_, hk, by rw [h5, h4, h3, word_y_sq], by rw [h7, h6]⟩

/-- **Step `0`**: the first claim, its `ι` term on the segment's weights `seg_w[0]`, `seg_w[1]`, the address
of the segment's run (`seg_run`, holding `S`) and `keccak_layer` on it with the committed outputs' value
`committed` waiting, writing the next claim at `claims·g^22`. -/
theorem stepT_holds0 {S : KeccakState} (hrun : RunOf σ (vRun v% "seg_run" 13) S) {τ : ℕ} (hτ1 : 9 ≤ τ)
    (hτ2 : τ ≤ 28) (h12 : σ (.n v% "pack_g") = gen ^ (τ - 4))
    (h28 : σ (.n v% "step_g@2") = gen ^ ((τ - 3) / krStep)) (h42 : σ (.n v% "rem_g@3") = gen ^ ((τ - 3) % krStep))
    {c : KeccakClaim} {cs : List E}
    (hcr : ClaimRec rd ((1 : ℕ) = 1) (σ (.n v% "claims")) c (τ - 3))
    (hg0 : σ (.n v% "seg_w[0]") = (eqKernel [c.point.getD (τ - 4) 0]).getD 0 0)
    (hg1 : σ (.n v% "seg_w[1]") = (eqKernel [c.point.getD (τ - 4) 0]).getD 1 0)
    (hcsL : cs.length = keccakOutputWords) (hcs : ReadsAt rd (σ (.n v% "weights")) cs)
    (hw0 : ∀ i < 7, c.weights.getD (2 ^ i - 1) 0 = flip0W cs (2 ^ i - 1) * gen ^ (2 ^ i - 1))
    (hpk : FsPackOk σ (.n v% "committed") v% "committed~0" dsObserve)
    (hK : keccak_layer_Spec rd)
    {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList (coreProgram.Rel rd) rd σ stepT0 next kret) :
    ∃ (xs : List E) (c' : KeccakClaim) (S' : KeccakState), ReadsAt rd (σ (.n v% "cursor@1") * gen) xs ∧
      RunsTo (verifyKeccakLayer τ 0 c) ⟨S, [(σ (.n v% "committed"), dsObserve)]⟩ xs c' ⟨S', []⟩ ∧
      PtrOf rd (σ (.n (step0I + 7))) S' ∧
      ClaimRec rd ((0 : ℕ) = 1) (σ (.n v% "claims") * gen ^ (22 * 1)) c' (τ - 3) ∧
      σ (.n (step0I + 6)) = σ (.n v% "claims") * gen ^ (22 * 1) ∧
      σ (.n (step0I + 8)) = σ (.n v% "cursor@1") * gen * gen ^ xs.length ∧ next := by
  have hcr0 := hcr
  obtain ⟨-, hptL, -⟩ := hcr
  simp only [stepT0] at h
  rw [holdsList_append, holdsList_append, holdsList_append] at h
  obtain ⟨hfl, h⟩ := flipsT_holds0 hcsL hcs h
  obtain ⟨hio, h⟩ := iotaSegT_holds (F := fun i ↦ c.weights.getD (2 ^ i - 1) 0) (by norm_num)
    (fun i hi ↦ by rw [hfl i hi, hw0 _ (iotaUsed_lt hi)]) hg0 hg1 h
  rw [← keccakIota_eq (by norm_num) (by omega) hptL] at hio
  simp only [addrT, stepTailT, ↓reduceIte, Stmt.HoldsList, Stmt.Holds] at h
  obtain ⟨hA, h⟩ := h
  simp only [Atom.Holds] at h
  obtain ⟨e0, e1, e2, e3, e4, e5, hc, hn⟩ := h
  have hp := (addrT_stateAt (by simp) hA hrun).ptrOf
  have hcur : σ (.n (step0I + 1 + 1)) = σ (.n v% "cursor@1") * gen := by rw [e1, e0, word_gen]
  have hyg : σ (.n (step0I + 1 + 3)) = gen ^ (τ - 3) := by
    rw [e3, h12, e2, word_gen, ← pow_succ]; congr 1; omega
  have hout : σ (.n (step0I + 1 + 5)) = σ (.n v% "claims") * gen ^ (22 * 1) := by rw [e5, e4, word_g22]
  change σ (.n (step0I - 1)) = _ at hio
  have hm := hK 1 (by norm_num) _ _ hc
  simp only [List.map_cons, List.map_nil, hyg, h28, h42, hcur, hout, hio] at hm
  simp only [MeaningKeccakLayer] at hm
  obtain ⟨xs, c', S', t', hxs, hrun', htok, hcr', hrets⟩ := hm S hp (τ - 3) 0 c
    (σ (.n v% "committed")) (by omega) (by omega) rfl rfl rfl hcr0 (fun _ ↦ fsPack_pinned hpk) rfl
  rw [show τ - 3 + 3 = τ by omega] at hrun'
  simp only [List.cons.injEq, and_true] at hrets
  refine ⟨xs, c', S', hxs, by simpa [plainStart] using hrun', ?_, hcr', hout, ?_, hn⟩
  · rw [show step0I + 7 = step0I + 1 + 6 by omega, hrets.1]; exact htok
  · rw [show step0I + 8 = step0I + 1 + 7 by omega, hrets.2]

end
end LeanVM.Guest.B1.VerifySub
