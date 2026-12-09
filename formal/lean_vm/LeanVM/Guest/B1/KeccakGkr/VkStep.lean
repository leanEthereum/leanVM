/-
  LeanVM.Guest.B1.KeccakGkr.VkStep

  A step of `verify_keccak`: the claim's `ι` term and the layer.
-/

module

import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.KeccakGkr.VkT
public import LeanVM.Guest.B1.KeccakGkr.Interface
import LeanVM.Guest.B1.KeccakGkr.VkSpec
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# A step

`keccakIota_eq`: the `ι` term of layer `s` is the claim's weights at the positions `2^i - 1` of
`vkIotaIdx s`. `step0T_holds`: the first step's `ι` term from the word table (`constDotT`), its
call of `keccak_layer__L1`; `stepLT_holds`: a later step's from the claim's flips (`iotaLT`), its
call of `keccak_layer__L0`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-! ## The round constants -/

/-- The round constant bits of layer `s` are the positions `2^i - 1` of `vkIotaIdx s`. -/
theorem vkIota_bits : ∀ s < 24,
    (List.range 64).filter (fun z ↦ (keccakRC.getD (24 - s - 1) 0).toNat.testBit z) =
      (vkIotaIdx s).map (fun i ↦ 2 ^ i - 1) := by decide +kernel

theorem vkIotaIdx_ne : ∀ s < 24, vkIotaIdx s ≠ [] := by decide +kernel

theorem vkIotaIdx_lt {s i : ℕ} (hi : i ∈ vkIotaIdx s) : i < 7 := by
  simp only [vkIotaIdx, List.mem_filter, List.mem_range] at hi
  exact hi.1

theorem filterMap_ite_eq {p : ℕ → Bool} (f : ℕ → E) (l : List ℕ) :
    l.filterMap (fun z ↦ if p z = true then some (f z) else none) = (l.filter p).map f := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

/-- **`keccakIota`** through the bit positions `2^i - 1` of the round constant. -/
theorem keccakIota_eq {s : ℕ} (hs : s < 24) (c : KeccakClaim) :
    keccakIota s c = ((vkIotaIdx s).map fun i ↦ c.weights.getD (2 ^ i - 1) 0).sum := by
  rw [keccakIota, filterMap_ite_eq, vkIota_bits s hs, List.map_map,
    LeanVM.Protocol.KeccakGkr.sumE_eq_sum]
  rfl

/-- The word of `g^22`, a claim record's size (`KC_SIZE`). -/
theorem word_g22 : word 4194304 0 = gen ^ 22 := by
  rw [show (4194304 : ℕ) = 2 ^ 22 from rfl]; exact word_two_pow (by decide)

/-! ## Sums of loaded words -/

/-- The prefix sums of a list. -/
private theorem sum_take_succ' (l : List E) {k : ℕ} (hk : k < l.length) :
    (l.take (k + 1)).sum = (l.take k).sum + l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.sum_append]
  simp

private theorem sum_flatMap' (l : List ℕ) (f : ℕ → List E) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- **A sum of loaded words times constants**: the word at `p` an offset gives is `P` of it. -/
theorem constDotT_holds {p : V} {terms : List (ℕ × ℕ)} {b : ℕ} {P : ℕ → E}
    (hP : ∀ t ∈ terms, ∀ v, LoadHolds rd (σ p) t.1 v → v = P t.1) (hne : terms ≠ [])
    {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (constDotT p terms b) next kret) :
    σ (.n (b + 4 * (terms.length - 1) + 2)) = (terms.map fun t ↦ P t.1 * word t.2 0).sum ∧ next := by
  rw [constDotT, holdsList_range_flatten _ _ (fun k ↦ by split <;> rfl)] at h
  obtain ⟨hall, hn⟩ := h
  have hmem : ∀ k < terms.length, terms.getD k (0, 0) ∈ terms := fun k hk ↦ by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  have acc : ∀ k < terms.length,
      σ (.n (b + 4 * k + 2)) = ((terms.map fun t ↦ P t.1 * word t.2 0).take (k + 1)).sum := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 := hall 0 hk
      simp only [↓reduceIte, Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at h0
      obtain ⟨l, c, m⟩ := h0
      rw [show b + 4 * 0 + 2 = b + 2 by omega, m, c, hP _ (hmem 0 hk) _ l]
      rcases terms with _ | ⟨t, ts⟩
      · simp at hk
      · simp
    | succ k ih =>
      intro hk
      have hb := hall (k + 1) hk
      simp only [show k + 1 ≠ 0 by omega, ↓reduceIte, Stmt.HoldsList, Stmt.Holds, Atom.Holds,
        and_true] at hb
      obtain ⟨l, c, m, a⟩ := hb
      have a' : σ (.n (b + 4 * (k + 1) + 2)) =
          σ (.n (b + 4 * k + 2)) + σ (.n (b + 4 * (k + 1) + 1)) := by
        rw [a]; congr 3; split_ifs <;> omega
      rw [a', m, c, hP _ (hmem (k + 1) hk) _ l,
        sum_take_succ' _ (by simpa using hk), List.getElem_map, ← ih (by omega),
        List.getD_eq_getElem _ _ hk]
  refine ⟨?_, hn⟩
  have hl : 0 < terms.length := List.length_pos_iff.2 hne
  rw [acc _ (by omega), show terms.length - 1 + 1 = (terms.map fun t ↦ P t.1 * word t.2 0).length by
    simp; omega, List.take_length]

/-- **A later step's `ι` term**: the flips `F i` at `fl` (the claim's `KC_FLIPS` word), summed
over `vkIotaIdx s`. -/
theorem iotaLT_holds {s b off : ℕ} (hs : s < 24) {fl : E} {F : ℕ → E}
    (hfl : LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) off fl) (hoff : off = 22 * s + 5)
    (hF : ∀ i < 7, ∀ v, LoadHolds rd fl i v → v = F i) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (iotaLT s b) next kret) :
    σ (.n (iotaLV s b)) = ((vkIotaIdx s).map F).sum ∧ next := by
  subst hoff
  rw [iotaLT, holdsList_range_flatten _ _ (fun k ↦ by split <;> rfl)] at h
  obtain ⟨hall, hn⟩ := h
  have hlt : ∀ j < (vkIotaIdx s).length, (vkIotaIdx s).getD j 0 < 7 := fun j hj ↦ by
    rw [List.getD_eq_getElem _ _ hj]; exact vkIotaIdx_lt (List.getElem_mem hj)
  have acc : ∀ j < (vkIotaIdx s).length,
      σ (.n (b + 3 * j + 1)) = (((vkIotaIdx s).map F).take (j + 1)).sum := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h0 := hall 0 hj
      simp only [↓reduceIte, Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at h0
      obtain ⟨l1, l2⟩ := h0
      rw [loadHolds_unique l1 hfl] at l2
      rw [show b + 3 * 0 + 1 = b + 1 by omega, hF _ (hlt 0 hj) _ l2]
      rcases hI : vkIotaIdx s with _ | ⟨i, is⟩
      · simp [hI] at hj
      · simp
    | succ j ih =>
      intro hj
      have hb := hall (j + 1) hj
      simp only [show j + 1 ≠ 0 by omega, ↓reduceIte, Stmt.HoldsList, Stmt.Holds, Atom.Holds,
        and_true] at hb
      obtain ⟨l1, l2, a⟩ := hb
      rw [loadHolds_unique l1 hfl] at l2
      have a' : σ (.n (b + 3 * (j + 1) + 1)) =
          σ (.n (b + 3 * j + 1)) + σ (.n (b + 3 * (j + 1))) := by
        rw [a]; congr 3; split_ifs <;> omega
      rw [a', hF _ (hlt _ hj) _ l2, sum_take_succ' _ (by simpa using hj), List.getElem_map,
        ← ih (by omega), List.getD_eq_getElem _ _ hj]
  refine ⟨?_, hn⟩
  have hl : 0 < (vkIotaIdx s).length := List.length_pos_iff.2 (vkIotaIdx_ne s hs)
  rw [iotaLV, show b + 3 * (vkIotaIdx s).length - 2 = b + 3 * ((vkIotaIdx s).length - 1) + 1 by
    omega, acc _ (by omega), show (vkIotaIdx s).length - 1 + 1 = ((vkIotaIdx s).map F).length by
    simp; omega, List.take_length]

/-! ## The calls -/

/-- Six returns: the capacity and the cursor. -/
theorem split6 {B : ℕ} {cap : List E} {x : E}
    (h : ((List.range 6).map fun j ↦ σ (.n (B + j))) = cap ++ [x]) :
    (cap5 B).map σ = cap ∧ σ (.n (B + 5)) = x := by
  have e : ((List.range 6).map fun j ↦ σ (.n (B + j))) = (cap5 B).map σ ++ [σ (.n (B + 5))] := by
    simp [List.range_succ, cap5]
  rw [e] at h
  have := List.append_inj' h rfl
  simp only [List.cons.injEq, and_true] at this
  exact this

/-- **Step `0`**: the first claim's `ι` term from the word table `L` at `word_tree·g^62`, and
`keccak_layer__L1` on the squeezes' capacity, writing the next claim at `claims·g^22`. -/
theorem step0T_holds {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28)
    (h17 : σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (τ - 4))
    (h33 : σ (.n (val% «verify_keccak» "step_g@2")) = gen ^ ((τ - 4) / krStep))
    (h47 : σ (.n (val% «verify_keccak» "rem_g@3")) = gen ^ ((τ - 4) % krStep))
    {c : KeccakClaim} {L : ℕ → E}
    (hcr : ClaimRec rd true (σ (.n (val% «verify_keccak» "claims"))) c (τ - 4))
    (hL : ∀ w < 64, ∀ v, LoadHolds rd (σ (.n (val% «verify_keccak» "word_tree"))) (62 + w) v → v = L w)
    (hw : ∀ z < 64, c.weights.getD z 0 =
      L 0 * eOfNat (2 ^ z) + L (25 + z / 16) * eOfNat (2 ^ (z % 16)))
    (hK : keccak_layer_Spec rd) (htabs : WinTabs rd (σ (.n (val% «verify_keccak» "tabs"))))
    {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList (coreProgram.Rel rd) rd σ (step0T (val% «verify_keccak» "iota@1~0")) next kret) :
    ∃ (xs : List E) (c' : KeccakClaim) (cap' : List E),
      ReadsAt rd (σ (.n (val% «verify_keccak» "cursor@1"))) xs ∧
      RunsTo (verifyKeccakLayer 0 c) ⟨(cap5 (val% «verify_keccak» "nxt[8]@6")).map σ, []⟩
        xs c' ⟨cap', []⟩ ∧
      ClaimRec rd false (σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * 1)) c' (τ - 4) ∧
      σ (.n (iota0V (val% «verify_keccak» "iota@1~0") + 2)) =
        σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * 1) ∧
      (cap5 (val% «verify_keccak» "claim_flips@1" - 6)).map σ = cap' ∧
      σ (.n (val% «verify_keccak» "claim_flips@1" - 1)) =
        σ (.n (val% «verify_keccak» "cursor@1")) * gen ^ xs.length ∧ next := by
  simp only [step0T] at h
  rw [holdsList_append] at h
  -- the ι term
  have hne : iota0Terms ≠ [] := by decide
  obtain ⟨hio, h⟩ := constDotT_holds (P := fun o ↦ L (o - 62)) (fun t ht v hv ↦ by
      simp only [iota0Terms, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
      obtain ⟨i, hi, rfl | rfl⟩ := ht
      · exact hL 0 (by omega) v (by simpa using hv)
      · have hi7 := vkIotaIdx_lt hi
        have : (2 ^ i - 1) / 16 < 4 := by
          have : 2 ^ i ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        show v = L (62 + (25 + (2 ^ i - 1) / 16) - 62)
        rw [Nat.add_sub_cancel_left]
        exact hL (25 + (2 ^ i - 1) / 16) (by omega) v hv)
    hne h
  have hio' : σ (.n (iota0V (val% «verify_keccak» "iota@1~0"))) = keccakIota 0 c := by
    rw [iota0V, hio, keccakIota_eq (by norm_num), iota0Terms, List.map_flatMap, sum_flatMap']
    refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
    have hi7 := vkIotaIdx_lt hi
    have hz : 2 ^ i - 1 < 64 := by
      have : 2 ^ i ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [hw _ hz]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Nat.add_sub_cancel_left, Nat.sub_self, word_eOfNat]
  -- the call
  have hBv : iota0V (val% «verify_keccak» "iota@1~0") + 1 + 2 = val% «verify_keccak» "claim_flips@1" - 6 := by
    decide +kernel
  set B := iota0V (val% «verify_keccak» "iota@1~0") + 1 with hB
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨e0, e1, hc, hn⟩ := h
  have hout : σ (.n (B + 1)) = σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * 1) := by
    rw [e1, e0, word_g22, mul_one]
  have hm := hK 1 (by norm_num) _ _ hc
  simp only [List.map_cons, List.map_nil, List.map_append, cap5, layerArgs, h17, h33, h47, hout,
    hio'] at hm
  simp only [MeaningKeccakLayer] at hm
  obtain ⟨xs, c', cap', hxs, hrun, hcr', hrets⟩ := hm htabs (τ - 4) 0 c (by omega) (by omega) rfl
    rfl rfl hcr rfl
  obtain ⟨hcap, hcur⟩ := split6 (σ := σ) (B := B + 2) (by rw [← hrets]; simp [add_assoc])
  refine ⟨xs, c', cap', hxs, by simpa [cap5] using hrun, hcr', hout, by rw [← hBv]; exact hcap, ?_, hn⟩
  rw [show val% «verify_keccak» "claim_flips@1" - 1 = B + 2 + 5 by omega]
  exact hcur

/-- **Step `s ≥ 1`** from `b`: the claim at `claims·g^(22 s)` (`cv·g^22`), its `ι` term, and
`keccak_layer__L0` on it, writing the next claim at `claims·g^(22 (s + 1))` (`ov·g^22`). -/
theorem stepLT_holds {s b cv ov : ℕ} (hs1 : 1 ≤ s) (hs : s < 24)
    {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28)
    (h17 : σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (τ - 4))
    (h33 : σ (.n (val% «verify_keccak» "step_g@2")) = gen ^ ((τ - 4) / krStep))
    (h47 : σ (.n (val% «verify_keccak» "rem_g@3")) = gen ^ ((τ - 4) % krStep))
    (hcv : σ (.n cv) = σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * (s - 1)))
    (hov : σ (.n ov) = σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * s)) {c : KeccakClaim}
    (hcr : ClaimRec rd false (σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * s)) c (τ - 4))
    (hK : keccak_layer_Spec rd) (htabs : WinTabs rd (σ (.n (val% «verify_keccak» "tabs"))))
    {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList (coreProgram.Rel rd) rd σ (stepLT s b cv ov) next kret) :
    ∃ (xs : List E) (c' : KeccakClaim) (cap' : List E), ReadsAt rd (σ (.n (b - 1))) xs ∧
      RunsTo (verifyKeccakLayer s c) ⟨(cap5 (b - 6)).map σ, []⟩ xs c' ⟨cap', []⟩ ∧
      ClaimRec rd false (σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * (s + 1))) c' (τ - 4) ∧
      σ (.n (iotaLV s b + 4)) = σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * (s + 1)) ∧
      (cap5 (stepLEnd s b - 6)).map σ = cap' ∧
      σ (.n (stepLEnd s b - 1)) = σ (.n (b - 1)) * gen ^ xs.length ∧ next := by
  have hcr0 := hcr
  obtain ⟨-, -, -, -, -, -, lp, lanes, -, -, hrest⟩ := hcr
  simp only [Bool.false_eq_true, ↓reduceIte] at hrest
  obtain ⟨-, lc, fl, loc, -, -, -, hfl, hflips, -⟩ := hrest
  simp only [stepLT] at h
  rw [holdsList_append] at h
  -- the ι term
  obtain ⟨hio, h⟩ := iotaLT_holds (F := fun i ↦ c.weights.getD (2 ^ i - 1) 0) hs
    ((loadHolds_mul_gen_pow rd _ _ _ _).1 hfl) rfl (fun i hi v hv ↦ by
      have := hflips i (by simp [flipsOf]; omega)
      simp only [flipsOf, List.getElem_map, List.getElem_range] at this
      exact loadHolds_unique hv this) h
  rw [← keccakIota_eq hs] at hio
  -- the call
  set B := iotaLV s b + 1 with hB
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨e0, e1, e2, e3, hc, hn⟩ := h
  have hcl : σ (.n (B + 1)) = σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * s) := by
    rw [e1, e0, word_g22, hcv, mul_assoc, ← pow_add]; congr 2; omega
  have hout : σ (.n (B + 3)) = σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * (s + 1)) := by
    rw [e3, e2, word_g22, hov, mul_assoc, ← pow_add, Nat.mul_succ]
  have hm := hK 0 (by norm_num) _ _ hc
  simp only [List.map_cons, List.map_nil, List.map_append, cap5, layerArgs, h17, h33, h47, hcl,
    hout, hio] at hm
  simp only [MeaningKeccakLayer] at hm
  obtain ⟨xs, c', cap', hxs, hrun, hcr', hrets⟩ := hm htabs (τ - 4) s c (by omega) (by omega) rfl
    rfl rfl hcr0 rfl
  obtain ⟨hcap, hcur⟩ := split6 (σ := σ) (B := B + 4) (by rw [← hrets]; simp [add_assoc])
  have hE : stepLEnd s b = B + 10 := by simp only [stepLEnd, hB]
  refine ⟨xs, c', cap', by simpa using hxs, by simpa [cap5] using hrun, hcr', ?_, ?_, ?_, hn⟩
  · rw [show iotaLV s b + 4 = B + 3 by omega]; exact hout
  · rw [hE, show B + 10 - 6 = B + 4 by omega]; exact hcap
  · rw [hE, show B + 10 - 1 = B + 4 + 5 by omega, hcur]

end
end LeanVM.Guest.B1.VerifySub
