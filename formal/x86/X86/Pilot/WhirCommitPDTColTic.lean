module

public import X86.Pilot.TfBLayModel

/-!
# `layers`' pairs are `tic`'s top layers, every `g`

`col_tic_all`: on a column of `2^g` words, `forward` under `layers`' pairs (`colF` over `preP`) is `tic`'s `g` layers
(`TfB.col_tic` decides `g ≤ 3` by unfolding). By induction on `g`: the first layer's pairs (`colF_l0`) leave two
halves, and the later layers' pairs each act on one half (`loc_lo`, `loc_hi`), as `preP` one size down
(`filter_lo_rest`, `map_hi_rest`).
-/

namespace X86.Pilot.WhirCommit.CT

open X86.Pilot.Lay X86.Pilot.TransformCache X86.Pilot.TfB
open X86.Pilot.NttButterfly (fwdU fwdV)

@[expose] public section

/-! ## Locality -/

/-- A pair below `n`; a pair from `n`; a pair moved down by `n`. -/
abbrev Lo (n : Nat) (p : Pair) : Bool := decide (p.1 + p.2.1 < n)
abbrev Hi (n : Nat) (p : Pair) : Bool := decide (n ≤ p.1)
def dn (n : Nat) (p : Pair) : Pair := (p.1 - n, p.2)

theorem colF_cons (p : Pair) (ps : List Pair) (c : Nat → BitVec 64) : colF (p :: ps) c = colF ps (stepC c p) := rfl

theorem colF_append (ps qs : List Pair) (c : Nat → BitVec 64) : colF (ps ++ qs) c = colF qs (colF ps c) :=
  List.foldl_append ..

theorem stepC_hi {n k : Nat} {p : Pair} (hk : k < n) (h : n ≤ p.1) (c : Nat → BitVec 64) : stepC c p k = c k := by
  simp only [stepC, show ¬(k = p.1) by omega, show ¬(k = p.1 + p.2.1) by omega, ite_false]

theorem stepC_lo {n k : Nat} {p : Pair} (hk : n ≤ k) (h : p.1 + p.2.1 < n) (c : Nat → BitVec 64) :
    stepC c p k = c k := by
  simp only [stepC, show ¬(k = p.1) by omega, show ¬(k = p.1 + p.2.1) by omega, ite_false]

theorem congr_lo {n : Nat} : ∀ (ps : List Pair), (∀ p ∈ ps, p.1 + p.2.1 < n) → ∀ (c c' : Nat → BitVec 64),
    (∀ k < n, c k = c' k) → ∀ k < n, colF ps c k = colF ps c' k
  | [], _, _, _, h, k, hk => h k hk
  | p :: ps, hp, c, c', h, k, hk => by
    rw [colF_cons, colF_cons]
    refine congr_lo ps (fun q hq => hp q (by simp [hq])) _ _ (fun k' hk' => ?_) k hk
    have h0 := hp p (by simp)
    simp only [stepC]
    rw [h p.1 (by omega), h (p.1 + p.2.1) h0, h k' hk']

theorem loc_lo {n : Nat} : ∀ (ps : List Pair), (∀ p ∈ ps, p.1 + p.2.1 < n ∨ n ≤ p.1) → ∀ (c : Nat → BitVec 64),
    ∀ k < n, colF ps c k = colF (ps.filter (Lo n)) c k
  | [], _, _, _, _ => rfl
  | p :: ps, hp, c, k, hk => by
    rw [colF_cons, loc_lo ps (fun q hq => hp q (by simp [hq])) _ k hk]
    rcases hp p (by simp) with h | h
    · rw [List.filter_cons_of_pos (by simp [h]), colF_cons]
    · rw [List.filter_cons_of_neg (by simp; omega)]
      exact congr_lo _ (fun q hq => by simpa using (List.mem_filter.1 hq).2) _ _ (fun k' hk' => stepC_hi hk' h c) k hk

theorem loc_hi {n : Nat} : ∀ (ps : List Pair), (∀ p ∈ ps, p.1 + p.2.1 < n ∨ n ≤ p.1) → ∀ (c : Nat → BitVec 64),
    ∀ k, n ≤ k → colF ps c k = colF ((ps.filter (Hi n)).map (dn n)) (fun k' => c (k' + n)) (k - n)
  | [], _, c, k, hk => by
    show c k = c (k - n + n)
    rw [Nat.sub_add_cancel hk]
  | p :: ps, hp, c, k, hk => by
    rw [colF_cons, loc_hi ps (fun q hq => hp q (by simp [hq])) _ k hk]
    rcases hp p (by simp) with h | h
    · rw [List.filter_cons_of_neg (by simp; omega)]
      rw [show (fun k' => stepC c p (k' + n)) = (fun k' => c (k' + n)) from
        funext fun k' => stepC_lo (by omega) h c]
    · rw [List.filter_cons_of_pos (by simp [h]), List.map_cons, colF_cons]
      congr 1
      funext k'
      obtain ⟨j, hh, t⟩ := p
      simp only at h
      simp only [stepC, dn]
      rw [show j - n + n = j by omega, show j - n + hh + n = j + hh by omega]
      have e1 : (k' = j - n) = (k' + n = j) := propext ⟨fun _ => by omega, fun _ => by omega⟩
      have e2 : (k' = j - n + hh) = (k' + n = j + hh) := propext ⟨fun _ => by omega, fun _ => by omega⟩
      simp only [e1, e2]

/-! ## Bits -/

theorem andP (j b : Nat) : j &&& 2 ^ b = 0 ↔ j.testBit b = false := by
  constructor
  · intro h
    have := congrArg (fun z => z.testBit b) h
    simpa [Nat.testBit_and, Nat.testBit_two_pow] using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : b = i
    · subst hi; simp [Nat.testBit_and, h]
    · simp [Nat.testBit_and, hi]

theorem lo_lt {j b g : Nat} (hb : b < g) (hj : j < 2 ^ g) (h0 : j &&& 2 ^ b = 0) : j + 2 ^ b < 2 ^ g := by
  have hP : 0 < 2 ^ b := Nat.two_pow_pos b
  have e : 2 ^ g = 2 ^ (g - b - 1) * 2 * 2 ^ b := by
    rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
  have t : j / 2 ^ b % 2 = 0 := by
    have := (andP j b).1 h0
    rw [Nat.testBit_eq_decide_div_mod_eq] at this
    simp at this
    omega
  have h1 : j / 2 ^ b < 2 ^ (g - b - 1) * 2 := (Nat.div_lt_iff_lt_mul hP).2 (by rw [e] at hj; exact hj)
  have h2 : (j + 2 ^ b) / 2 ^ b = j / 2 ^ b + 1 := Nat.add_div_right _ hP
  have h3 : (j + 2 ^ b) / 2 ^ b < 2 ^ (g - b - 1) * 2 := by omega
  rw [e]; exact (Nat.div_lt_iff_lt_mul hP).1 h3

theorem top_and {j' b g : Nat} (hb : b < g) : (2 ^ g + j') &&& 2 ^ b = 0 ↔ j' &&& 2 ^ b = 0 := by
  rw [andP, andP, Nat.testBit_two_pow_add_gt hb]

theorem l0_and {n g : Nat} (hn : n < 2 ^ (g + 1)) : n &&& 2 ^ g = 0 ↔ n < 2 ^ g := by
  rw [andP]
  constructor
  · intro h
    refine Nat.lt_of_not_le fun hge => ?_
    have e : n = 2 ^ g + (n - 2 ^ g) := by omega
    have hl : n - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hn; omega
    rw [e, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hl] at h
    simp at h
  · exact Nat.testBit_lt_two_pow

/-! ## Twiddle indices -/

theorem hf_succ (g i : Nat) : hf (g + 1) (i + 1) = hf g i := by
  unfold hf; congr 1; omega

theorem pr_lo (tw : Nat → BitVec 64 → BitVec 64) (g L : Nat) (x : BitVec 64) (i j : Nat) :
    pr tw (g + 1) L x (i + 1) j = pr tw g (L + 1) (x + x) i j := by
  unfold pr
  rw [hf_succ, show L + (i + 1) = L + 1 + i by omega, show g + 1 - (i + 1) = g - i by omega, self_add_self,
    ← BitVec.shiftLeft_add, Nat.add_comm 1 i]

theorem ofNat_shr {n s : Nat} (hn : n < 2 ^ 64) : BitVec.ofNat 64 n >>> s = BitVec.ofNat 64 (n / 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

theorem pr_hi (tw : Nat → BitVec 64 → BitVec 64) {g : Nat} (hg : g < 63) (L : Nat) (x : BitVec 64) {i j : Nat}
    (hi : i < g) (hj : j < 2 ^ g) :
    dn (2 ^ g) (pr tw (g + 1) L x (i + 1) (2 ^ g + j)) = pr tw g (L + 1) (x + x + 1) i j := by
  unfold pr dn
  have hP : 2 ^ g ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  have hs : 0 < 2 ^ (g - i) := Nat.two_pow_pos _
  have ec : (2 ^ g + j) / 2 ^ (g - i) = 2 ^ i + j / 2 ^ (g - i) := by
    rw [show 2 ^ g = 2 ^ (g - i) * 2 ^ i by rw [← Nat.pow_add]; congr 1; omega, Nat.mul_add_div hs]
  have hc : j / 2 ^ (g - i) < 2 ^ i := by
    rw [Nat.div_lt_iff_lt_mul hs, ← Nat.pow_add, show i + (g - i) = g by omega]; exact hj
  have hc2 : 2 ^ i + j / 2 ^ (g - i) < 2 ^ (i + 1) := by rw [Nat.pow_succ]; omega
  have hy : (x + x + 1) <<< i = x <<< (i + 1) + BitVec.ofNat 64 (2 ^ i) := by
    rw [shl_eq_mul, BitVec.add_mul, ← shl_eq_mul, self_add_self, ← BitVec.shiftLeft_add, Nat.add_comm 1 i]
    congr 1
    simp
  rw [hf_succ, show L + (i + 1) = L + 1 + i by omega, show g + 1 - (i + 1) = g - i by omega,
    show 2 ^ g + j - 2 ^ g = j by omega, ofNat_shr (by omega), ofNat_shr (by omega), ec, or_shl hc2, or_shl hc, hy,
    BitVec.ofNat_add, BitVec.add_assoc]

/-! ## The pairs -/

theorem mem_pairsI (tw : Nat → BitVec 64 → BitVec 64) (G L : Nat) (x : BitVec 64) (i : Nat) :
    ∀ n p, p ∈ pairsI tw G L x i n → ∃ j < n, j &&& hf G i = 0 ∧ p = pr tw G L x i j
  | 0, _, h => by simp [pairsI] at h
  | n + 1, p, h => by
    simp only [pairsI, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨j, hj, h1, h2⟩ := mem_pairsI tw G L x i n p h
      exact ⟨j, by omega, h1, h2⟩
    · split at h
      · simp only [List.mem_singleton] at h
        exact ⟨n, by omega, by assumption, h⟩
      · simp at h

/-- The first layer's pairs below `n`: `forward` on `k` and `k + 2^g` for each `k < min n 2^g`. -/
theorem colF_l0 (tw : Nat → BitVec 64 → BitVec 64) {g : Nat} (hg : g < 63) (L : Nat) (x : BitVec 64)
    (c : Nat → BitVec 64) : ∀ n, n ≤ 2 ^ (g + 1) → ∀ k, colF (pairsI tw (g + 1) L x 0 n) c k =
      if k < min n (2 ^ g) then fwdU (c k) (c (k + 2 ^ g)) (tw L x)
      else if 2 ^ g ≤ k ∧ k < 2 ^ g + min n (2 ^ g) then fwdV (c (k - 2 ^ g)) (c k) (tw L x) else c k
  | 0, _, k => by
    simp only [pairsI, Nat.zero_min, Nat.not_lt_zero, ite_false, Nat.add_zero]
    show c k = _
    split
    · exact absurd (by assumption : 2 ^ g ≤ k ∧ k < 2 ^ g).2 (by omega)
    · rfl
  | n + 1, hn, k => by
    have ih := colF_l0 tw hg L x c n (by omega)
    have hh : hf (g + 1) 0 = 2 ^ g := by unfold hf; congr 1
    have hP1 : 2 ^ (g + 1) = 2 ^ g + 2 ^ g := by rw [Nat.pow_succ]; omega
    have h64 : 2 ^ (g + 1) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
    have hP0 : 0 < 2 ^ g := Nat.two_pow_pos g
    simp only [pairsI, colF_append, hh]
    by_cases hlt : n < 2 ^ g
    · simp only [iff_true_intro ((l0_and (by omega)).2 hlt), ite_true]
      have hp : pr tw (g + 1) L x 0 n = (n, 2 ^ g, tw L x) := by
        unfold pr
        rw [hh, Nat.sub_zero, ofNat_shr (by omega), Nat.div_eq_of_lt (by omega)]
        simp
      rw [hp]
      show stepC (colF (pairsI tw (g + 1) L x 0 n) c) (n, 2 ^ g, tw L x) k = _
      simp only [stepC, ih]
      generalize 2 ^ g = P at *
      rcases (by omega : k = n ∨ k = n + P ∨ (k ≠ n ∧ k ≠ n + P)) with h | h | ⟨h1, h2⟩
      · subst h
        simp only [ite_true]
        (repeat' split) <;> first | omega | rfl
      · subst h
        simp only [iff_false_intro (show ¬(n + P = n) by omega), ite_true, ite_false,
          Nat.add_sub_cancel]
        (repeat' split) <;> first | omega | rfl
      · simp only [h1, h2, ite_false]
        (repeat' split) <;> first | omega | rfl
    · simp only [iff_false_intro (fun h => hlt ((l0_and (by omega)).1 h)), ite_false]
      show colF (pairsI tw (g + 1) L x 0 n) c k = _
      rw [ih, show min (n + 1) (2 ^ g) = min n (2 ^ g) by omega]

end

end X86.Pilot.WhirCommit.CT
