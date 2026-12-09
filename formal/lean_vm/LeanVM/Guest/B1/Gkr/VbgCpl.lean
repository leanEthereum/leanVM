/-
  LeanVM.Guest.B1.Gkr.VbgCpl

  `verify_bus_gkr`'s callees and body are complete at the free reader.
-/

module

public import LeanVM.Guest.B1.Gkr.VbgLay
public import LeanVM.Guest.B1.Gkr.VbgPin
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.B1.Tables.Basic
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Memory.LowDef
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

/-!
# `verify_bus_gkr`, completely

At the free reader every `PermV` holds by its first disjunct: a challenge is the honest run's, a
token the word the memory holds where the guest stores it, any other output `0`.

* `vbgLoop_complete`: `verify_bus_gkr_loop0` from `1` below `g^m` on the point at `row` and at
  `zeta` (any reader: it only loads);
* `vbgPinsAt`: the honest pins (`VbgPins`), the buffers' pointers, the powers the run computes and the
  combiner;
* `vbgTailW_complete`: the radix-four layers, the last slot, the point's copy and the leaves;
* `vbgFourW_complete`, `vbgTwoW_complete`: the root-most layer at an even and an odd depth;
* `vbgW_complete`: on an accepting run of `gkrPhase depth`, its words at the cursor, its point at
  `zeta` and the buffers' honest words (`vbgLay`), the pinned condition holds at the honest pins,
  returning the last slot's token, the cursor past the words and the leaves' buffer;
  `verify_bus_gkr_complete`, the relation (`VbgOut`, `vbgOut_mk`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **The point's copy, completely**: the `m` words at `row` also at `zeta`, `0 < m`. -/
theorem vbgLoop_complete {rd : Reader} {zeta row : E} {pt : List E} {m : ℕ} (hm : 0 < m)
    (hl : pt.length = m) (hr : ReadsAt rd row pt) (hz : ReadsAt rd zeta pt) :
    coreProgram.Rel rd vbgLoopName [1, gen ^ m, zeta, row] [] := by
  have hw : ∀ i < m, LoadHolds rd.read (row * gen ^ i) 0 (pt.getD i 0) ∧
      LoadHolds rd.read (zeta * gen ^ i) 0 (pt.getD i 0) := fun i hi => by
    rw [loadHolds_mul_gen_pow, loadHolds_mul_gen_pow, Nat.add_zero,
      List.getD_eq_getElem _ _ (by omega)]
    exact ⟨hr i (by omega), hz i (by omega)⟩
  have key : ∀ t, t < m → coreProgram.relN rd (t + 1) vbgLoopName
      [gen ^ (m - 1 - t), gen ^ m, zeta, row] [] := by
    intro t
    induction t with
    | zero =>
      intro _
      refine (vbgLoop_iff rd 0 _ _ _ _).mpr ⟨_, (hw _ (by omega)).1, (hw _ (by omega)).2,
        tb_isInK_y _ _ (gen_pow_isInK _), fun hne => ?_, trivial⟩
      rw [← pow_succ, show m - 1 - 0 + 1 = m by omega, e_add_self] at hne
      exact absurd rfl hne
    | succ t ih =>
      intro ht
      refine (vbgLoop_iff rd (t + 1) _ _ _ _).mpr ⟨_, (hw _ (by omega)).1, (hw _ (by omega)).2,
        tb_isInK_y _ _ (gen_pow_isInK _), fun _ => ?_, trivial⟩
      rw [← pow_succ, show m - 1 - (t + 1) + 1 = m - 1 - t by omega]
      exact ih (by omega)
  have := key (m - 1) (by omega)
  rw [show m - 1 - (m - 1) = 0 by omega, pow_zero] at this
  exact ⟨_, this⟩

/-! ## The last slot -/

theorem tb_vbgLast {depth : ℕ} (hd1 : 1 ≤ depth) :
    vbgLast (gen ^ ((depth - 1) / 8)) (gen ^ ((depth - 1) / 2 % 4)) (gen ^ (2 - depth % 2)) =
      gen ^ (6 * depth) := by
  rw [show ∀ a b c : E, vbgLast a b c = ((a ^ 4 * b) ^ 2 * c) ^ 6 from fun a b c => by
    unfold vbgLast sqE; ring]
  simp only [← pow_mul, ← pow_add]
  congr 1
  omega

theorem tb_vbgRow (depth : ℕ) (x : E) :
    x * pow40 (sqE (sqE (gen ^ ((depth - 1) / 8))) * gen ^ ((depth - 1) / 2 % 4) * gen) =
      x * gen ^ (40 * ((depth - 1) / 2 + 1)) := by
  rw [pow40_eq, show ∀ a b : E, sqE (sqE a) * b * gen = a ^ 4 * b * gen ^ 1 from fun a b => by
    unfold sqE; ring]
  simp only [← pow_mul, ← pow_add]
  congr 2
  omega

/-! ## The honest pins -/

/-- **The honest pins** at `depth`, the buffers at `g^eL` (`layers`), `g^eR` (`rounds`), `g^eP`
(`gkr_pts`), `g^eO`, `g^eB`, `g^eM` (the tables), `g^eV` (`leaves`), `g^eS` (`gkr_sizes`): the
pointers and powers the honest run computes, the dispatch's result `0`, the combiner `lam`. -/
def vbgPinsAt (depth eL eR eP eO eB eM eV eS : ℕ) (lam : E) : VbgPins where
  lsz := gen ^ (guest_const% LAYER_SLOTS * (depth + 2))
  layers := ofK (addressOfIndex eL)
  sizes := ofK (addressOfIndex eS)
  rp := ofK (addressOfIndex eS) * gen ^ depth
  rsz := vbgSizesW.getD depth 0
  rounds := ofK (addressOfIndex eR)
  pp := ofK (addressOfIndex eS) * gen ^ depth
  psz := vbgSizesW.getD (depth + guest_const% COUNT_BITS) 0
  pts := ofK (addressOfIndex eP)
  odd := ofK (addressOfIndex eO)
  bnd := ofK (addressOfIndex eB)
  rem := ofK (addressOfIndex eM)
  op := ofK (addressOfIndex eO) * gen ^ depth
  oddg := gen ^ (depth % 2)
  start := gen ^ (2 - depth % 2)
  nxt := ofK (addressOfIndex eL) * gen ^ (guest_const% LAYER_SLOTS * (2 - depth % 2))
  c223 := gen ^ (depth % 2) + 1
  np := ofK (addressOfIndex eB) * gen ^ depth
  nfour := gen ^ ((depth - 1) / 8)
  rp2 := ofK (addressOfIndex eM) * gen ^ depth
  remg := gen ^ ((depth - 1) / 2 % 4)
  done := 0
  last := ofK (addressOfIndex eL) * gen ^ (guest_const% LAYER_SLOTS * depth)
  fpr := ofK (addressOfIndex eP) * gen ^ (guest_const% MU_CAP * ((depth - 1) / 2 + 1))
  c408 := 1 + gen ^ depth
  one := 1
  leaves := ofK (addressOfIndex eV)
  lam := lam

/-! ## The rest -/

/-- **The rest, completely**, at the honest pins: the radix-four layers past the root-most
(`GlLay`), the last slot of binary layer `depth` (its token, cursor and values), the point in the
last row and at `zeta`, and the values at `leaves`. -/
theorem vbgTailW_complete {rd : Reader} {depth : ℕ} (hd1 : 1 ≤ depth) (hd : depth ≤ 32)
    {eL eR eP eO eB eM eV eS : ℕ} {lam zeta tabs stream tok cur' : E} {vals pt : List E}
    (hn : LoadHolds rd.read (ofK (addressOfIndex eB) * gen ^ depth) 0 (gen ^ ((depth - 1) / 8)))
    (hr : LoadHolds rd.read (ofK (addressOfIndex eM) * gen ^ depth) 0 (gen ^ ((depth - 1) / 2 % 4)))
    (hL : ∀ j < (depth - 1) / 2, GlLay rd (depth % 2) (ofK (addressOfIndex eL))
      (ofK (addressOfIndex eR)) (ofK (addressOfIndex eP)) (gen ^ (2 - depth % 2)) (gen ^ depth) tabs
      stream j)
    (hv : vals.length = 3)
    (hlast : ReadsAt rd (ofK (addressOfIndex eL) * gen ^ (6 * depth)) ([tok, cur'] ++ vals))
    (hpt : pt.length = depth)
    (hrow : ReadsAt rd (ofK (addressOfIndex eP) * gen ^ (40 * ((depth - 1) / 2 + 1))) pt)
    (hz : ReadsAt rd zeta pt) (hlv : ReadsAt rd (ofK (addressOfIndex eV)) vals) :
    VbgTailW rd (gen ^ depth) zeta tabs stream (vbgPinsAt depth eL eR eP eO eB eM eV eS lam)
      [tok, cur', ofK (addressOfIndex eV)] := by
  obtain ⟨v0, v1, v2, rfl⟩ := tb_list3_eq hv
  have T := fun k (hk : k < 5) => readsAt_get hlast (k := k) (by simpa using hk)
  have V := fun k (hk : k < 3) => readsAt_get hlv (k := k) (by simpa using hk)
  have e : ∀ o (ho : o < 2), [glsName 0, glsName 1][o]'(by simpa using ho) = glcLsN o := by
    intro o ho
    interval_cases o <;> rfl
  refine ⟨rfl, hn, rfl, hr, ⟨depth % 2, gen_pow_eq_ofK _, by omega, ?_⟩, ?_, cur',
    by simpa [vbgPinsAt] using T 1 (by omega), ?_, rfl, rfl, isInK_add glc_isInK_one (gen_pow_isInK _),
    fun _ => vbgLoop_complete (by omega) hpt hrow hz, v0, by simpa [vbgPinsAt] using T 2 (by omega),
    by simpa [vbgPinsAt] using V 0 (by omega), v1, by simpa [vbgPinsAt] using T 3 (by omega),
    by simpa [vbgPinsAt] using V 1 (by omega), v2, by simpa [vbgPinsAt] using T 4 (by omega),
    by simpa [vbgPinsAt] using V 2 (by omega), tok, by simpa [vbgPinsAt] using T 0 (by omega), rfl⟩
  · rw [e _ (by omega)]
    exact gls_complete (o := depth % 2) (n := (depth - 1) / 8) (r := (depth - 1) / 2 % 4)
      (by omega) (by omega) (by omega) fun j hj => hL j (by omega)
  · show ofK (addressOfIndex eL) * gen ^ (6 * depth) = ofK (addressOfIndex eL) *
      vbgLast (gen ^ ((depth - 1) / 8)) (gen ^ ((depth - 1) / 2 % 4)) (gen ^ (2 - depth % 2))
    rw [tb_vbgLast hd1]
  · show ofK (addressOfIndex eP) * gen ^ (40 * ((depth - 1) / 2 + 1)) = ofK (addressOfIndex eP) *
      pow40 (sqE (sqE (gen ^ ((depth - 1) / 8))) * gen ^ ((depth - 1) / 2 % 4) * gen)
    rw [tb_vbgRow]

/-! ## The root-most layer -/

theorem tb_len2_eq {l : List E} (h : l.length = 2) : ∃ a b, l = [a, b] := by
  match l, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

/-- **The radix-four root layer, completely** (an even depth): the twelve children after the
roots, the check, the two new coordinates in row `1` and the slot of binary layer `2`. -/
theorem vbgFourW_complete {rd : Reader} (hf : rd.free = true)
    {cur x89 x94 lam x107 gmu zeta tabs stream c0 c1 tok : E} {p : VbgPins}
    {rets : List E} {ch0 ch1 ch2 : List E} (h0 : ch0.length = 4) (h1 : ch1.length = 4)
    (h2 : ch2.length = 4) (hk : ReadsAt rd (cur * gen ^ 2) (ch0 ++ (ch1 ++ ch2)))
    (hc : polyEval [x89, x89, x94] lam = polyEval [prodE ch0, prodE ch1, prodE ch2] lam)
    (hy0 : LoadHolds rd.read p.pts 40 c0) (hy1 : LoadHolds rd.read p.pts 41 c1)
    (hL : ReadsAt rd p.nxt [tok, cur * gen ^ 14, multilinearEval ch0 [c0, c1],
      multilinearEval ch1 [c0, c1], multilinearEval ch2 [c0, c1], gen ^ 3])
    (ht : VbgTailW rd gmu zeta tabs stream p rets) :
    VbgFourW rd cur x89 x94 lam x107 gmu zeta tabs stream p rets := by
  obtain ⟨e0, e1, e2, e3, rfl⟩ := tb_list4_eq h0
  obtain ⟨e4, e5, e6, e7, rfl⟩ := tb_list4_eq h1
  obtain ⟨e8, e9, e10, e11, rfl⟩ := tb_list4_eq h2
  have K := fun k (hk' : k < 12) => readsAt_get hk (k := k) (by simpa using hk')
  simp only [loadHolds_mul_gen_pow, List.cons_append, List.nil_append] at K
  have N := fun k (hk' : k < 6) => readsAt_get hL (k := k) (by simpa using hk')
  refine ⟨e0, by simpa using K 0 (by omega), e1, by simpa using K 1 (by omega),
    e2, by simpa using K 2 (by omega), e3, by simpa using K 3 (by omega), le_rfl, 0, 0, 0, Or.inl hf,
    e4, by simpa using K 4 (by omega), e5, by simpa using K 5 (by omega),
    e6, by simpa using K 6 (by omega), e7, by simpa using K 7 (by omega), le_rfl, 0, 0, 0, Or.inl hf,
    e8, by simpa using K 8 (by omega), e9, by simpa using K 9 (by omega),
    e10, by simpa using K 10 (by omega), e11, by simpa using K 11 (by omega), ?_, le_rfl,
    c0, 0, 0, Or.inl hf, le_rfl, c1, 0, tok, Or.inl hf, hy0, hy1,
    by simpa using N 0 (by omega), ?_, ?_, ?_, ?_, ?_, ht⟩
  · apply e_add_eq_zero_iff.mpr
    simp only [polyEval, prodE, List.foldr, List.foldl] at hc
    linear_combination hc
  · rw [show (16384 : ℕ) = 2 ^ 14 by norm_num, B1.word_two_pow (by norm_num)]
    simpa using N 1 (by omega)
  · rw [glVal_eq]; simpa using N 2 (by omega)
  · rw [glVal_eq]; simpa using N 3 (by omega)
  · rw [glVal_eq]; simpa using N 4 (by omega)
  · rw [show (8 : ℕ) = 2 ^ 3 by norm_num, B1.word_two_pow (by norm_num)]
    simpa using N 5 (by omega)

/-- **The binary root layer, completely** (an odd depth): the six children after the roots, the
check, the new coordinate and a zero in row `1` and the slot of binary layer `1`. -/
theorem vbgTwoW_complete {rd : Reader} (hf : rd.free = true)
    {cur x89 x94 lam x107 gmu zeta tabs stream c0 tok : E} {p : VbgPins}
    {rets : List E} {ch0 ch1 ch2 : List E} (h0 : ch0.length = 2) (h1 : ch1.length = 2)
    (h2 : ch2.length = 2) (hk : ReadsAt rd (cur * gen ^ 2) (ch0 ++ (ch1 ++ ch2)))
    (hc : polyEval [x89, x89, x94] lam = polyEval [prodE ch0, prodE ch1, prodE ch2] lam)
    (hy0 : LoadHolds rd.read p.pts 40 c0) (hy1 : LoadHolds rd.read p.pts 41 0)
    (hL : ReadsAt rd p.nxt [tok, cur * gen ^ 8, multilinearEval ch0 [c0],
      multilinearEval ch1 [c0], multilinearEval ch2 [c0], gen ^ 3])
    (ht : VbgTailW rd gmu zeta tabs stream p rets) :
    VbgTwoW rd cur x89 x94 lam x107 gmu zeta tabs stream p rets := by
  obtain ⟨e0, e1, rfl⟩ := tb_len2_eq h0
  obtain ⟨e2, e3, rfl⟩ := tb_len2_eq h1
  obtain ⟨e4, e5, rfl⟩ := tb_len2_eq h2
  have K := fun k (hk' : k < 6) => readsAt_get hk (k := k) (by simpa using hk')
  simp only [loadHolds_mul_gen_pow, List.cons_append, List.nil_append] at K
  have N := fun k (hk' : k < 6) => readsAt_get hL (k := k) (by simpa using hk')
  have hml : ∀ a b y : E, a + y * (a + b) = multilinearEval [a, b] [y] := fun a b y => by
    simp only [multilinearEval, List.foldl, foldPairs, List.headD]
    ring
  refine ⟨e0, by simpa using K 0 (by omega), e1, by simpa using K 1 (by omega),
    e2, by simpa using K 2 (by omega), e3, by simpa using K 3 (by omega), le_rfl, 0, 0, 0, Or.inl hf,
    e4, by simpa using K 4 (by omega), e5, by simpa using K 5 (by omega), ?_, le_rfl,
    c0, 0, tok, Or.inl hf, hy0, hy1, by simpa using N 0 (by omega), ?_, ?_, ?_, ?_, ?_, ht⟩
  · apply e_add_eq_zero_iff.mpr
    simp only [polyEval, prodE, List.foldr, List.foldl] at hc
    linear_combination hc
  · rw [show (256 : ℕ) = 2 ^ 8 by norm_num, B1.word_two_pow (by norm_num)]
    simpa using N 1 (by omega)
  · rw [hml]; simpa using N 2 (by omega)
  · rw [hml]; simpa using N 3 (by omega)
  · rw [hml]; simpa using N 4 (by omega)
  · rw [show (8 : ℕ) = 2 ^ 3 by norm_num, B1.word_two_pow (by norm_num)]
    simpa using N 5 (by omega)

/-! ## `verify_bus_gkr` -/

theorem tb_getD_range {f : ℕ → E} {n k : ℕ} (hk : k < n) : ((List.range n).map f).getD k 0 = f k := by
  simp [hk]
/-- The stream's end: the last slot's offset is the words' count. -/
theorem gkSl_off_end {depth : ℕ} {S : KeccakState} {xs : List E} {r : E × List E × List E} {sF : Fs}
    (hd1 : 1 ≤ depth) (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs r sF) :
    (gkSl S xs (depth % 2) (depth / 2)).2.2 = xs.length := by
  obtain ⟨-, -, hodd, hsteps, hend, -, -, -⟩ := gk_walk hrun
  have hpl := gkSl_point_len (gkSl0_point_len S xs (depth % 2) (by omega))
    (fun i hi => (hsteps i hi).1)
  have hE := congrArg List.length hend
  simp only [List.length_drop, List.length_nil] at hE
  rcases Nat.eq_zero_or_pos (depth / 2) with h0 | h0
  · obtain ⟨hok, hd8⟩ := hodd (by omega)
    have hl := congrArg List.length hd8
    rw [List.length_append, List.length_drop, List.length_drop, gkStepD_xs_length hok] at hl
    rw [h0, gkSl0_off] at hE ⊢
    simp only [show depth % 2 = 1 by omega, ↓reduceIte] at hE ⊢
    simp [gkRootSt] at hl
    omega
  · obtain ⟨hok, hdj⟩ := hsteps (depth / 2 - 1) (by omega)
    have hl := congrArg List.length hdj
    rw [List.length_append, List.length_drop, List.length_drop, gkStepD_xs_length hok,
      hpl _ (by omega), show depth / 2 - 1 + 1 = depth / 2 by omega] at hl
    have e := congrArg (fun p => p.2.2) (gkSl_succ S xs (depth % 2) (depth / 2 - 1))
    rw [show depth / 2 - 1 + 1 = depth / 2 by omega] at e
    simp only at e
    omega

/-- What `verify_bus_gkr` returns: the token `t'`, the cursor `cur` and a pointer to a buffer of
the layout `Lout` holding the values `vals`. -/
def VbgOut (t' cur : E) (vals rets : List E) (Lout : List (ℕ × List E)) : Prop :=
  ∃ b, rets = [t', cur, ofK (addressOfIndex b)] ∧ (b, vals) ∈ Lout

/-- `g^(6 (depth + 2))` as the guest computes it. -/
theorem tb_lsz (depth : ℕ) :
    gen ^ (6 * (depth + 2)) = sqE (sqE (gen ^ depth * word 4 0) * (gen ^ depth * word 4 0)) := by
  rw [sqE_pow6, show (4 : ℕ) = 2 ^ 2 by norm_num, B1.word_two_pow (by norm_num), ← pow_add, ← pow_mul]
  congr 1
  ring

/-- **`verify_bus_gkr`'s pinned condition holds at the honest pins** at the free reader: at
`1 ≤ depth ≤ 32`, an accepting run of `gkrPhase depth` from `⟨S, []⟩` reading `xs`, the words `xs`
at the cursor, the run's point at `zeta`, the memory defined at `g^depth` and `g^(32 - depth)` (the
range check) and holding the buffers' honest words (`vbgLay`, any token words `tl`, `tr`); it
returns the last slot's token, the cursor past `xs` and the leaves' buffer. -/
theorem vbgW_complete {rd : Reader} (hf : rd.free = true) {depth : ℕ} (hd1 : 1 ≤ depth)
    (hd : depth ≤ 32) {S : KeccakState} {xs : List E} {r : E × List E × List E} {sF : Fs}
    (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs r sF) {fs0 cur zeta tabs stream : E}
    {tl tr : ℕ → E} {eL eR eP eO eB eM eV eS : ℕ} (hx : ReadsAt rd cur xs)
    (hz : ReadsAt rd zeta r.2.1) (hm : MemLay rd (vbgLay depth S xs cur tl tr eL eR eP eO eB eM eV eS))
    (hr1 : ∃ w, LoadHolds rd.read (gen ^ depth) 0 w)
    (hr2 : ∃ w, LoadHolds rd.read (gen ^ (32 - depth)) 0 w) :
    VbgW rd fs0 cur (gen ^ depth) zeta tabs stream
      (vbgPinsAt depth eL eR eP eO eB eM eV eS (gkRootS S xs).squeeze.1)
      [tl depth, cur * gen ^ xs.length, ofK (addressOfIndex eV)] := by
  obtain ⟨hcnt, hx2, hodd, hsteps, -, -, hr, hplm⟩ := gk_walk hrun
  obtain ⟨hO, hB, hM, hV, hS⟩ := vbgLay_tab hm
  rw [hr] at hz
  -- the rest
  have htail : VbgTailW rd (gen ^ depth) zeta tabs stream
      (vbgPinsAt depth eL eR eP eO eB eM eV eS (gkRootS S xs).squeeze.1)
      [tl depth, cur * gen ^ xs.length, ofK (addressOfIndex eV)] := by
    have hsl := vbgLay_slot hm (k := depth / 2) (by omega) le_rfl
    unfold vbgSlotW at hsl
    rw [show 2 * (depth / 2) + depth % 2 = depth by omega, gkSl_off_end hd1 hrun] at hsl
    have hrw := vbgLay_row hm (k := depth / 2) (by omega) le_rfl
    rw [show depth / 2 + depth % 2 = (depth - 1) / 2 + 1 by omega] at hrw
    refine vbgTailW_complete hd1 hd ?_ ?_
      (fun j hj => gl_complete hf (by omega) (vbgLay_glM hrun hx hm hj)) (gkSl_inv S xs _ _).1
      (tbReadsAt_append.mp hsl).1 hplm (tbReadsAt_append.mp hrw).1 hz hV
    · rw [loadHolds_mul_gen_pow, Nat.add_zero]
      have := readsAt_get hB (k := depth) (by simp; omega)
      rwa [tb_getD_range (by omega)] at this
    · rw [loadHolds_mul_gen_pow, Nat.add_zero]
      have := readsAt_get hM (k := depth) (by simp; omega)
      rwa [tb_getD_range (by omega)] at this
  -- the tables
  have hSz : ∀ e ∈ vbgSizeStores (ofK (addressOfIndex eS)), LoadHolds rd.read e.1 e.2.1 e.2.2 := by
    intro e he
    obtain ⟨k, hk, he⟩ := List.mem_flatMap.mp he
    rw [List.mem_range] at hk
    have h1 := readsAt_get hS (k := k) (by simp [vbgSizesW]; omega)
    have h2 := readsAt_get hS (k := 33 + k) (by simp [vbgSizesW]; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simpa [vbgSizesW, List.getD_eq_getElem?_getD, List.getElem?_append_left, hk] using h1
    · simpa [vbgSizesW, List.getD_eq_getElem?_getD, List.getElem?_append_right, hk] using h2
  have hTab : ∀ e ∈ vbgTabs (ofK (addressOfIndex eO)) (ofK (addressOfIndex eB))
      (ofK (addressOfIndex eM)), LoadHolds rd.read e.1 e.2.1 e.2.2 := by
    intro e he
    obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp he
    rw [List.mem_range] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · have := readsAt_get hO (k := i + 1) (by simp; omega)
      rwa [tb_getD_range (by omega), ← vbgGw_eq (by omega)] at this
    · have := readsAt_get hB (k := i + 1) (by simp; omega)
      rwa [tb_getD_range (by omega), Nat.add_sub_cancel, ← vbgGw_eq (by omega)] at this
    · have := readsAt_get hM (k := i + 1) (by simp; omega)
      rwa [tb_getD_range (by omega), Nat.add_sub_cancel, ← vbgGw_eq (by omega)] at this
  have hsz := fun k (hk : k < 66) => readsAt_get hS (k := k) (by simp [vbgSizesW]; omega)
  have hg : ∀ k : ℕ, ((List.range 33).map fun k ↦ gen ^ (k % 2)).getD 0 0 = 1 ∧
      ((List.range 33).map fun k ↦ gen ^ ((k - 1) / 8)).getD 0 0 = 1 ∧
      ((List.range 33).map fun k ↦ gen ^ ((k - 1) / 2 % 4)).getD 0 0 = 1 := fun _ => by simp
  obtain ⟨w1, hw1⟩ := hr1
  obtain ⟨w2, hw2⟩ := hr2
  refine ⟨tb_lsz depth, storesV_iff.mpr ⟨hSz, gen ^ (32 - depth), w1, hw1, ?_, w2, hw2,
    rfl, ?_, rfl, ?_, xs.getD 0 0,
    readsAt_get hx (by omega), xs.getD 1 0, readsAt_get hx (by omega), (xs.getD 1 0)⁻¹,
    by rw [add_zero, mul_inv_cancel₀ hcnt], le_rfl, 0, 0, Or.inl hf,
    by simpa [(hg 0).1, vbgPinsAt] using readsAt_get hO (k := 0) (by simp),
    by simpa [(hg 0).2.1, vbgPinsAt] using readsAt_get hB (k := 0) (by simp),
    by simpa [(hg 0).2.2, vbgPinsAt] using readsAt_get hM (k := 0) (by simp),
    storesV_iff.mpr ⟨hTab, rfl, ?_, ?_, ?_, rfl, isInK_add (gen_pow_isInK _) glc_isInK_one,
      fun h0 => ?_, fun h1 => ?_⟩⟩⟩
  · rw [word_g32, ← pow_add]
    congr 1
    omega
  · show LoadHolds rd.read (ofK (addressOfIndex eS) * gen ^ depth) 0 (vbgSizesW.getD depth 0)
    rw [loadHolds_mul_gen_pow, Nat.add_zero]
    exact hsz depth (by omega)
  · show LoadHolds rd.read (ofK (addressOfIndex eS) * gen ^ depth) 33 (vbgSizesW.getD (depth + 33) 0)
    rw [loadHolds_mul_gen_pow]
    exact hsz (depth + 33) (by omega)
  · show LoadHolds rd.read (ofK (addressOfIndex eO) * gen ^ depth) 0 (gen ^ (depth % 2))
    rw [loadHolds_mul_gen_pow, Nat.add_zero]
    have := readsAt_get hO (k := depth) (by simp; omega)
    rwa [tb_getD_range (by omega)] at this
  · show word 4 0 = gen ^ (2 - depth % 2) * gen ^ (depth % 2)
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, B1.word_two_pow (by norm_num), ← pow_add]
    congr 1
    omega
  · show ofK (addressOfIndex eL) * gen ^ (6 * (2 - depth % 2)) =
      ofK (addressOfIndex eL) * sqE (sqE (gen ^ (2 - depth % 2)) * gen ^ (2 - depth % 2))
    rw [sqE_pow6, ← pow_mul, Nat.mul_comm]
  · -- an even depth
    change gen ^ (depth % 2) + 1 = 0 at h0
    have hsh : depth % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one depth with h | h
      · exact h
      · exfalso
        rw [h, pow_one] at h0
        have := gen_pow_inj (a := 1) (b := 0) (by omega) (by omega)
          ((pow_one gen).trans ((e_add_eq_zero_iff.mp h0).trans (pow_zero gen).symm))
        omega
    rw [hsh] at hsteps
    obtain ⟨hok, hd0⟩ := hsteps 0 (by omega)
    change (gkD S xs 0 0).Ok (gkRootS S xs) (gkRootSt xs) 2 at hok
    have hk := readsAt_drop hx hd0
    change ReadsAt rd (cur * gen ^ 2) ((gkD S xs 0 0).ch0 ++ ((gkD S xs 0 0).ch1 ++
      (gkD S xs 0 0).ch2)) at hk
    have hsl := vbgLay_slot hm (k := 1) (by omega) (by omega)
    have hrw := vbgLay_row hm (k := 1) (by omega) (by omega)
    rw [hsh] at hsl hrw
    have hp : (gkSl S xs 0 1).2.1.point ++ List.replicate 0 0 =
        [((gkD S xs 0 0).sb (gkRootS S xs) (gkRootSt xs)).squeeze.1,
          ((gkD S xs 0 0).sb (gkRootS S xs) (gkRootSt xs)).squeeze.2.squeeze.1] := rfl
    rw [hp] at hrw
    obtain ⟨-, -, h0l, h1l, h2l, hchk⟩ := hok
    have hnxt : (vbgPinsAt depth eL eR eP eO eB eM eV eS (gkRootS S xs).squeeze.1).nxt =
        ofK (addressOfIndex eL) * gen ^ 12 := by
      show ofK (addressOfIndex eL) * gen ^ (6 * (2 - depth % 2)) = _
      rw [hsh]
    refine vbgFourW_complete hf (by simpa using h0l) (by simpa using h1l) (by simpa using h2l) hk hchk
      ?_ ?_ (by rw [hnxt]; exact hsl) htail
    · have := hrw 0 (by simp)
      rw [loadHolds_mul_gen_pow] at this
      exact this
    · have := hrw 1 (by simp)
      rw [loadHolds_mul_gen_pow] at this
      exact this
  · -- an odd depth
    change gen ^ (depth % 2) + 1 ≠ 0 at h1
    have hsh : depth % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one depth with h | h
      · rw [h, pow_zero] at h1
        exact absurd (e_add_self 1) h1
      · exact h
    obtain ⟨hok, hd2⟩ := hodd hsh
    have hk := readsAt_drop hx hd2
    change ReadsAt rd (cur * gen ^ 2) ((gkOdd xs).ch0 ++ ((gkOdd xs).ch1 ++ (gkOdd xs).ch2)) at hk
    have hsl := vbgLay_slot hm (k := 0) (by omega) (by omega)
    have hrw := vbgLay_row hm (k := 0) (by omega) (by omega)
    rw [hsh] at hsl hrw
    have hp : (gkSl S xs 1 0).2.1.point ++ List.replicate 1 0 =
        [((gkOdd xs).sb (gkRootS S xs) (gkRootSt xs)).squeeze.1, 0] := rfl
    rw [hp] at hrw
    obtain ⟨-, -, h0l, h1l, h2l, hchk⟩ := hok
    have hnxt : (vbgPinsAt depth eL eR eP eO eB eM eV eS (gkRootS S xs).squeeze.1).nxt =
        ofK (addressOfIndex eL) * gen ^ 6 := by
      show ofK (addressOfIndex eL) * gen ^ (6 * (2 - depth % 2)) = _
      rw [hsh]
    refine vbgTwoW_complete hf (by simpa using h0l) (by simpa using h1l) (by simpa using h2l) hk hchk
      ?_ ?_ (by rw [hnxt]; exact hsl) htail
    · have := hrw 0 (by simp)
      rw [loadHolds_mul_gen_pow] at this
      exact this
    · have := hrw 1 (by simp)
      rw [loadHolds_mul_gen_pow] at this
      exact this

/-- **`verify_bus_gkr` is complete** at the free reader (`vbgW_complete`'s hypotheses): it returns
the last slot's token, the cursor past `xs` and the leaves' buffer. -/
theorem verify_bus_gkr_complete {rd : Reader} (hf : rd.free = true) {depth : ℕ} (hd1 : 1 ≤ depth)
    (hd : depth ≤ 32) {S : KeccakState} {xs : List E} {r : E × List E × List E} {sF : Fs}
    (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs r sF) {fs0 cur zeta tabs stream : E}
    {tl tr : ℕ → E} {eL eR eP eO eB eM eV eS : ℕ} (hx : ReadsAt rd cur xs)
    (hz : ReadsAt rd zeta r.2.1) (hm : MemLay rd (vbgLay depth S xs cur tl tr eL eR eP eO eB eM eV eS))
    (hr1 : ∃ w, LoadHolds rd.read (gen ^ depth) 0 w)
    (hr2 : ∃ w, LoadHolds rd.read (gen ^ (32 - depth)) 0 w) :
    coreProgram.Rel rd fn_idx% «verify_bus_gkr» [fs0, cur, gen ^ depth, zeta, tabs, stream]
      [tl depth, cur * gen ^ xs.length, ofK (addressOfIndex eV)] :=
  vbgW_rel ((vbgW_iff _ _ _ _ _ _ _ _ _).mpr (vbgW_complete (fs0 := fs0) (tabs := tabs)
    (stream := stream) hf hd1 hd hrun hx hz hm hr1 hr2))

/-- `verify_bus_gkr_complete`'s returns as `VbgOut`. -/
theorem vbgOut_mk {t' cur : E} {vals : List E} {Lout : List (ℕ × List E)} {b : ℕ}
    (h : (b, vals) ∈ Lout) : VbgOut t' cur vals [t', cur, ofK (addressOfIndex b)] Lout :=
  ⟨b, rfl, h⟩

end
end LeanVM.Guest.B1.Tables
