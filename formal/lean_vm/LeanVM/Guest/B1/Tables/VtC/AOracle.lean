/-
  LeanVM.Guest.B1.Tables.VtC.AOracle

  `verify_tables`' honest oracle, explicitly: a table of the values it answers.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.ADefs
public import LeanVM.Guest.B1.Fs.Templates
public import LeanVM.Guest.B1.Bits.GrindFwd
public import LeanVM.Guest.B1.Fs.SpecWords
public import LeanVM.Guest.B1.KeccakExact.Vt
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_tables»

/-!
# The honest oracle

`vtWKeys`: the values the oracle answers (the allocations, the padding weights' returns, `plus_one_run`'s,
`g^n`, the framework's index MLEs, the selectors' returns, the challenges, the grind's cell and windows,
the bytecode share's slot point, cursors and claims), each at its position (`vtWKeys_all`, by the
kernel). `vtWVals H B`: their honest words, aligned. `vtW H B`: the oracle, the word of a value's position
in the table; elsewhere `vtPermW H`, the challenge and second cells of the Fiat-Shamir permutations (`vtChains`):
chain `k` absorbs `H.vtMsg k` from `H.vtS k` in blocks of four (`msgSponges`), each permutation writing its
sponge's output's cells; `0` past them.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (blockSel)

@[expose] public section

/-- The push side's selector return values. -/
def vtSelKP (i : ℕ) : ℕ := vtSelE (vtPushSel.getD i default).2.2.1 (vtPushSel.getD i default).2.2.2.1

/-- The count side's selector return values. -/
def vtSelKC (i : ℕ) : ℕ :=
  vtSelE (vtCountSel.getD i default).2.2.1 (vtCountSel.getD i default).2.2.2.1

/-- `l.idxOf x` by the recursor, comparing by `Nat.beq`: what the kernel evaluates fast. -/
noncomputable def idxOfR (l : List ℕ) (x : ℕ) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ) 0 (fun y _ r ↦ Bool.rec (Nat.succ r) 0 (Nat.beq y x)) l

theorem idxOfR_eq (l : List ℕ) (x : ℕ) : idxOfR l x = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.idxOf_cons, ← ih]
    show Bool.rec (motive := fun _ ↦ ℕ) (Nat.succ (idxOfR l x)) 0 (Nat.beq y x) = _
    cases h : Nat.beq y x
    · have : (y == x) = false := h
      rw [this]; rfl
    · have : (y == x) = true := h
      rw [this]; rfl

/-- The bytecode share's values: its second permutation's challenge and the three `opening_tail_round`
calls' cursors, claims and challenges. -/
def vtBcKeys : List ℕ :=
  [val% «verify_tables» "nxt[0]@2", val% «verify_tables» "cursor@2", val% «verify_tables» "bc_claim@2",
    val% «verify_tables» "bc_r@1", val% «verify_tables» "cursor@3", val% «verify_tables» "bc_claim@3",
    val% «verify_tables» "bc_r@2", val% «verify_tables» "cursor@4", val% «verify_tables» "bc_claim@4",
    val% «verify_tables» "bc_r@3"]

/-- **The values the oracle answers.** -/
def vtWKeys : List ℕ :=
  vtAllocVars ++ ((List.range 6).flatMap fun t ↦ [vtPadV t, vtPadV t + 1, vtPadV t + 2]) ++
    [val% «verify_tables» "zeta1_done", val% «verify_tables» "g_zc_n", val% «verify_tables» "coord_val@1",
      val% «verify_tables» "coord_val@2"] ++
    ((List.range 3).flatMap fun b ↦ [vtFwW b + 10, vtFwW b + 11]) ++
    ((List.range 38).flatMap fun i ↦ [vtSelKP i, vtSelKP i + 1]) ++
    ((List.range 32).flatMap fun i ↦ [vtSelKC i, vtSelKC i + 1]) ++
    [val% «verify_tables» "nxt[0]@3", val% «verify_tables» "nxt[0]@58", val% «verify_tables» "nxt[1]@3",
      val% «verify_tables» "col_evals[105]"] ++
    (List.range (gcW vtXiBits + 1)).map ((val% «verify_tables» "wins[0]") + ·) ++ vtBcKeys

/-- The `ξ` grind's second output cell: its nonce permutation's lanes `2` and `3`. -/
def VtHonest.gcell (H : VtHonest) : E := powCell (H.sB.nonceState H.nc)

/-- The bytecode share's honest values: the slot point, the stream cursor past each round, the
slot sumcheck's claims. -/
noncomputable def vtBcVals (H : VtHonest) (B : VtBases) : List E :=
  let c := ofK (addressOfIndex B.cur)
  let cl := fun j ↦ (bcRec (bcS0 H.s1 H.bcW) (H.bcW.getD 0 0) (bcWs H.bcW) j).2
  [H.slots.getD 0 0, c * gen ^ 9, cl 2, H.slots.getD 1 0, c * gen ^ 11, cl 3, H.slots.getD 2 0,
    c * gen ^ 13, cl 4, H.slots.getD 3 0]

/-- **Their honest words.** -/
noncomputable def vtWVals (H : VtHonest) (B : VtBases) : List E :=
  (H.ownB B).map (fun b ↦ ofK (addressOfIndex b)) ++
    ((List.range 6).flatMap fun t ↦ [paddingWeight (H.point.take (H.τ t)) (vtRw H.rows t),
      PadLead (H.τ t) (vtRw H.rows t), PadRest (H.τ t) (vtRw H.rows t)]) ++
    [0, gen ^ H.n, indexMle (H.point.take H.lm), indexMle (H.point.take 19)] ++
    ((List.range 3).flatMap fun b ↦ [blockSel (vtSizesP H.lm H.τ) H.μ b H.point,
      gen ^ H.offP.getD b 0]) ++
    ((List.range 38).flatMap fun i ↦ [blockSel (vtSizesP H.lm H.τ) H.μ (3 + i) H.point,
      gen ^ H.offP.getD (3 + i) 0]) ++
    ((List.range 32).flatMap fun i ↦ [blockSel (vtSizesC H.τ) H.μ i H.point,
      gen ^ H.offC.getD i 0]) ++ [H.ξ, H.rm, H.gcell, indexMle (H.pts.reverse.take (H.τ 5))] ++
    (List.range (gcW vtXiBits + 1)).map (gcWin vtXiBits H.gcell) ++ vtBcVals H B

/-- The states `verify_tables`' chains start from: the one its token parameter names, the one after the slot
sumcheck's last round (which the last `opening_tail_round` returns), the one after the table sumcheck's rounds
(which its last round record holds). -/
noncomputable def VtHonest.vtS (H : VtHonest) : ℕ → KeccakState
  | 0 => H.S
  | 1 => (bcRec (bcS0 H.s1 H.bcW) H.share (bcWs H.bcW) busBits).1.state
  | _ => H.s2.state

/-- The scalars each chain absorbs, with their tags: the four framework words and the share's first three; the
bytecode's value and `ξ`'s grind's nonce; the evaluations the proof sends. -/
noncomputable def VtHonest.vtMsg (H : VtHonest) : ℕ → List (E × ℕ)
  | 0 => (H.xs4 ++ H.bcW.take 3).map (·, dsObserve)
  | 1 => [(H.bv, dsObserve), (H.nc, dsPowNonce)]
  | _ => H.sentW.map (·, dsObserve)

/-- Permutation `m` of chains of the lengths `ls`, in order: its chain and its index there. -/
def chainIdx : List ℕ → ℕ → ℕ × ℕ
  | [], m => (0, m)
  | l :: ls, m => if m < l then (0, m) else ((chainIdx ls (m - l)).1 + 1, (chainIdx ls (m - l)).2)

/-- The sponge permutation `m` of `vtChains` permutes. -/
noncomputable def VtHonest.vtSp (H : VtHonest) (m : ℕ) : Fs :=
  let r := chainIdx (vtChains.map List.length) m
  (msgSponges (H.vtS r.1) (H.vtMsg r.1)).getD r.2 ⟨H.vtS r.1, []⟩

/-- The permutations' challenge and second cells, in order. -/
noncomputable def vtPermKeys : List ℕ := vtChains.flatten.flatMap fun p ↦ [p.c.idx, p.d.idx]

/-- Their honest words: each sponge's output's cells. -/
noncomputable def vtPermVals (H : VtHonest) : List E :=
  (List.range vtChains.flatten.length).flatMap fun m ↦ [challengeOf (H.vtSp m).perm, powCell (H.vtSp m).perm]

/-- **The permutations' words**: at a challenge or second cell its honest word, `0` elsewhere. -/
noncomputable def vtPermW (H : VtHonest) (i : ℕ) : E := (vtPermVals H).getD (vtPermKeys.idxOf i) 0

/-- **The honest oracle**: the table's word, or the permutations'. -/
noncomputable def vtW (H : VtHonest) (B : VtBases) (i : ℕ) : E :=
  (vtWVals H B).getD (vtWKeys.idxOf i) (vtPermW H i)

theorem getD_flatMap_const' {α : Type} {S : ℕ} (d : α) (f : ℕ → List α)
    (hf : ∀ i, (f i).length = S) :
    ∀ (m i k : ℕ), i < m → k < S →
      ((List.range m).flatMap f).getD (S * i + k) d = (f i).getD k d
  | 0, _, _, hi, _ => absurd hi (by omega)
  | m + 1, i, k, hi, hk => by
    rw [List.range_succ, List.flatMap_append]
    have hlen : ((List.range m).flatMap f).length = S * m := by
      rw [List.length_flatMap]
      simp [hf, List.sum_replicate, Nat.mul_comm]
    rcases Nat.lt_or_ge i m with h | h
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; nlinarith)]
      exact getD_flatMap_const' d f hf m i k h hk
    · obtain rfl : i = m := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen]
      simp

theorem getD_append_len {α : Type} {A rest : List α} {n k : ℕ} {d : α} (h : A.length = n) :
    (A ++ rest).getD (n + k) d = rest.getD k d := by
  rw [List.getD_append_right _ _ _ _ (by omega), h, Nat.add_sub_cancel_left]

theorem flatMap_len {α : Type} {S : ℕ} (m : ℕ) (f : ℕ → List α) (hf : ∀ i, (f i).length = S) :
    ((List.range m).flatMap f).length = S * m := by
  rw [List.length_flatMap]; simp [hf, List.sum_replicate, Nat.mul_comm]


section
variable (H : VtHonest) (B : VtBases)

theorem vtWVals_split :
    vtWVals H B = (H.ownB B).map (fun b ↦ ofK (addressOfIndex b)) ++
      (((List.range 6).flatMap fun t ↦ [paddingWeight (H.point.take (H.τ t)) (vtRw H.rows t),
      PadLead (H.τ t) (vtRw H.rows t), PadRest (H.τ t) (vtRw H.rows t)]) ++
      ([0, gen ^ H.n, indexMle (H.point.take H.lm), indexMle (H.point.take 19)] ++
      (((List.range 3).flatMap fun b ↦ [blockSel (vtSizesP H.lm H.τ) H.μ b H.point,
      gen ^ H.offP.getD b 0]) ++
      (((List.range 38).flatMap fun i ↦ [blockSel (vtSizesP H.lm H.τ) H.μ (3 + i) H.point,
      gen ^ H.offP.getD (3 + i) 0]) ++
      (((List.range 32).flatMap fun i ↦ [blockSel (vtSizesC H.τ) H.μ i H.point,
      gen ^ H.offC.getD i 0]) ++ ([H.ξ, H.rm, H.gcell, indexMle (H.pts.reverse.take (H.τ 5))] ++
    ((List.range (gcW vtXiBits + 1)).map (gcWin vtXiBits H.gcell) ++ vtBcVals H B))))))) := by
  simp only [vtWVals, List.append_assoc]

/-- Where the oracle's keys sit, by one kernel evaluation of `vtWKeys`. -/
private theorem vtWKeys_all :
    (∀ j < 95, vtWKeys.idxOf (vtAllocVars.getD j 0) = j) ∧
    (∀ t < 6, vtWKeys.idxOf (vtPadV t) = 95 + 3 * t ∧
    vtWKeys.idxOf (vtPadV t + 1) = 95 + (3 * t + 1) ∧
    vtWKeys.idxOf (vtPadV t + 2) = 95 + (3 * t + 2)) ∧
    (vtWKeys.idxOf (val% «verify_tables» "zeta1_done") = 113 ∧ vtWKeys.idxOf (val% «verify_tables» "g_zc_n") = 114 ∧
    vtWKeys.idxOf (val% «verify_tables» "coord_val@1") = 115 ∧ vtWKeys.idxOf (val% «verify_tables» "coord_val@2") = 116) ∧
    (∀ b < 3, vtWKeys.idxOf (vtFwW b + 10) = 117 + 2 * b ∧
    vtWKeys.idxOf (vtFwW b + 11) = 117 + (2 * b + 1)) ∧
    (∀ i < 38, vtWKeys.idxOf (vtSelKP i) = 123 + 2 * i ∧
    vtWKeys.idxOf (vtSelKP i + 1) = 123 + (2 * i + 1)) ∧
    (∀ i < 32, vtWKeys.idxOf (vtSelKC i) = 199 + 2 * i ∧
    vtWKeys.idxOf (vtSelKC i + 1) = 199 + (2 * i + 1)) ∧
    vtWKeys.idxOf (val% «verify_tables» "nxt[0]@3") = 263 ∧ vtWKeys.idxOf (val% «verify_tables» "nxt[0]@58") = 264 ∧
    vtWKeys.idxOf (val% «verify_tables» "nxt[1]@3") = 265 ∧ vtWKeys.idxOf (val% «verify_tables» "col_evals[105]") = 266 ∧
    (∀ j ≤ gcW vtXiBits, vtWKeys.idxOf ((val% «verify_tables» "wins[0]") + j) = 267 + j) := by
  simp only [← idxOfR_eq]; decide +kernel

/-- Where the bytecode share's keys sit. -/
private theorem vtWKeys_bc :
    vtWKeys.idxOf (val% «verify_tables» "nxt[0]@2") = 268 + gcW vtXiBits + 0 ∧
    vtWKeys.idxOf (val% «verify_tables» "cursor@2") = 268 + gcW vtXiBits + 1 ∧
    vtWKeys.idxOf (val% «verify_tables» "bc_claim@2") = 268 + gcW vtXiBits + 2 ∧
    vtWKeys.idxOf (val% «verify_tables» "bc_r@1") = 268 + gcW vtXiBits + 3 ∧
    vtWKeys.idxOf (val% «verify_tables» "cursor@3") = 268 + gcW vtXiBits + 4 ∧
    vtWKeys.idxOf (val% «verify_tables» "bc_claim@3") = 268 + gcW vtXiBits + 5 ∧
    vtWKeys.idxOf (val% «verify_tables» "bc_r@2") = 268 + gcW vtXiBits + 6 ∧
    vtWKeys.idxOf (val% «verify_tables» "cursor@4") = 268 + gcW vtXiBits + 7 ∧
    vtWKeys.idxOf (val% «verify_tables» "bc_claim@4") = 268 + gcW vtXiBits + 8 ∧
    vtWKeys.idxOf (val% «verify_tables» "bc_r@3") = 268 + gcW vtXiBits + 9 := by
  simp only [← idxOfR_eq]; decide +kernel

theorem ownB_map_length : ((H.ownB B).map (fun b ↦ ofK (addressOfIndex b))).length = 95 := by
  simp [VtHonest.ownB, VtHonest.sizes, VtHonest.shSizes, LeanVM.Guest.Memory.length_bases]

/-- The oracle's table's length. -/
private theorem vtWVals_length : (vtWVals H B).length = 268 + gcW vtXiBits + 10 := by
  rw [vtWVals_split]
  simp only [List.length_append, ownB_map_length H B, List.length_cons, List.length_nil, List.length_map,
    List.length_range, vtBcVals]
  rw [flatMap_len (S := 3) 6 _ (by intro; rfl), flatMap_len (S := 2) 3 _ (by intro; rfl),
    flatMap_len (S := 2) 38 _ (by intro; rfl), flatMap_len (S := 2) 32 _ (by intro; rfl)]
  omega

/-- The oracle at a key at position `N` of the table. -/
theorem vtW_key {i N : ℕ} (hi : vtWKeys.idxOf i = N) (hN : N < 268 + gcW vtXiBits + 10 := by omega) :
    vtW H B i = (vtWVals H B).getD N 0 := by
  rw [vtW, hi, List.getD_eq_getElem _ _ (by rw [vtWVals_length]; exact hN),
    List.getD_eq_getElem _ _ (by rw [vtWVals_length]; exact hN)]

/-- **The oracle past the keys**: the permutations' words. -/
theorem vtW_perm {i : ℕ} (hi : 268 + gcW vtXiBits + 10 ≤ vtWKeys.idxOf i) : vtW H B i = vtPermW H i := by
  rw [vtW, List.getD_eq_default _ _ (by rw [vtWVals_length]; exact hi)]

/-- The oracle at an allocation: the allocator's pointer. -/
theorem vtW_alloc {j : ℕ} (hj : j < 95) :
    vtW H B (vtAllocVars.getD j 0) = ofK (addressOfIndex ((H.ownB B).getD j 0)) := by
  rw [vtW_key H B (vtWKeys_all.1 j hj), vtWVals_split, List.getD_append _ _ _ _
    (by rw [ownB_map_length]; exact hj), List.getD_eq_getElem _ _ (by rw [ownB_map_length]; exact hj),
    List.getD_eq_getElem _ _ (by
      simp [VtHonest.ownB, VtHonest.sizes, VtHonest.shSizes, LeanVM.Guest.Memory.length_bases]; omega)]
  simp

/-- The oracle at a padding weight's returns. -/
theorem vtW_pad {t : ℕ} (ht : t < 6) :
    vtW H B (vtPadV t) = paddingWeight (H.point.take (H.τ t)) (vtRw H.rows t) ∧
      vtW H B (vtPadV t + 1) = PadLead (H.τ t) (vtRw H.rows t) ∧
      vtW H B (vtPadV t + 2) = PadRest (H.τ t) (vtRw H.rows t) := by
  obtain ⟨k0, k1, k2⟩ := vtWKeys_all.2.1 t ht
  have e : ∀ c < 3, (vtWVals H B).getD (95 + (3 * t + c)) 0 =
      [paddingWeight (H.point.take (H.τ t)) (vtRw H.rows t), PadLead (H.τ t) (vtRw H.rows t),
        PadRest (H.τ t) (vtRw H.rows t)].getD c 0 := fun c hc ↦ by
    rw [vtWVals_split, getD_append_len (ownB_map_length H B),
      List.getD_append _ _ _ _ (by rw [flatMap_len (S := 3) _ _ (fun _ ↦ rfl)]; omega)]
    exact getD_flatMap_const' (S := 3) 0 _ (fun _ ↦ rfl) 6 t c ht hc
  refine ⟨?_, ?_, ?_⟩
  · rw [vtW_key H B k0]; simpa using e 0 (by norm_num)
  · rw [vtW_key H B k1]; simpa using e 1 (by norm_num)
  · rw [vtW_key H B k2]; simpa using e 2 (by norm_num)

/-- The oracle at `zeta1_done`, `g_zc_n` and the framework's index MLEs. -/
theorem vtW_misc :
    vtW H B (val% «verify_tables» "zeta1_done") = 0 ∧ vtW H B (val% «verify_tables» "g_zc_n") = gen ^ H.n ∧
      vtW H B (val% «verify_tables» "coord_val@1") = indexMle (H.point.take H.lm) ∧
      vtW H B (val% «verify_tables» "coord_val@2") = indexMle (H.point.take 19) := by
  obtain ⟨k0, k1, k2, k3⟩ := vtWKeys_all.2.2.1
  have e : ∀ k < 4, (vtWVals H B).getD (95 + (18 + k)) 0 =
      [0, gen ^ H.n, indexMle (H.point.take H.lm), indexMle (H.point.take 19)].getD k 0 := fun k hk ↦ by
    rw [vtWVals_split, getD_append_len (ownB_map_length H B),
      getD_append_len (flatMap_len (S := 3) _ _ (fun _ ↦ rfl)),
      List.getD_append _ _ _ _ (by simp; omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [vtW_key H B k0]; simpa using e 0 (by norm_num)
  · rw [vtW_key H B k1]; simpa using e 1 (by norm_num)
  · rw [vtW_key H B k2]; simpa using e 2 (by norm_num)
  · rw [vtW_key H B k3]; simpa using e 3 (by norm_num)

/-- The oracle at a framework selector's returns. -/
theorem vtW_fw {b : ℕ} (hb : b < 3) :
    vtW H B (vtFwW b + 10) = blockSel (vtSizesP H.lm H.τ) H.μ b H.point ∧
      vtW H B (vtFwW b + 11) = gen ^ H.offP.getD b 0 := by
  obtain ⟨k0, k1⟩ := vtWKeys_all.2.2.2.1 b hb
  have e : ∀ c < 2, (vtWVals H B).getD (95 + (18 + (4 + (2 * b + c)))) 0 =
      [blockSel (vtSizesP H.lm H.τ) H.μ b H.point, gen ^ H.offP.getD b 0].getD c 0 := fun c hc ↦ by
    rw [vtWVals_split, getD_append_len (ownB_map_length H B),
      getD_append_len (flatMap_len (S := 3) _ _ (fun _ ↦ rfl)), getD_append_len (by rfl),
      List.getD_append _ _ _ _ (by rw [flatMap_len (S := 2) _ _ (fun _ ↦ rfl)]; omega)]
    exact getD_flatMap_const' (S := 2) 0 _ (fun _ ↦ rfl) 3 b c hb hc
  exact ⟨by rw [vtW_key H B k0, show 117 + 2 * b = 95 + (18 + (4 + (2 * b + 0))) by omega, e 0 (by norm_num)]; rfl,
    by rw [vtW_key H B k1, show 117 + (2 * b + 1) = 95 + (18 + (4 + (2 * b + 1))) by omega, e 1 (by norm_num)]; rfl⟩

/-- The oracle at a push selector's returns. -/
theorem vtW_push {i : ℕ} (hi : i < 38) :
    vtW H B (vtSelKP i) = blockSel (vtSizesP H.lm H.τ) H.μ (3 + i) H.point ∧
      vtW H B (vtSelKP i + 1) = gen ^ H.offP.getD (3 + i) 0 := by
  obtain ⟨k0, k1⟩ := vtWKeys_all.2.2.2.2.1 i hi
  have e : ∀ c < 2, (vtWVals H B).getD (95 + (18 + (4 + (6 + (2 * i + c))))) 0 =
      [blockSel (vtSizesP H.lm H.τ) H.μ (3 + i) H.point, gen ^ H.offP.getD (3 + i) 0].getD c 0 :=
    fun c hc ↦ by
    rw [vtWVals_split, getD_append_len (ownB_map_length H B),
      getD_append_len (flatMap_len (S := 3) _ _ (fun _ ↦ rfl)), getD_append_len (by rfl),
      getD_append_len (flatMap_len (S := 2) _ _ (fun _ ↦ rfl)),
      List.getD_append _ _ _ _ (by rw [flatMap_len (S := 2) _ _ (fun _ ↦ rfl)]; omega)]
    exact getD_flatMap_const' (S := 2) 0 _ (fun _ ↦ rfl) 38 i c hi hc
  exact ⟨by rw [vtW_key H B k0, show 123 + 2 * i = 95 + (18 + (4 + (6 + (2 * i + 0)))) by omega, e 0 (by norm_num)]; rfl,
    by rw [vtW_key H B k1, show 123 + (2 * i + 1) = 95 + (18 + (4 + (6 + (2 * i + 1)))) by omega, e 1 (by norm_num)]; rfl⟩

/-- The oracle at a count selector's returns. -/
theorem vtW_count {i : ℕ} (hi : i < 32) :
    vtW H B (vtSelKC i) = blockSel (vtSizesC H.τ) H.μ i H.point ∧
      vtW H B (vtSelKC i + 1) = gen ^ H.offC.getD i 0 := by
  obtain ⟨k0, k1⟩ := vtWKeys_all.2.2.2.2.2.1 i hi
  have e : ∀ c < 2, (vtWVals H B).getD (95 + (18 + (4 + (6 + (76 + (2 * i + c)))))) 0 =
      [blockSel (vtSizesC H.τ) H.μ i H.point, gen ^ H.offC.getD i 0].getD c 0 := fun c hc ↦ by
    rw [vtWVals_split, getD_append_len (ownB_map_length H B),
      getD_append_len (flatMap_len (S := 3) _ _ (fun _ ↦ rfl)), getD_append_len (by rfl),
      getD_append_len (flatMap_len (S := 2) _ _ (fun _ ↦ rfl)),
      getD_append_len (flatMap_len (S := 2) _ _ (fun _ ↦ rfl)),
      List.getD_append _ _ _ _ (by rw [flatMap_len (S := 2) _ _ (fun _ ↦ rfl)]; omega)]
    exact getD_flatMap_const' (S := 2) 0 _ (fun _ ↦ rfl) 32 i c hi hc
  exact ⟨by rw [vtW_key H B k0, show 199 + 2 * i = 95 + (18 + (4 + (6 + (76 + (2 * i + 0))))) by omega, e 0 (by norm_num)]; rfl,
    by rw [vtW_key H B k1, show 199 + (2 * i + 1) = 95 + (18 + (4 + (6 + (76 + (2 * i + 1))))) by omega,
      e 1 (by norm_num)]; rfl⟩

/-- The oracle's tail block: the challenges, the grind's cell, `KECCAK`'s row index and the grind's windows. -/
private theorem vtW_tail (c : ℕ) : (vtWVals H B).getD (95 + (18 + (4 + (6 + (76 + (64 + c)))))) 0 =
    ([H.ξ, H.rm, H.gcell, indexMle (H.pts.reverse.take (H.τ 5))] ++
      ((List.range (gcW vtXiBits + 1)).map (gcWin vtXiBits H.gcell) ++ vtBcVals H B)).getD c 0 := by
  rw [vtWVals_split, getD_append_len (ownB_map_length H B),
    getD_append_len (flatMap_len (S := 3) _ _ (fun _ ↦ rfl)), getD_append_len (by rfl),
    getD_append_len (flatMap_len (S := 2) _ _ (fun _ ↦ rfl)),
    getD_append_len (flatMap_len (S := 2) _ _ (fun _ ↦ rfl)),
    getD_append_len (flatMap_len (S := 2) _ _ (fun _ ↦ rfl))]

/-- The oracle at the batching challenge's cell and the public input's challenge's cell. -/
theorem vtW_chal :
    vtW H B (val% «verify_tables» "nxt[0]@3") = H.ξ ∧ vtW H B (val% «verify_tables» "nxt[0]@58") = H.rm := by
  obtain ⟨k0, k1, -⟩ := vtWKeys_all.2.2.2.2.2.2
  exact ⟨by rw [vtW_key H B k0, vtW_tail H B 0]; rfl, by rw [vtW_key H B k1, vtW_tail H B 1]; rfl⟩

/-- The oracle at the `ξ` grind's second cell, at `KECCAK`'s row index and at the grind's windows. -/
theorem vtW_grind :
    vtW H B (val% «verify_tables» "nxt[1]@3") = H.gcell ∧
    vtW H B (val% «verify_tables» "col_evals[105]") = indexMle (H.pts.reverse.take (H.τ 5)) ∧
    ∀ j ≤ gcW vtXiBits, vtW H B ((val% «verify_tables» "wins[0]") + j) = gcWin vtXiBits H.gcell j := by
  obtain ⟨-, -, k2, k3, kw⟩ := vtWKeys_all.2.2.2.2.2.2
  refine ⟨by rw [vtW_key H B k2, vtW_tail H B 2]; rfl, by rw [vtW_key H B k3, vtW_tail H B 3]; rfl, fun j hj ↦ ?_⟩
  rw [vtW_key H B (kw j hj), show 267 + j = 95 + (18 + (4 + (6 + (76 + (64 + (4 + j)))))) by omega, vtW_tail H B (4 + j),
    List.getD_append_right _ _ _ _ (by simp), List.getD_append _ _ _ _ (by simp; omega)]
  simp only [List.length_cons, List.length_nil, show 4 + j - (0 + 1 + 1 + 1 + 1) = j by omega,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : j < gcW vtXiBits + 1),
    Option.map_some, Option.getD_some]

/-- **The grind passes at the oracle's cell**: the honest nonce's permutation's lane `2` has its low `vtXiBits`
bits zero. -/
theorem vtW_pow (h : H.Ok) :
    ((vtW H B (val% «verify_tables» "nxt[1]@3")).limb 0).lane.toNat % 2 ^ vtXiBits = 0 := by
  rw [(vtW_grind H B).1]
  exact (grindOk_iff vtXiBits_ne H.nc).1 (vt_spec h).2.1

private theorem vtW_bcAt (c : ℕ) : (vtWVals H B).getD (268 + gcW vtXiBits + c) 0 = (vtBcVals H B).getD c 0 := by
  rw [show 268 + gcW vtXiBits + c = 95 + (18 + (4 + (6 + (76 + (64 + (4 + ((gcW vtXiBits + 1) + c))))))) by omega,
    vtW_tail H B, List.getD_append_right _ _ _ _ (by simp), List.getD_append_right _ _ _ _ (by simp)]
  congr 1
  simp

/-- **The oracle at the bytecode share's values.** -/
theorem vtW_bc :
    vtW H B (val% «verify_tables» "nxt[0]@2") = H.slots.getD 0 0 ∧
    vtW H B (val% «verify_tables» "cursor@2") = ofK (addressOfIndex B.cur) * gen ^ 9 ∧
    vtW H B (val% «verify_tables» "bc_claim@2") = (bcRec (bcS0 H.s1 H.bcW) (H.bcW.getD 0 0) (bcWs H.bcW) 2).2 ∧
    vtW H B (val% «verify_tables» "bc_r@1") = H.slots.getD 1 0 ∧
    vtW H B (val% «verify_tables» "cursor@3") = ofK (addressOfIndex B.cur) * gen ^ 11 ∧
    vtW H B (val% «verify_tables» "bc_claim@3") = (bcRec (bcS0 H.s1 H.bcW) (H.bcW.getD 0 0) (bcWs H.bcW) 3).2 ∧
    vtW H B (val% «verify_tables» "bc_r@2") = H.slots.getD 2 0 ∧
    vtW H B (val% «verify_tables» "cursor@4") = ofK (addressOfIndex B.cur) * gen ^ 13 ∧
    vtW H B (val% «verify_tables» "bc_claim@4") = (bcRec (bcS0 H.s1 H.bcW) (H.bcW.getD 0 0) (bcWs H.bcW) 4).2 ∧
    vtW H B (val% «verify_tables» "bc_r@3") = H.slots.getD 3 0 := by
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := vtWKeys_bc
  exact ⟨by rw [vtW_key H B k0, vtW_bcAt]; simp [vtBcVals], by rw [vtW_key H B k1, vtW_bcAt]; simp [vtBcVals], by rw [vtW_key H B k2, vtW_bcAt]; simp [vtBcVals],
    by rw [vtW_key H B k3, vtW_bcAt]; simp [vtBcVals], by rw [vtW_key H B k4, vtW_bcAt]; simp [vtBcVals], by rw [vtW_key H B k5, vtW_bcAt]; simp [vtBcVals],
    by rw [vtW_key H B k6, vtW_bcAt]; simp [vtBcVals], by rw [vtW_key H B k7, vtW_bcAt]; simp [vtBcVals], by rw [vtW_key H B k8, vtW_bcAt]; simp [vtBcVals],
    by rw [vtW_key H B k9, vtW_bcAt]; simp [vtBcVals]⟩

private theorem vtWKeys_tok :
    vtWKeys.idxOf (val% «verify_tables» "nxt[2]@3") = 268 + gcW vtXiBits + 10 ∧
    vtWKeys.idxOf (val% «verify_tables» "nxt[2]@58") = 268 + gcW vtXiBits + 10 := by
  simp only [← idxOfR_eq]; decide +kernel

theorem vtPermVals_length : (vtPermVals H).length = 2 * vtChains.flatten.length := by
  rw [vtPermVals, flatMap_len (S := 2) _ _ (fun _ ↦ rfl)]

/-- The permutations' words past their cells: `0`. -/
theorem vtPermW_past {i : ℕ} (h : 2 * vtChains.flatten.length ≤ vtPermKeys.idxOf i) : vtPermW H i = 0 := by
  rw [vtPermW, List.getD_eq_default _ _ (by rw [vtPermVals_length]; exact h)]

private theorem vtPermKeys_tok :
    2 * vtChains.flatten.length ≤ vtPermKeys.idxOf (val% «verify_tables» "nxt[2]@3") ∧
    2 * vtChains.flatten.length ≤ vtPermKeys.idxOf (val% «verify_tables» "nxt[2]@58") := by
  simp only [← idxOfR_eq]; decide +kernel

/-- **The oracle's tokens**: `ξ`'s and `rm`'s permutations' token cells are neither in the table nor the
permutations' cells, so `0`. -/
theorem vtW_tok : vtW H B (val% «verify_tables» "nxt[2]@3") = 0 ∧ vtW H B (val% «verify_tables» "nxt[2]@58") = 0 := by
  obtain ⟨k0, k1⟩ := vtWKeys_tok
  exact ⟨by rw [vtW_perm H B k0.symm.le, vtPermW_past H vtPermKeys_tok.1],
    by rw [vtW_perm H B k1.symm.le, vtPermW_past H vtPermKeys_tok.2]⟩

end

end
end LeanVM.Guest.B1.Tables
