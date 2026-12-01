module

public import X86Bridge.PinAnnWit
public import X86.Model.LeanVmCore.Layout
public import X86.Pilot.LayoutOfTau

/-!
# P3: `layout_of`'s model against `build_layout`

`Layout.layoutOf lb lm rows` (`X86/Model/LeanVmCore/Layout.lean`, over `LayoutOfModel`'s machine words) against
`formal/`'s `buildLayout`:

* `committed_kappas`: `col_kappas`' committed entries are `kN` (the memory's three, the bytecode's counts, `q_keccak`,
  then each table's committed columns), the order of `placementsOf`'s `blockCols`;
* `stackOffsets_tot`: `stack_offsets`' total is the sum of `1 << size` (mod `2^64`); `log2Ceil_mso`: its `log2_ceil`
  is `formal/`'s;
* `mu_explicit`: on six row counts within `2^30` and sizes within `30`, the model's `mu` is `max (log2Ceil S) 16`, `S`
  the committed size (`cSize`); `mu_gt_iff`: it exceeds `30` exactly where `S` exceeds `2^30`;
* `layoutOf_pin`: where `build_layout` returns `L`, the model's `mu`, `rows`, `taus` are `L`'s `stackLog`, row counts
  and `tableLogHeights`. The node's P2 and the child's caps (C9) both read the layout through it.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Protocol.Verifier LeanVM.Parameters
open X86.Model.LeanVmCore.Layout (layoutOf kappasOf)

/-! ## `col_kappas`' committed entries -/

/-- `col_kappa_sources`' committed entries, in column order. -/
def srcList : List (Nat × X86.Pilot.ColKappa.Adj) :=
  [(1, .k 0), (1, .k 0), (1, .k 0), (0, .logBytecode), (7, .k 6)] ++ List.replicate 13 (2, .k 0) ++
    List.replicate 13 (3, .k 0) ++ List.replicate 7 (4, .k 0) ++ List.replicate 14 (5, .k 0) ++
    List.replicate 14 (6, .k 0) ++ List.replicate 28 (7, .k 0)

theorem sources_filterMap : X86.Pilot.ColKappa.colKappaSources.filterMap id = srcList := by decide +kernel

/-- The committed columns' log-sizes, in column order. -/
def kN (lb lm : Nat) (τ : Nat → Nat) : List Nat :=
  [lm, lm, lm, lb, τ 5 + 6] ++ List.replicate 13 (τ 0) ++ List.replicate 13 (τ 1) ++ List.replicate 7 (τ 2) ++
    List.replicate 14 (τ 3) ++ List.replicate 14 (τ 4) ++ List.replicate 28 (τ 5)

theorem filterMap_map_option {α β : Type} (f : α → β) (l : List (Option α)) :
    (l.map (Option.map f)).filterMap id = (l.filterMap id).map f := by
  rw [List.filterMap_map, List.map_filterMap]
  rfl

theorem committed_kappas (lb lm : Nat) (τ : Nat → Nat) :
    X86.Pilot.LayoutOf.committed (X86.Pilot.LayoutOf.kappas (BitVec.ofNat 64 lb) (BitVec.ofNat 64 lm) τ) =
      (kN lb lm τ).map (BitVec.ofNat 64) := by
  unfold X86.Pilot.LayoutOf.committed X86.Pilot.LayoutOf.kappas
  rw [filterMap_map_option, sources_filterMap]
  simp [srcList, kN, X86.Pilot.LayoutOf.srcVal, X86.Pilot.ColKappa.adjV, BitVec.ofNat_add_ofNat]

/-! ## `stack_offsets`' total -/

section Mso

open X86.Pilot.Mso

theorem pow2_toNat (lv : BitVec 64) : (pow2 lv).toNat = 2 ^ (lv.toNat % 64) := by
  unfold pow2
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.one_mod, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide)))

/-- `1 << size` of index `j`. -/
def wtS (s : Nat → BitVec 64) (j : Nat) : Nat := 2 ^ ((s j).toNat % 64)

theorem pass_tot (s : Nat → BitVec 64) (lv : BitVec 64) (a : OSt) : ∀ n,
    (pass s lv a n).tot.toNat =
      (a.tot.toNat + ∑ j ∈ Finset.range n, if s j = lv then wtS s j else 0) % 2 ^ 64
  | 0 => by simp [pass, Nat.mod_eq_of_lt a.tot.isLt]
  | n + 1 => by
    rw [pass, Finset.sum_range_succ]
    unfold stepJ
    by_cases h : s n = lv
    · simp only [h, ↓reduceIte]
      rw [BitVec.toNat_add, pass_tot s lv a n, pow2_toNat, Nat.mod_add_mod, Nat.add_assoc]
      unfold wtS
      rw [h]
    · simp only [h, ↓reduceIte, Nat.add_zero]
      exact pass_tot s lv a n

theorem levels_tot (s : Nat → BitVec 64) (n mx : Nat) : ∀ kk,
    (levels s n mx kk).tot.toNat =
      (∑ k ∈ Finset.range kk, ∑ j ∈ Finset.range n,
        if s j = BitVec.ofNat 64 (mx - k) then wtS s j else 0) % 2 ^ 64
  | 0 => by simp [levels]
  | kk + 1 => by
    rw [levels, pass_tot, levels_tot s n mx kk, Finset.sum_range_succ, Nat.mod_add_mod]

theorem maxTo_ge (s : Nat → BitVec 64) : ∀ n, ∀ j < n, (s j).toNat ≤ (maxTo s n).toNat
  | 0 => fun j hj => absurd hj (Nat.not_lt_zero _)
  | n + 1 => fun j hj => by
    have ih := maxTo_ge s n
    simp only [maxTo]
    split
    · rename_i h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
      · exact ih j hj
      · subst hj; omega
    · rename_i h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
      · have := ih j hj; omega
      · subst hj; exact le_refl _

theorem sum_level (v mx c : Nat) (hv : v ≤ mx) (hmx : mx < 2 ^ 64) (x : BitVec 64) (hx : x.toNat = v) :
    (∑ k ∈ Finset.range (mx + 1), if x = BitVec.ofNat 64 (mx - k) then c else 0) = c := by
  rw [Finset.sum_eq_single (mx - v)]
  · have e : x = BitVec.ofNat 64 (mx - (mx - v)) := by
      apply BitVec.eq_of_toNat_eq
      rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [e, ↓reduceIte]
  · intro k hk hne
    have e : ¬x = BitVec.ofNat 64 (mx - k) := by
      intro h
      have := congrArg BitVec.toNat h
      rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      have := Finset.mem_range.mp hk
      omega
    simp only [e, ↓reduceIte]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- **`stack_offsets`' total** is the sum of `1 << size` over the indices, wrapping. -/
theorem stackOffsets_tot (s : Nat → BitVec 64) (n : Nat) :
    (X86.Pilot.Mso.stackOffsets s n).tot.toNat = (∑ j ∈ Finset.range n, wtS s j) % 2 ^ 64 := by
  unfold X86.Pilot.Mso.stackOffsets
  rw [levels_tot, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  exact sum_level _ _ _ (maxTo_ge s n j (Finset.mem_range.mp hj)) (maxTo s n).isLt _ rfl

/-- **`log2_ceil` by `lzcnt`** is `formal/`'s. -/
theorem log2Ceil_mso (t : BitVec 64) :
    (X86.Pilot.Mso.log2Ceil t).toNat = LeanVM.Protocol.Verifier.log2Ceil t.toNat := by
  unfold X86.Pilot.Mso.log2Ceil LeanVM.Protocol.Verifier.log2Ceil bitLength
  by_cases h1 : t.toNat ≤ 1
  · have e : satSub1 t = 0#64 := by
      unfold satSub1
      split
      · rfl
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
        simp
        omega
    rw [e]
    simp only [show t.toNat - 1 = 0 by omega, ↓reduceIte]
    decide
  · have e : satSub1 t = t - 1#64 := by
      unfold satSub1
      simp only [show ¬t.toNat < 1 by omega, ↓reduceIte]
      rfl
    rw [e]
    simp only [show ¬t.toNat - 1 = 0 by omega, ↓reduceIte]
    have hr1 : (t - 1#64).toNat = t.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
      simp
    have hne : t - 1#64 ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h
      rw [hr1] at this
      simp at this
      omega
    have hl := X86.Pilot.LayoutOf.clz_log2 hne
    have hc := X86.Pilot.LayoutOf.clz_lt hne
    rw [hr1] at hl
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp only [BitVec.toNat_ofNat]
    omega

end Mso

/-! ## The model's `mu` -/

theorem sum_range_getD (g : BitVec 64 → Nat) :
    ∀ l : List (BitVec 64), ∑ j ∈ Finset.range l.length, g (l.getD j 0) = (l.map g).sum
  | [] => by simp
  | a :: t => by
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← sum_range_getD g t]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    omega

/-- The committed size, `S`: the sum of `2^κ` over the committed columns. -/
def cSize (lb lm : Nat) (τ : Nat → Nat) : Nat := ((kN lb lm τ).map (2 ^ ·)).sum

theorem cSize_eq (lb lm : Nat) (τ : Nat → Nat) :
    cSize lb lm τ = 3 * 2 ^ lm + 2 ^ lb + 2 ^ (τ 5 + 6) + 13 * 2 ^ τ 0 + 13 * 2 ^ τ 1 + 7 * 2 ^ τ 2 +
      14 * 2 ^ τ 3 + 14 * 2 ^ τ 4 + 28 * 2 ^ τ 5 := by
  simp only [cSize, kN, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, smul_eq_mul]
  ring

/-- **The model's `mu`**, where the committed sizes are below `64` and their sum below `2^64`. -/
theorem mu_cSize (lb lm : Nat) (rows : List Nat)
    (hk : ∀ k ∈ kN lb lm (X86.Pilot.LayoutOf.tau fun t => rows.getD t 0), k < 64)
    (hs : cSize lb lm (X86.Pilot.LayoutOf.tau fun t => rows.getD t 0) < 2 ^ 64) :
    (layoutOf lb lm rows).mu = max (log2Ceil (cSize lb lm (X86.Pilot.LayoutOf.tau fun t => rows.getD t 0))) 16 := by
  show X86.Pilot.LayoutOf.mu (kappasOf lb lm rows) = _
  unfold X86.Pilot.LayoutOf.mu X86.Pilot.LayoutOf.offsets kappasOf
  rw [log2Ceil_mso, stackOffsets_tot, committed_kappas]
  unfold wtS
  rw [sum_range_getD (fun x => 2 ^ (x.toNat % 64)), List.map_map]
  have e : ((kN lb lm (X86.Pilot.LayoutOf.tau fun t => rows.getD t 0)).map
      ((fun x : BitVec 64 => 2 ^ (x.toNat % 64)) ∘ BitVec.ofNat 64)) =
      (kN lb lm (X86.Pilot.LayoutOf.tau fun t => rows.getD t 0)).map (2 ^ ·) := by
    refine List.map_congr_left fun k hk' => ?_
    have := hk k hk'
    simp only [Function.comp_apply, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt this]
  rw [e]
  show max (log2Ceil (cSize lb lm _ % 2 ^ 64)) X86.Pilot.LayoutOf.minStackedLog = _
  rw [Nat.mod_eq_of_lt hs]
  rfl

theorem log2CeilN_eq (n : Nat) : X86.Pilot.LayoutOf.log2CeilN n = log2Ceil n := by
  unfold X86.Pilot.LayoutOf.log2CeilN log2Ceil bitLength
  split <;> split <;> omega

/-- The model's `taus` on six row counts: `max (log2Ceil r) floor`. -/
theorem tau_eq (r0 r1 r2 r3 r4 r5 : Nat) :
    (X86.Pilot.LayoutOf.tau fun t => [r0, r1, r2, r3, r4, r5].getD t 0) =
      fun t => [log2Ceil r0, log2Ceil r1, log2Ceil r2, log2Ceil r3, log2Ceil r4, max (log2Ceil r5) 9].getD t
        (max (log2Ceil 0) 0) := by
  funext t
  unfold X86.Pilot.LayoutOf.tau X86.Pilot.LayoutOf.floors
  rw [log2CeilN_eq]
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp
  | _ + 6 => simp

/-- `S` as `build_layout` and `committedSizeOf` write it. -/
def sizeS (lb lm r0 r1 r2 r3 r4 r5 : Nat) : Nat :=
  3 * 2 ^ lm + 2 ^ lb + 2 ^ (max (log2Ceil r5) 9 + 6) + 13 * 2 ^ log2Ceil r0 + 13 * 2 ^ log2Ceil r1 +
    7 * 2 ^ log2Ceil r2 + 14 * 2 ^ log2Ceil r3 + 14 * 2 ^ log2Ceil r4 + 28 * 2 ^ max (log2Ceil r5) 9

theorem mem_kN {lb lm k : Nat} {τ : Nat → Nat} (h : k ∈ kN lb lm τ) :
    k = lm ∨ k = lb ∨ k = τ 5 + 6 ∨ k = τ 0 ∨ k = τ 1 ∨ k = τ 2 ∨ k = τ 3 ∨ k = τ 4 ∨ k = τ 5 := by
  simp only [kN, List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at h
  omega

theorem pow_le30 {k : Nat} (h : k ≤ 30) : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) h

/-- **The model's `mu` on six row counts** within `2^30`, the memory's and the bytecode's log-sizes within `30`. -/
theorem mu_explicit {lb lm r0 r1 r2 r3 r4 r5 : Nat} (hlb : lb ≤ 30) (hlm : lm ≤ 30)
    (hr : ∀ r ∈ [r0, r1, r2, r3, r4, r5], r ≤ 2 ^ 30) :
    (layoutOf lb lm [r0, r1, r2, r3, r4, r5]).mu = max (log2Ceil (sizeS lb lm r0 r1 r2 r3 r4 r5)) 16 := by
  have l0 := log2Ceil_le_30 (hr r0 (by simp))
  have l1 := log2Ceil_le_30 (hr r1 (by simp))
  have l2 := log2Ceil_le_30 (hr r2 (by simp))
  have l3 := log2Ceil_le_30 (hr r3 (by simp))
  have l4 := log2Ceil_le_30 (hr r4 (by simp))
  have l5 := log2Ceil_le_30 (hr r5 (by simp))
  have hS : cSize lb lm (X86.Pilot.LayoutOf.tau fun t => [r0, r1, r2, r3, r4, r5].getD t 0) =
      sizeS lb lm r0 r1 r2 r3 r4 r5 := by
    rw [cSize_eq, tau_eq]
    simp only [List.getD_cons_zero, List.getD_cons_succ, sizeS]
  rw [mu_cSize, hS]
  · intro k hk
    have h := mem_kN hk
    rw [tau_eq] at h
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h
    omega
  · rw [hS]
    have := pow_le30 hlb; have := pow_le30 hlm; have := pow_le30 l0; have := pow_le30 l1; have := pow_le30 l2
    have := pow_le30 l3; have := pow_le30 l4
    have h5 : 2 ^ (max (log2Ceil r5) 9 + 6) ≤ 2 ^ 36 := Nat.pow_le_pow_right (by decide) (by omega)
    have h5' : 2 ^ max (log2Ceil r5) 9 ≤ 2 ^ 30 := pow_le30 (by omega)
    unfold sizeS
    omega

theorem log2Ceil_le_iff {x k : Nat} : log2Ceil x ≤ k ↔ x ≤ 2 ^ k := by
  unfold log2Ceil bitLength
  split
  · rename_i h
    constructor
    · intro _
      have := Nat.one_le_two_pow (n := k)
      omega
    · intro _; omega
  · rename_i h
    constructor
    · intro hl
      have := (Nat.log2_lt h).mp (show (x - 1).log2 < k by omega)
      omega
    · intro hx
      have := (Nat.log2_lt h).mpr (show x - 1 < 2 ^ k by have := Nat.one_le_two_pow (n := k); omega)
      omega

/-- **The model's `mu` exceeds `30`** exactly where the committed size exceeds `2^30`. -/
theorem mu_gt_iff {lb lm r0 r1 r2 r3 r4 r5 : Nat} (hlb : lb ≤ 30) (hlm : lm ≤ 30)
    (hr : ∀ r ∈ [r0, r1, r2, r3, r4, r5], r ≤ 2 ^ 30) :
    30 < (layoutOf lb lm [r0, r1, r2, r3, r4, r5]).mu ↔ 2 ^ 30 < sizeS lb lm r0 r1 r2 r3 r4 r5 := by
  rw [mu_explicit hlb hlm hr]
  have := (log2Ceil_le_iff (x := sizeS lb lm r0 r1 r2 r3 r4 r5) (k := 30)).not
  omega

/-! ## Against `build_layout` -/

/-- **What `build_layout` returning gives**: six row counts within `2^30`, the memory's and the bytecode's log-sizes
within `[1, 30]` and `30`, and the layout's fields. -/
theorem buildLayout_some {bytecode : List K} {lm lb : Nat} {rows : List Nat} {L : LeanVM.Protocol.Verifier.Layout}
    (hlen : log2Strict bytecode.length = some (lb + 4)) (h : buildLayout bytecode lm rows = some L) :
    ∃ r0 r1 r2 r3 r4 r5 : Nat, rows = [r0, r1, r2, r3, r4, r5] ∧ (∀ r ∈ rows, r ≤ 2 ^ 30) ∧ 1 ≤ lm ∧ lm ≤ 30 ∧
      lb ≤ 30 ∧ L.logMemory = lm ∧ L.logBytecode = lb ∧
      L.tableLogHeights = [log2Ceil r0, log2Ceil r1, log2Ceil r2, log2Ceil r3, log2Ceil r4, max (log2Ceil r5) 9] ∧
      L.stackLog = max Whir.minLogStack (log2Ceil (sizeS lb lm r0 r1 r2 r3 r4 r5)) := by
  obtain ⟨r0, r1, r2, r3, r4, r5, hrs, hlm, h1, h2, h3, hst⟩ := buildLayout_stack hlen h
  unfold buildLayout at h
  rw [hlen] at h
  dsimp only at h
  split at h
  · rename_i hc
    obtain rfl := Option.some.inj h
    subst hrs
    refine ⟨r0, r1, r2, r3, r4, r5, rfl, h3, h1, h2, by simp only [busBits] at hc; omega, rfl,
      by simp [busBits], ?_, ?_⟩
    · show List.zipWith _ _ _ = _
      simp [tableLogFloors, keccakMinStepsLog]
    · rw [← hlm, hst]
      rfl
  · simp at h

/-- **P3: `layout_of`'s model is `build_layout`'s layout**: where `build_layout` returns `L`, the model's `mu`,
`rows` and `taus` are `L`'s `stackLog`, row counts and `tableLogHeights`. -/
theorem layoutOf_pin {bytecode : List K} {lb lm : Nat} {rows : List Nat} {L : LeanVM.Protocol.Verifier.Layout}
    (hlen : log2Strict bytecode.length = some (lb + 4)) (h : buildLayout bytecode lm rows = some L) :
    (layoutOf lb lm rows).mu = L.stackLog ∧ (layoutOf lb lm rows).rows = rows ∧
      (layoutOf lb lm rows).taus = L.tableLogHeights ∧ L.logMemory = lm ∧ L.logBytecode = lb := by
  obtain ⟨r0, r1, r2, r3, r4, r5, rfl, hr, -, hlm, hlb, hL1, hL2, hL3, hL4⟩ := buildLayout_some hlen h
  refine ⟨?_, rfl, ?_, hL1, hL2⟩
  · rw [mu_explicit hlb hlm hr, hL4, max_comm]
    rfl
  · rw [hL3]
    show (List.range 6).map (X86.Pilot.LayoutOf.tau fun t => [r0, r1, r2, r3, r4, r5].getD t 0) = _
    rw [tau_eq]
    rfl

end X86Bridge.Pin

end
