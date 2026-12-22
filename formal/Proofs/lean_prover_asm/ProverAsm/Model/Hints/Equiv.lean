module

public import ProverAsm.Model.Hints.GPow
public import ProverAsm.Model.Hints.Dlog

/-!
# `cpu::hints` computes the statement's discrete logarithms

The model's `GPow` keeps a sound table (`GPow.Inv`): its strides and first powers are `g`'s, and
each index holds exponents at their powers. `GPow.new`, `GPow.growTo` and `GPow.note` keep it
(`GPow.Inv.new`, `GPow.Inv.growTo`, `GPow.Inv.note`); on a sound table `GPow.pow` is `g^k`
(`GPow.Inv.pow_eq`) and `GPow.logBelow` the `k < bound` with `g^k = x` (`GPow.Inv.logBelow`).

The statement's `Dlog` computes the same logarithm (`Dlog.log_spec`), though its tables differ
(hash maps, and a coarse index that grows only with allocations), so the two agree on every
logarithm (`logBelow_eq_log`, `log_eq_log`) whatever each has announced. `bounded_dlog` is the
statement's `boundedDlog` outright (`boundedDlog_eq`).

The theorems that need logarithms to be unique take `GOrder`, that `g` has order `2^64 - 1`
(`Dlog.lean`).
-/

namespace ProverAsm.Model.Hints

open LeanVM LeanVM.Parameters

@[expose] public section

theorem stride_eq : stride = 64 := rfl
theorem maxIndex_eq : maxIndex = 2 ^ 30 := rfl
theorem maxCells_eq : maxCells = LeanVM.Prover.Exec.maxCells := rfl

/-- `log2_ceil_usize` is the statement's `log2Ceil`. -/
theorem log2CeilUsize_eq (n : Nat) : log2CeilUsize n = log2Ceil n := by
  unfold log2CeilUsize log2Ceil bitLength
  split_ifs <;> first | rfl | omega

/-! ## The table's soundness -/

/-- A sound table: `strides[j] = g^(64·j)` for at most `2^24` strides, `first[i] = g^i`, both
indices well formed, the announced exponents below `MAX_INDEX` and the coarse ones below the
strides covered, each at its power. -/
structure GPow.Inv (t : GPow) : Prop where
  strides_pos : 0 < t.strides.size
  strides_le : t.strides.size ≤ 2 ^ 24
  strides : ∀ j < t.strides.size, t.strides[j]! = g ^ (64 * j)
  first_size : t.first.size = 64
  first : ∀ i < 64, t.first[i]! = g ^ i
  index_wf : t.index.WF
  index : ∀ y k, t.index.Mem y k → y = g ^ k ∧ k < maxIndex
  coarse_wf : t.coarse.WF
  coarse : ∀ y k, t.coarse.Mem y k → y = g ^ k ∧ k < 64 * t.strides.size

theorem GPow.covers_iff (t : GPow) (k : Nat) : t.covers k = true ↔ k / 64 < t.strides.size := by
  unfold GPow.covers
  rw [stride_eq]
  exact ⟨of_decide_eq_true, decide_eq_true⟩

/-- **On a sound table `pow k` is `g^k`**, where `k` is covered. -/
theorem GPow.Inv.pow_eq {t : GPow} (ht : t.Inv) {k : Nat} (hk : t.covers k = true) :
    t.pow k = g ^ k := by
  rw [GPow.pow, stride_eq, ht.strides _ ((t.covers_iff k).mp hk),
    ht.first _ (Nat.mod_lt _ (by decide)), ← pow_add, Nat.div_add_mod]

private theorem inv_extendLoop (hg : GOrder) :
    ∀ (n : Nat) (t : GPow), t.Inv → t.strides.size + n ≤ 2 ^ 24 →
      (GPow.extendLoop (g ^ 64) n t).Inv ∧
      (GPow.extendLoop (g ^ 64) n t).strides.size = t.strides.size + n ∧
      (GPow.extendLoop (g ^ 64) n t).index = t.index
  | 0, t, ht, _ => by rw [GPow.extendLoop]; exact ⟨ht, rfl, rfl⟩
  | n + 1, t, ht, hn => by
    rw [GPow.extendLoop]
    have hpos := ht.strides_pos
    have hp : t.strides[t.strides.size - 1]! * g ^ 64 = g ^ (64 * t.strides.size) := by
      rw [ht.strides _ (by omega), ← pow_add]
      congr 1
      omega
    rw [hp, stride_eq]
    have hnew : ∀ k, ¬ t.coarse.Mem (g ^ (64 * t.strides.size)) k := fun k hk ↦ by
      obtain ⟨he, hlt⟩ := ht.coarse _ _ hk
      have := hg.inj (by omega) (by omega) he.symm
      omega
    obtain ⟨hwf, hmem⟩ := ht.coarse_wf.insert (gpow_ne_zero _) hnew (t.strides.size * 64)
    set p := g ^ (64 * t.strides.size) with hp_def
    have ht' : GPow.Inv
        { t with strides := t.strides.push p, coarse := t.coarse.insert p (t.strides.size * 64) } := by
      refine ⟨by simp, by simp; omega, fun j hj ↦ ?_, ht.first_size, ht.first, ht.index_wf,
        ht.index, hwf, fun y k hk ↦ ?_⟩
      · simp only [Array.size_push] at hj
        rw [getElem!_eq_getD, Array.getElem?_push]
        split_ifs with hjs
        · rw [hjs]; rfl
        · rw [← getElem!_eq_getD]; exact ht.strides j (by omega)
      · simp only [Array.size_push]
        rcases (hmem y k).mp hk with h | ⟨rfl, rfl⟩
        · obtain ⟨h1, h2⟩ := ht.coarse y k h
          exact ⟨h1, by omega⟩
        · exact ⟨by rw [Nat.mul_comm], by omega⟩
    obtain ⟨h1, h2, h3⟩ := inv_extendLoop hg n _ ht' (by simp; omega)
    refine ⟨h1, by rw [h2]; simp; omega, h3⟩

/-- **`grow_to` keeps the table sound** and covers `upto`, below `MAX_INDEX`. -/
theorem GPow.Inv.growTo (hg : GOrder) {t : GPow} (ht : t.Inv) {upto : Nat}
    (hup : upto < maxIndex) :
    (t.growTo upto).Inv ∧ (t.growTo upto).covers upto = true ∧
      (∀ k, t.covers k = true → (t.growTo upto).covers k = true) ∧
      (t.growTo upto).index = t.index := by
  rw [maxIndex_eq] at hup
  unfold GPow.growTo GPow.extend
  rw [stride_eq]
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := inv_extendLoop hg (upto / 64 + 1 - t.strides.size) t ht (by omega)
    refine ⟨h1, ?_, fun k hk ↦ ?_, h3⟩
    · rw [GPow.covers_iff, h2]; omega
    · rw [GPow.covers_iff] at hk ⊢; rw [h2]; omega
  · exact ⟨ht, by rw [GPow.covers_iff]; omega, fun _ hk ↦ hk, rfl⟩

/-- **`GPow::new` is sound**, covers `upto` and announces nothing. -/
theorem GPow.Inv.new (hg : GOrder) {upto : Nat} (hup : upto < maxIndex) :
    (GPow.new upto).Inv ∧ (GPow.new upto).covers upto = true ∧
      ∀ y k, ¬ (GPow.new upto).index.Mem y k := by
  obtain ⟨hwf0, hm0⟩ := Index.WF.new
  obtain ⟨hcw, hcm⟩ := hwf0.insert one_ne_zero (hm0 1) 0
  have h0 : GPow.Inv ⟨#[1], Array.ofFn (fun i : Fin stride ↦ g ^ i.val), Index.new,
      Index.new.insert 1 0⟩ := by
    refine ⟨by simp, by simp, fun j hj ↦ ?_, by simp [stride_eq], fun i hi ↦ ?_, hwf0,
      fun y k h ↦ absurd h (hm0 y k), hcw, fun y k h ↦ ?_⟩
    · simp only [List.size_toArray, List.length_cons, List.length_nil] at hj
      obtain rfl : j = 0 := by omega
      simp
    · rw [getElem!_eq_getD, Array.getElem?_ofFn]
      simp [stride_eq, hi]
    · rcases (hcm y k).mp h with h | ⟨rfl, rfl⟩
      · exact absurd h (hm0 y k)
      · simp
  obtain ⟨h1, h2, -, h4⟩ := h0.growTo hg hup
  exact ⟨h1, h2, fun y k ↦ by rw [GPow.new, h4]; exact hm0 y k⟩

/-- **`GPow::note` keeps the table sound** and announces `k`. -/
theorem GPow.Inv.note (hg : GOrder) {t : GPow} (ht : t.Inv) {k : Nat} (hk : k < maxIndex) :
    (t.note k).Inv ∧ (∀ k', t.covers k' = true → (t.note k).covers k' = true) ∧
      (t.note k).covers k = true ∧
      ∀ y j, (t.note k).index.Mem y j ↔ t.index.Mem y j ∨ (y = g ^ k ∧ j = k) := by
  obtain ⟨h1, h2, h3, h4⟩ := ht.growTo hg hk
  -- By `GPow.note.eq_1`: `unfold` here costs the kernel gigabytes.
  rw [GPow.note.eq_1]
  rw [h1.pow_eq h2]
  split_ifs with hn
  · have hnone := Option.isNone_iff_eq_none.mp hn
    obtain ⟨hwf, hmem⟩ := h1.index_wf.insert (gpow_ne_zero k)
      ((Index.find_eq_none_iff h1.index_wf).mp hnone) k
    refine ⟨{ h1 with index_wf := hwf, index := fun y j hy ↦ ?_ }, h3, h2,
      fun y j ↦ by rw [hmem, h4]⟩
    rcases (hmem y j).mp hy with h | ⟨rfl, rfl⟩
    · exact h1.index y j h
    · exact ⟨rfl, hk⟩
  · obtain ⟨k', hk'⟩ := Option.ne_none_iff_exists'.mp (fun h ↦ hn (Option.isNone_iff_eq_none.mpr h))
    have hm := (Index.find_eq_some_iff h1.index_wf).mp hk'
    obtain ⟨he, hlt⟩ := h1.index _ _ hm
    rw [maxIndex_eq] at hk hlt
    obtain rfl := hg.inj (by omega) (by omega) he.symm
    refine ⟨h1, h3, h2, fun y j ↦ ⟨fun h ↦ Or.inl (by rw [← h4]; exact h), ?_⟩⟩
    rintro (h | ⟨rfl, rfl⟩)
    · rw [h4]; exact h
    · exact hm

private theorem inv_foldl_note (hg : GOrder) :
    ∀ (l : List Nat) (t : GPow), t.Inv → (∀ k ∈ l, k < maxIndex) →
      (l.foldl GPow.note t).Inv ∧
      (∀ k, t.covers k = true → (l.foldl GPow.note t).covers k = true) ∧
      ∀ y j, (l.foldl GPow.note t).index.Mem y j ↔ t.index.Mem y j ∨ (j ∈ l ∧ y = g ^ j)
  | [], t, ht, _ => ⟨ht, fun _ h ↦ h, fun y j ↦ by simp⟩
  | k :: l, t, ht, hl => by
    obtain ⟨h1, h2, -, h4⟩ := ht.note hg (hl k (by simp))
    obtain ⟨r1, r2, r3⟩ := inv_foldl_note hg l _ h1 fun k' hk' ↦ hl k' (by simp [hk'])
    refine ⟨r1, fun k' hk' ↦ r2 k' (h2 k' hk'), fun y j ↦ ?_⟩
    rw [List.foldl_cons, r3, h4]
    constructor
    · rintro ((h | ⟨rfl, rfl⟩) | ⟨hj, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨by simp, rfl⟩
      · exact Or.inr ⟨by simp [hj], rfl⟩
    · rintro (h | ⟨hj, rfl⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hj with rfl | hj
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr ⟨hj, rfl⟩

/-- **`GPow::dense` announces exactly the exponents up to `upto`.** -/
theorem GPow.dense_spec (hg : GOrder) {upto : Nat} (hup : upto < maxIndex) :
    (GPow.dense upto).Inv ∧ (GPow.dense upto).covers upto = true ∧
      ∀ y j, (GPow.dense upto).index.Mem y j ↔ j ≤ upto ∧ y = g ^ j := by
  obtain ⟨h1, h2, h3⟩ := GPow.Inv.new hg hup
  obtain ⟨r1, r2, r3⟩ := inv_foldl_note hg (List.range (upto + 1)) _ h1
    fun k hk ↦ by rw [List.mem_range] at hk; exact Nat.lt_of_le_of_lt (by omega) hup
  refine ⟨r1, r2 _ h2, fun y j ↦ ?_⟩
  rw [GPow.dense, r3]
  simp only [h3, false_or, List.mem_range]
  constructor <;> rintro ⟨h, rfl⟩ <;> exact ⟨by omega, rfl⟩

/-! ## `bounded_dlog` -/

/-- The baby table holds the `j < 2^17` with `g^j = y`. -/
theorem babyTable_lookup (hg : GOrder) (y : K) (j : Nat) :
    babyTable.lookup y = some j ↔ j < 2 ^ 17 ∧ g ^ j = y := by
  obtain ⟨h1, -, h3⟩ := GPow.dense_spec hg (upto := 2 ^ 17 - 1) (by rw [maxIndex_eq]; omega)
  rw [babyTable_def, GPow.lookup, Index.find_eq_some_iff h1.index_wf, h3]
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨by omega, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨by omega, rfl⟩

/-- The baby table is the statement's `baby`. -/
theorem babyTable_lookup_eq (hg : GOrder) (y : K) :
    babyTable.lookup y = LeanVM.Prover.Exec.baby[y.lane]? :=
  Option.ext fun j ↦ (babyTable_lookup hg y j).trans (baby_spec hg y j).symm

/-- The giant step is the statement's `giant`. -/
theorem giantStep_eq (hg : GOrder) : giantStep = LeanVM.Prover.Exec.giant := by
  obtain ⟨h1, h2, -⟩ := GPow.dense_spec hg (upto := 2 ^ 17 - 1) (by rw [maxIndex_eq]; omega)
  rw [giantStep_def, babyTable_def, h1.pow_eq h2, mulByG_eq, ← pow_succ, LeanVM.Prover.Exec.giant,
    gInv_eq, inv_pow, Nat.sub_add_cancel Nat.one_le_two_pow]

/-- `bounded_dlog`'s loop, on a table that looks up as the statement's `baby` and with the
statement's giant step, is the statement's `bsgs`. -/
theorem bsgsLoop_eq (hg : GOrder) {B : K → Option Nat}
    (hB : ∀ y, B y = LeanVM.Prover.Exec.baby[y.lane]?) :
    ∀ (n a : Nat) (y : K),
      bsgsLoop B LeanVM.Prover.Exec.giant n a y = LeanVM.Prover.Exec.bsgs n a y
  | 0, _, _ => (bsgsLoop.eq_1 _ _ _ _).trans (LeanVM.Prover.Exec.bsgs.eq_1 _ _).symm
  | n + 1, a, y => by
    -- `rewrite`, not `rw`: `rw`'s closing `rfl` would evaluate the giant step.
    rewrite [bsgsLoop.eq_2, LeanVM.Prover.Exec.bsgs.eq_2, hB]
    cases hj : LeanVM.Prover.Exec.baby[y.lane]? with
    | some j =>
      have hj17 := ((baby_spec hg y j).mp hj).1
      show some ((a <<< 17) ||| j) = some (2 ^ 17 * a + j)
      rewrite [← Nat.shiftLeft_add_eq_or_of_lt hj17, Nat.shiftLeft_eq, Nat.mul_comm]
      exact rfl
    | none =>
      show bsgsLoop B LeanVM.Prover.Exec.giant n (a + 1) (y * LeanVM.Prover.Exec.giant) =
        LeanVM.Prover.Exec.bsgs n (a + 1) (y * LeanVM.Prover.Exec.giant)
      exact bsgsLoop_eq hg hB n (a + 1) _

/-- The count of giant steps is the statement's below `81` bits. -/
theorem maxGiant_eq {nbits : Nat} (h : nbits < 81) :
    maxGiant nbits = if 17 < nbits then 2 ^ (nbits - 17) else 1 := by
  unfold maxGiant
  split_ifs with h17
  · rw [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by rw [UInt64.size]; omega),
      Nat.mod_eq_of_lt (by omega : nbits - 17 < 64), UInt64.toNat_one,
      Nat.one_shiftLeft, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
  · rfl

/-- **`bounded_dlog` is the statement's `boundedDlog`**, for bit counts below `81` (past them
its `u64` shift wraps). -/
theorem boundedDlog_eq (hg : GOrder) (x : K) {nbits : Nat} (h : nbits < 81) :
    boundedDlog x nbits = LeanVM.Prover.Exec.boundedDlog x nbits := by
  rw [boundedDlog, LeanVM.Prover.Exec.boundedDlog, maxGiant_eq h, giantStep_eq hg,
    bsgsLoop_eq hg (babyTable_lookup_eq hg)]

/-! ## The logarithms -/

/-- **`GPow::lookup` finds only logarithms**: an announced exponent of `x`, below `MAX_INDEX`. -/
theorem GPow.Inv.lookup {t : GPow} (ht : t.Inv) {x : K} {k : Nat} (h : t.lookup x = some k) :
    g ^ k = x ∧ k < maxIndex := by
  obtain ⟨hx, hk⟩ := ht.index _ _ ((Index.find_eq_some_iff ht.index_wf).mp h)
  exact ⟨hx.symm, hk⟩

/-- `resolve` from `y` with `y · g^j = x` finds an exponent of `x`, below the coarse bound plus
`j` and the divisions left. -/
private theorem resolveLoop_sound {coarse : Index} (hwf : coarse.WF) {b : Nat}
    (hc : ∀ y k, coarse.Mem y k → y = g ^ k ∧ k < b) (x : K) :
    ∀ (n j : Nat) (y : K) (r : Nat), y * g ^ j = x → resolveLoop coarse.find n j y = some r →
      g ^ r = x ∧ r < b + j + n
  | 0, _, _, _, _, h => by rw [resolveLoop] at h; cases h
  | n + 1, j, y, r, hy, h => by
    rw [resolveLoop] at h
    cases hk : coarse.find y with
    | some k =>
      rw [hk] at h
      cases h
      obtain ⟨rfl, hkb⟩ := hc _ _ ((Index.find_eq_some_iff hwf).mp hk)
      exact ⟨by rw [pow_add, hy], by omega⟩
    | none =>
      rw [hk] at h
      have hy' : divByG y * g ^ (j + 1) = x := by
        rw [divByG_eq, pow_succ', ← mul_assoc, mul_assoc y, gInv_eq, inv_mul_cancel₀ g_ne_zero,
          mul_one, hy]
      have := resolveLoop_sound hwf hc x n (j + 1) _ r hy' h
      exact ⟨this.1, by omega⟩

/-- What `resolve` finds is an exponent below `2^30 + 64`. -/
theorem GPow.Inv.resolve_sound {t : GPow} (ht : t.Inv) {x : K} {r : Nat}
    (h : t.resolve x = some r) : g ^ r = x ∧ r < 2 ^ 30 + 64 := by
  have := resolveLoop_sound ht.coarse_wf ht.coarse x stride 0 x r (by rw [pow_zero, mul_one]) h
  exact ⟨this.1, by have := ht.strides_le; rw [stride_eq] at *; omega⟩

/-- **`GPow::find` is the `k < bound` with `g^k = x`.** -/
theorem GPow.Inv.findBelow (hg : GOrder) {t : GPow} (ht : t.Inv) (x : K) {bound : Nat}
    (hb : bound ≤ maxIndex) (k : Nat) :
    t.findBelow x bound = some k ↔ k < bound ∧ g ^ k = x := by
  rw [maxIndex_eq] at hb
  have hord : (2 : Nat) ^ 30 + 64 < 2 ^ 64 - 1 := by decide
  have hlog : log2Ceil bound ≤ 30 := log2Ceil_le hb
  have hmax : 2 ^ max (log2Ceil bound) 17 ≤ 2 ^ 30 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  -- The two lookups as variables with their contracts, so that no check evaluates them.
  have hR : ∀ r, t.resolve x = some r → g ^ r = x ∧ r < 2 ^ 30 + 64 :=
    fun _ h ↦ ht.resolve_sound h
  have hB : ∀ r, boundedDlog x (log2CeilUsize bound) = some r ↔
      r < 2 ^ max (log2Ceil bound) 17 ∧ g ^ r = x := by
    intro r
    rw [log2CeilUsize_eq, boundedDlog_eq hg x (by omega)]
    exact boundedDlog_spec hg x (by omega) r
  rw [GPow.findBelow.eq_1]
  generalize t.resolve x = R at hR ⊢
  generalize boundedDlog x (log2CeilUsize bound) = B at hB ⊢
  -- What the lookup falls back on is an exponent of `x` below `2^30 + 64`, and it holds every one
  -- below `bound`.
  have hfound : ∀ r, (R.orElse fun _ ↦ B.map (· % 2 ^ 64)) = some r →
      g ^ r = x ∧ r < 2 ^ 30 + 64 := by
    intro r hr
    cases R with
    | some r' => exact hR r hr
    | none =>
      obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp hr
      obtain ⟨h1, h2⟩ := (hB r').mp hr'
      rw [Nat.mod_eq_of_lt (by omega)]
      exact ⟨h2, by omega⟩
  have hall : k < bound → g ^ k = x → (R.orElse fun _ ↦ B.map (· % 2 ^ 64)).isSome := by
    intro hk hkx
    cases R with
    | some r' => rfl
    | none =>
      have := (hB k).mpr ⟨Nat.lt_of_lt_of_le hk
        (Nat.le_trans (le_pow_log2Ceil bound) (Nat.pow_le_pow_right (by decide) (by omega))), hkx⟩
      simp [Option.orElse, this]
  generalize R.orElse (fun _ ↦ B.map (· % 2 ^ 64)) = O at hfound hall ⊢
  rw [Option.filter_eq_some_iff]
  constructor
  · rintro ⟨hO, hk⟩
    exact ⟨of_decide_eq_true hk, (hfound k hO).1⟩
  · rintro ⟨hk, hkx⟩
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hall hk hkx)
    obtain ⟨hrx, hr30⟩ := hfound r hr
    obtain rfl := hg.inj (by omega) (by omega) (hkx.trans hrx.symm)
    exact ⟨hr, decide_eq_true hk⟩

/-- **`GPow::log_below` is the `k < bound` with `g^k = x`**, and keeps the table sound, its
coverage and its announced exponents. -/
theorem GPow.Inv.logBelow (hg : GOrder) {t : GPow} (ht : t.Inv) (x : K) {bound : Nat}
    (hb : bound ≤ maxIndex) :
    (∀ k, (t.logBelow x bound).1 = some k ↔ k < bound ∧ g ^ k = x) ∧
      (t.logBelow x bound).2.Inv ∧
      (∀ k, t.covers k = true → (t.logBelow x bound).2.covers k = true) ∧
      (∀ y j, t.index.Mem y j → (t.logBelow x bound).2.index.Mem y j) := by
  have hb' := hb
  rw [maxIndex_eq] at hb'
  rw [GPow.logBelow.eq_1]
  cases hl : t.lookup x with
  | some k' =>
    obtain ⟨rfl, hk'⟩ := ht.index _ _ ((Index.find_eq_some_iff ht.index_wf).mp hl)
    rw [maxIndex_eq] at hk'
    refine ⟨fun k ↦ ?_, ht, fun _ h ↦ h, fun _ _ h ↦ h⟩
    rw [Option.elim_some, Option.filter_eq_some_iff, Option.some.injEq]
    constructor
    · rintro ⟨rfl, hk⟩; exact ⟨of_decide_eq_true hk, rfl⟩
    · rintro ⟨hk, hkx⟩
      obtain rfl := hg.inj (by omega) (by omega) hkx
      exact ⟨rfl, decide_eq_true hk⟩
  | none =>
    rw [Option.elim_none, GPow.logMiss.eq_1]
    have hf := ht.findBelow hg x hb
    generalize t.findBelow x bound = r at hf ⊢
    cases r with
    | some k' =>
      obtain ⟨hk', -⟩ := (hf k').mp rfl
      obtain ⟨n1, n2, -, n4⟩ := ht.note hg (k := k') (by omega)
      -- `rw`, so that the kernel compares no unfolded `note` with `Option.elim`.
      rw [Option.elim_some]
      exact ⟨hf, n1, n2, fun y j h ↦ (n4 y j).mpr (Or.inl h)⟩
    | none =>
      rw [Option.elim_none]
      exact ⟨hf, ht, fun _ h ↦ h, fun _ _ h ↦ h⟩

/-! ## The equivalence -/

/-- **`GPow::log_below` is the statement's `Dlog.log`**, from any sound tables. -/
theorem logBelow_eq_log (hg : GOrder) {t : GPow} (ht : t.Inv) {D : LeanVM.Prover.Exec.Dlog}
    (hD : DlogInv D) (x : K) {bound : Nat} (hb : bound ≤ maxIndex) :
    (t.logBelow x bound).1 = (D.log x bound).1 :=
  Option.ext fun k ↦ ((ht.logBelow hg x hb).1 k).trans
    ((Dlog.log_spec hg hD x (by rw [maxIndex_eq] at hb; exact hb)).1 k).symm

/-- **`GPow::log` is the statement's `Dlog.log` below `maxCells`.** -/
theorem log_eq_log (hg : GOrder) {t : GPow} (ht : t.Inv) {D : LeanVM.Prover.Exec.Dlog}
    (hD : DlogInv D) (x : K) :
    (t.log x).1 = (D.log x LeanVM.Prover.Exec.maxCells).1 := by
  rw [GPow.log, maxCells_eq]
  exact logBelow_eq_log hg ht hD x (by rw [← maxCells_eq, maxCells, maxIndex_eq]; omega)

end

end ProverAsm.Model.Hints
