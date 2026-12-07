/-
  LeanVM.Guest.B1.VerifySub.Mid

  `verify_sub`'s sizes, `kappa_base` and the push side's total.
-/

module

public import LeanVM.Guest.B1.VerifySub.Template
public import LeanVM.Guest.B1.VerifySub.Sizes
import LeanVM.Guest.B1.Bits.GPower
import LeanVM.Guest.B1.Bits.Log2
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_sub
public import LeanVM.Guest.CoreData
import LeanVM.Parameters.Generator
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases

/-!
# The sizes, `kappa_base`, the push total

* `vsSizesT_holds`: the rate exponent `lir ∈ [1, 4]` and the memory's log-size
  `logMem ∈ [16, 32]` as `g`-powers (`g_power_of_word`, range checks), `dims` stored after
  `g^logMem`, `kb = [1, g^logMem, dims…]` in the frame and `kappa_base` its copy.
* `vsPushT_depth`: the bus depth is a `g`-power `g^L`, `L < 34`, whatever the hinted heights.
* `vsPushT_holds`: once the heights are below `29`, the push blocks' product of
  `g_squares[kb[src]·g^adj]` is `g^Σ 2^κ_b`, and the bus depth is `g^(log2Ceil Σ)`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {next : Prop} {kret : List E → Prop}

/-! ## Range checks on `g`-powers -/

/-- A range check against `g^a` (`a ≤ 32`): the value is `g^e`, `e ≤ a`, on any memory (the two
reads put both factors among the memory's `g`-powers, so their exponents add up to `a`). -/
theorem rc_pow {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {x y t1 t2 k : V} {a : ℕ}
    (ha : a ≤ 32) (hk : σ k = gen ^ a) (h : (Atom.rangeCheck x y t1 t2 k).Holds L.read σ) :
    ∃ e ≤ a, σ x = gen ^ e := by
  obtain ⟨⟨hx, h1⟩, m, ⟨hy, h2⟩⟩ := h
  have hκ64 : κ < 64 := by omega
  have h32 : 2 ^ κ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hκ
  rw [addressOfIndex, pow_zero, mul_one] at h1 h2
  obtain ⟨i, hi, -⟩ := (read_some_iff hκ64 L _ _).mp h1
  obtain ⟨j, hj, -⟩ := (read_some_iff hκ64 L _ _).mp h2
  have ex : σ x = ofK (addressOfIndex i) := by rw [eq_ofK_limb hx, hi]
  have ey : σ y = ofK (addressOfIndex j) := by rw [eq_ofK_limb hy, hj]
  rw [hk, ex, ey, ← ofK_mul, addressOfIndex, addressOfIndex, ← pow_add, gen_pow_eq_ofK,
    addressOfIndex] at m
  have hij := gpow_injOn (by simp only [Set.mem_Iio]; omega)
    (by have := i.isLt; have := j.isLt; simp only [Set.mem_Iio]; omega) (ofK_injective m)
  exact ⟨i, by omega, by rw [ex, gen_pow_eq_ofK]⟩

theorem gen_pow_eq_iff {a b : ℕ} (ha : a < 2 ^ 40) (hb : b < 2 ^ 40) (h : gen ^ a = gen ^ b) :
    a = b :=
  gen_pow_inj (by omega) (by omega) h

/-! ## The sizes -/

/-- **The sizes**: the rate exponent and the memory's log-size, `dims`, `kb` in the
frame (`84 .. 91`) and `kappa_base`. -/
theorem vsSizesT_holds {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ)
    (hC : CallRel.Le C (coreProgram.Rel L.read))
    (h : Stmt.HoldsList C L.read σ vsSizesT next kret) :
    ∃ lir logMem : ℕ, 1 ≤ lir ∧ lir ≤ 4 ∧ σ (.n (val% «verify_sub» "x@8")) = eOfNat lir ∧ σ (.n (val% «verify_sub» "rate_sel")) = gen ^ (lir - 1) ∧
      1 ≤ logMem ∧ logMem ≤ 30 ∧ σ (.n (val% «verify_sub» "x@1")) = eOfNat logMem ∧ σ (.n (val% «verify_sub» "g_log_mem")) = gen ^ logMem ∧
      ∃ ds : List E, ds.length = 6 ∧ ReadsAt L.read (σ (.n (val% «verify_sub» "dims_g"))) (gen ^ logMem :: ds) ∧
        ReadsAt L.read (σ (.n (val% «verify_sub» "kappa_base"))) (1 :: gen ^ logMem :: ds) ∧
        (∀ s < 8, σ (.n ((val% «verify_sub» "kb[0]") + s)) = (1 :: gen ^ logMem :: ds).getD s 0) ∧ next := by
  rw [vsSizesT, show (List.range 6) = [0, 1, 2, 3, 4, 5] from rfl,
    show (List.range 8) = [0, 1, 2, 3, 4, 5, 6, 7] from rfl] at h
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, Stmt.HoldsList,
    Stmt.Holds, vsCall, vsConst, vsMul, vsRange, vsAlloc, vsLd, vsCopy, Atom.Holds, true_and] at h
  obtain ⟨c64, e65, m64, e67, r66, c72, e73, r72, e77, e78, m72, r79, l72,
    e84, cp85, l0, l1, l2, l3, l4, l5, s0, s1, s2, s3, s4, s5, s6, s7, hn⟩ := h
  -- the rate
  obtain ⟨n, hn64, h61, hr64⟩ := (g_power_of_word_holds _ _ _).1 (hC _ _ _ c64)
  simp only [List.cons.injEq, and_true] at hr64
  obtain ⟨e, he, h66⟩ := rc_pow hκ L (a := 3) (by norm_num)
    (by rw [e67, show (8 : ℕ) = 2 ^ 3 from rfl, word_two_pow (by norm_num)]) r66
  have hne : n = e + 1 := by
    rw [hr64, h66, e65, word_gen, ← pow_succ] at m64
    exact gen_pow_eq_iff (by omega) (by omega) m64
  -- the memory's log-size
  obtain ⟨m, hm64, h27, hr72⟩ := (g_power_of_word_holds _ _ _).1 (hC _ _ _ c72)
  simp only [List.cons.injEq, and_true] at hr72
  obtain ⟨e1, he1, h72⟩ := rc_pow hκ L (a := 30) (by norm_num)
    (by rw [e73, show (1073741824 : ℕ) = 2 ^ 30 from rfl, word_two_pow (by norm_num)]) r72
  obtain ⟨e2, he2, h79⟩ := rc_pow hκ L (a := 32) (by norm_num)
    (by rw [e77, show (4294967296 : ℕ) = 2 ^ 32 from rfl, word_two_pow (by norm_num)]) r79
  have hm1 : m = e1 := by rw [hr72] at h72; exact gen_pow_eq_iff (by omega) (by omega) h72
  have hm2 : m = e2 + 1 := by
    rw [hr72, h79, e78, show (2 : ℕ) = 2 ^ 1 from rfl, word_two_pow (by norm_num),
      ← pow_add] at m72
    exact gen_pow_eq_iff (by omega) (by omega) m72
  have h84 : σ (.n (val% «verify_sub» "kb[0]")) = 1 := by rw [e84, word_one]
  have h85 : σ (.n (val% «verify_sub» "kb[1]")) = gen ^ m := by rw [cp85, hr72]
  refine ⟨n, m, by omega, by omega, h61, by rw [h66, hne]; rfl, by omega, by omega, h27, hr72,
    [σ (.n (val% «verify_sub» "kb[2]")), σ (.n (val% «verify_sub» "kb[3]")), σ (.n (val% «verify_sub» "kb[4]")), σ (.n (val% «verify_sub» "kb[5]")), σ (.n (val% «verify_sub» "kb[6]")), σ (.n (val% «verify_sub» "kb[7]"))], rfl, ?_, ?_,
    fun s hs ↦ ?_, hn⟩
  · intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k
    · simp only [List.getElem_cons_zero]; rw [← hr72]; exact l72
    · exact l0
    · exact l1
    · exact l2
    · exact l3
    · exact l4
    · exact l5
  · intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k
    · simp only [List.getElem_cons_zero]; rw [← h84]; exact s0
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]; rw [← h85]; exact s1
    · exact s2
    · exact s3
    · exact s4
    · exact s5
    · exact s6
    · exact s7
  · interval_cases s
    · exact h84
    · exact h85
    all_goals rfl

/-! ## The push total -/

theorem blockKappaSrc_lt : ∀ b < Tables.nBlocks, Tables.blockKappaSrc.getD b 0 < 8 := by
  decide +kernel

theorem kbase_getD {logMem : ℕ} {hs : List ℕ} (hl : hs.length = 6) {i : ℕ} (hi : i < 8) :
    (1 :: gen ^ logMem :: hs.map (gen ^ ·)).getD i 0 = gen ^ (([0, logMem] ++ hs).getD i 0) := by
  match hs, hl with
  | [h0, h1, h2, h3, h4, h5], _ => interval_cases i <;> simp

theorem kbase_le {logMem : ℕ} {hs : List ℕ} (hh : ∀ x ∈ hs, x < 33) (hm : logMem ≤ 32) (s : ℕ) :
    ([0, logMem] ++ hs).getD s 0 ≤ 32 := by
  rw [List.getD_eq_getElem?_getD]
  rcases hx : ([0, logMem] ++ hs)[s]? with _ | x
  · simp
  · have hmem := List.mem_of_getElem? hx
    simp only [List.cons_append, List.mem_cons, List.nil_append] at hmem
    simp only [Option.getD_some]
    rcases hmem with rfl | rfl | hmem
    · omega
    · exact hm
    · have := hh x hmem; omega

theorem push_adj : ∀ b < 54, Tables.blockKappaAdj b ≠ 0 → Tables.blockKappaSrc.getD b 0 = 0 := by
  decide +kernel

theorem pushKappa_lt {logMem : ℕ} {hs : List ℕ} (hh : ∀ x ∈ hs, x < 33) (hm : logMem ≤ 32)
    {b : ℕ} (hb : b < 54) : pushKappa logMem hs b < 34 := by
  unfold pushKappa
  by_cases h0 : Tables.blockKappaAdj b = 0
  · have := kbase_le hh hm (Tables.blockKappaSrc.getD b 0); omega
  · rw [push_adj b hb h0]
    have : Tables.blockKappaAdj b ≤ 19 := by unfold Tables.blockKappaAdj; split <;> omega
    simp only [List.cons_append, List.getD_cons_zero]
    omega

/-- One push block: `g_squares[kb[src]·g^adj] = g^(2^(κ + adj))` read at `g_squares·kb[src]`,
offset `adj`. -/
theorem push_read {κ : ℕ} {L : MemoryImage κ} (hexp : B1.ExpTables L.read (σ (.n (val% «verify_sub» "g_squares"))))
    {kb q a : V} {k adj : ℕ} (hk : k + adj < 34) (hkb : σ kb = gen ^ k)
    (ha : σ a = σ (.n (val% «verify_sub» "g_squares")) * σ kb) (hq : LoadHolds L.read (σ a) adj (σ q)) :
    σ q = gen ^ 2 ^ (k + adj) := by
  rw [ha, hkb, loadHolds_mul_gen_pow] at hq
  exact loadHolds_unique hq (hexp.1 _ hk)

theorem push_block {κ : ℕ} {L : MemoryImage κ} (hexp : B1.ExpTables L.read (σ (.n (val% «verify_sub» "g_squares"))))
    {logMem : ℕ} {hs : List ℕ} (hh : ∀ x ∈ hs, x < 33) (hm : logMem ≤ 32)
    (hkbv : ∀ s < 8, σ (.n ((val% «verify_sub» "kb[0]") + s)) = gen ^ (([0, logMem] ++ hs).getD s 0))
    {b : ℕ} (hb : b < 54) {q a : V}
    (ha : σ a = σ (.n (val% «verify_sub» "g_squares")) * σ (.n (84 + Tables.blockKappaSrc.getD b 0)))
    (hq : LoadHolds L.read (σ a) (Tables.blockKappaAdj b) (σ q)) :
    σ q = gen ^ 2 ^ pushKappa logMem hs b :=
  push_read hexp (pushKappa_lt hh hm hb) (hkbv _ (blockKappaSrc_lt b (by show b < 153; omega))) ha hq

theorem push_loop {κ : ℕ} {L : MemoryImage κ} (hexp : B1.ExpTables L.read (σ (.n (val% «verify_sub» "g_squares"))))
    {logMem : ℕ} {hs : List ℕ} (hh : ∀ x ∈ hs, x < 33) (hm : logMem ≤ 32)
    (hkbv : ∀ s < 8, σ (.n ((val% «verify_sub» "kb[0]") + s)) = gen ^ (([0, logMem] ++ hs).getD s 0)) :
    ∀ n < 54, ∀ {nx : Prop},
      Stmt.HoldsList C L.read σ ((List.range (n + 1)).flatMap vsPushStep) nx kret →
      σ (.n (vsPV n)) = gen ^ ((List.range (n + 1)).map fun b ↦ 2 ^ pushKappa logMem hs b).sum ∧ nx := by
  intro n
  induction n with
  | zero =>
    intro _ nx h
    rw [show List.range (0 + 1) = [0] from rfl] at h
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, vsPushStep,
      ↓reduceIte, Stmt.HoldsList, Stmt.Holds, Atom.Holds, vsLd, vsMul] at h
    obtain ⟨m, l, hn⟩ := h
    refine ⟨?_, hn⟩
    rw [show vsPV 0 = 93 from rfl, push_block hexp hh hm hkbv (b := 0) (by norm_num) m l]
    simp
  | succ n ih =>
    intro hn nx h
    rw [List.range_succ, List.flatMap_append, holdsList_append] at h
    obtain ⟨hp, h⟩ := ih (by omega) h
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, vsPushStep,
      Nat.add_one_ne_zero, ↓reduceIte, Stmt.HoldsList, Stmt.Holds, Atom.Holds, vsLd, vsMul] at h
    obtain ⟨m, l, m2, hn'⟩ := h
    refine ⟨?_, hn'⟩
    rw [m2, Nat.add_sub_cancel, hp, push_block hexp hh hm hkbv hn m l, ← pow_add,
      List.range_succ (n := n + 1), List.map_append, List.sum_append]
    simp

theorem push_sum_lt {logMem : ℕ} {hs : List ℕ} (hh : ∀ x ∈ hs, x < 33) (hm : logMem ≤ 32) :
    ((List.range 54).map fun b ↦ 2 ^ pushKappa logMem hs b).sum < 2 ^ 40 := by
  have hle := List.sum_le_length_nsmul ((List.range 54).map fun b ↦ 2 ^ pushKappa logMem hs b)
    (2 ^ 33) (by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      exact Nat.pow_le_pow_right (by norm_num)
        (by have := pushKappa_lt hh hm (List.mem_range.1 hb); omega))
  simp only [List.length_map, List.length_range, smul_eq_mul] at hle
  omega

theorem vsPushStep_noRet : Stmt.noRetList ((List.range 54).flatMap vsPushStep) = true := by
  decide +kernel

/-- **The bus depth**: `g^L`, `L < 34`, whatever the push blocks' product. -/
theorem vsPushT_depth {κ : ℕ} (hκ : κ ≤ 32) (hκ6 : 6 ≤ κ) (L : MemoryImage κ)
    (hC : CallRel.Le C (coreProgram.Rel L.read)) (hexp : B1.ExpTables L.read (σ (.n (val% «verify_sub» "g_squares"))))
    (h : Stmt.HoldsList C L.read σ vsPushT next kret) :
    ∃ μ < 34, σ (.n (val% «verify_sub» "g_bus_mu")) = gen ^ μ ∧ next := by
  unfold vsPushT at h
  rw [holdsList_append] at h
  have h := ((holdsList_noRet _ vsPushStep_noRet _ _).1 h).2
  simp only [Stmt.HoldsList, Stmt.Holds, vsCall, vsAlloc, List.map_cons, List.map_nil, Atom.Holds,
    true_and] at h
  obtain ⟨hc, hn⟩ := h
  have hr := (log2_holds.1 hκ hκ6 L _ _ hexp _).1 (hC _ _ _ hc)
  obtain ⟨μ, -, hμ, -, -, hret⟩ := hr
  simp only [List.cons.injEq, and_true] at hret
  exact ⟨μ, hμ, hret, hn⟩

/-- **The push total**: the bus depth `g^(log2Ceil Σ)` over the push blocks'
`Σ 2^κ_b`. -/
theorem vsPushT_holds {κ : ℕ} (hκ : κ ≤ 32) (hκ6 : 6 ≤ κ) (L : MemoryImage κ)
    (hC : CallRel.Le C (coreProgram.Rel L.read)) (hexp : B1.ExpTables L.read (σ (.n (val% «verify_sub» "g_squares"))))
    {logMem : ℕ} {hs : List ℕ} (hh : ∀ x ∈ hs, x < 33) (hm : logMem ≤ 32)
    (hkbv : ∀ s < 8, σ (.n ((val% «verify_sub» "kb[0]") + s)) = gen ^ (([0, logMem] ++ hs).getD s 0))
    (h : Stmt.HoldsList C L.read σ vsPushT next kret) :
    σ (.n (val% «verify_sub» "g_bus_mu")) = gen ^ log2Ceil ((List.range 54).map fun b ↦ 2 ^ pushKappa logMem hs b).sum ∧
      log2Ceil ((List.range 54).map fun b ↦ 2 ^ pushKappa logMem hs b).sum < 34 ∧ next := by
  unfold vsPushT at h
  rw [holdsList_append] at h
  obtain ⟨hp, h⟩ := push_loop hexp hh hm hkbv 53 (by norm_num) h
  simp only [Stmt.HoldsList, Stmt.Holds, vsCall, vsAlloc, List.map_cons, List.map_nil, Atom.Holds,
    true_and] at h
  obtain ⟨hc, hn⟩ := h
  rw [show vsPV 53 = 252 from rfl] at hp
  replace hp : σ (.n (val% «verify_sub» "push_total@54")) = gen ^ ((List.range 54).map fun b ↦ 2 ^ pushKappa logMem hs b).sum := hp
  have hr := (log2_holds.1 hκ hκ6 L _ _ hexp _).1 (hC _ _ _ hc)
  rw [hp, meaningLog2CeilExp_pow (by norm_num) (by have := push_sum_lt hh hm; omega)] at hr
  simp only [List.cons.injEq, and_true, Nat.zero_max] at hr
  exact ⟨hr.2, hr.1, hn⟩

end
end LeanVM.Guest.B1.VerifySub
