/-
  LeanVM.Guest.B1.VerifySub.Mid

  `verify_sub`'s sizes, `kappa_base` and the push side's total.
-/

module

public import LeanVM.Guest.B1.VerifySub.Template
public import LeanVM.Guest.B1.VerifySub.Sizes
import LeanVM.Guest.B1.Bits.GPower
import LeanVM.Guest.B1.Bits.Log2
public import LeanVM.Guest.CoreData
import LeanVM.Parameters.Generator
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# The sizes, `kappa_base`, the push total

* `vsSizesT_holds`: the rate exponent `lir ∈ [1, 4]` and the memory's log-size
  `logMem ∈ [1, 30]` as `g`-powers (`g_power_of_word`, range checks), `dims` stored after
  `g^logMem`, `kb = [1, g^logMem, dims…]` in the frame and `kappa_base` its copy.
* `vsPushT_holds`: once the heights are below `33`, the push blocks' product of
  `g_squares[kb[src]·g^adj]` is `g^Σ 2^κ_b`, and the bus depth is `g^(log2Ceil Σ)`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {next : Prop} {kret : List E → Prop}

/-! ## Range checks on `g`-powers -/

/-- A range check against `g^a` (`a ≤ 33`): the value is `g^e`, `e ≤ a`, on any memory (the two
reads put both factors among the memory's `g`-powers, so their exponents add up to `a`). -/
theorem rc_pow {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) (hrd : rd = L.read) {x y t1 t2 k : V}
    {a : ℕ} (ha : a ≤ 33) (hk : σ k = gen ^ a) (h : (Atom.rangeCheck x y t1 t2 k).Holds rd σ) :
    ∃ e ≤ a, σ x = gen ^ e := by
  obtain ⟨⟨hx, h1⟩, m, ⟨hy, h2⟩⟩ := h
  rw [hrd] at h1 h2
  have hκ64 : κ < 64 := by omega
  have h32 : 2 ^ κ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by native_decide) hκ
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

/-- **The sizes**: the rate exponent (word `7` at `103`, `rate_sel = 114`) and the memory's log-size
(word `0` at `27`, `g^logMem = 120`), `dims_g` (`119`), `kb` in the frame (`132 .. 139`) and
`kappa_base` (`131`). -/
theorem vsSizesT_holds {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) (hrd : rd = L.read)
    (hC : CallRel.Le C (coreProgram.Rel rd))
    (h : Stmt.HoldsList C rd σ vsSizesT next kret) :
    ∃ lir logMem : ℕ, 1 ≤ lir ∧ lir ≤ 4 ∧ σ (.n (val% «verify_sub» "x@8")) = eOfNat lir ∧ σ (.n (val% «verify_sub» "rate_sel")) = gen ^ (lir - 1) ∧
      1 ≤ logMem ∧ logMem ≤ 30 ∧ σ (.n (val% «verify_sub» "x@1")) = eOfNat logMem ∧ σ (.n (val% «verify_sub» "g_log_mem")) = gen ^ logMem ∧
      ∃ ds : List E, ds.length = Tables.nTables ∧ ReadsAt rd (σ (.n (val% «verify_sub» "dims_g"))) (gen ^ logMem :: ds) ∧
        ReadsAt rd (σ (.n (val% «verify_sub» "kappa_base"))) (1 :: gen ^ logMem :: ds) ∧
        (∀ s < Tables.nTables + 2, σ (.n ((val% «verify_sub» "kb[0]") + s)) = (1 :: gen ^ logMem :: ds).getD s 0) ∧ next := by
  rw [vsSizesT, show (List.range Tables.nTables) = [0, 1, 2, 3, 4, 5] from rfl,
    show (List.range (Tables.nTables + 2)) = [0, 1, 2, 3, 4, 5, 6, 7] from rfl] at h
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, Stmt.HoldsList,
    Stmt.Holds, vsCall, vsConst, vsMul, vsRange, vsAlloc, vsLd, vsCopy, Atom.Holds, true_and] at h
  obtain ⟨c42, e43, m42, e45, r44, c50, e51, r50, e55, e56, m50, r57, l50,
    e62, cp63, l0, l1, l2, l3, l4, l5, s0, s1, s2, s3, s4, s5, s6, s7, hn⟩ := h
  -- the rate
  obtain ⟨n, hn64, h39, hr42⟩ := (g_power_of_word_holds _ _ _).1 (hC _ _ _ c42)
  simp only [List.cons.injEq, and_true] at hr42
  obtain ⟨e, he, h44⟩ := rc_pow hκ L hrd (a := 3) (by norm_num)
    (by rw [e45, show (8 : ℕ) = 2 ^ 3 from rfl, word_two_pow (by norm_num)]) r44
  have hne : n = e + 1 := by
    rw [hr42, h44, e43, word_gen, ← pow_succ] at m42
    exact gen_pow_eq_iff (by omega) (by omega) m42
  -- the memory's log-size
  obtain ⟨m, hm64, h15, hr50⟩ := (g_power_of_word_holds _ _ _).1 (hC _ _ _ c50)
  simp only [List.cons.injEq, and_true] at hr50
  obtain ⟨e1, he1, h50⟩ := rc_pow hκ L hrd (a := 30) (by norm_num)
    (by rw [e51, show (1073741824 : ℕ) = 2 ^ 30 from rfl, word_two_pow (by norm_num)]) r50
  obtain ⟨e2, he2, h57⟩ := rc_pow hκ L hrd (a := 32) (by norm_num)
    (by rw [e55, show (4294967296 : ℕ) = 2 ^ 32 from rfl, word_two_pow (by norm_num)]) r57
  have hm1 : m = e1 := by rw [hr50] at h50; exact gen_pow_eq_iff (by omega) (by omega) h50
  have hm2 : m = e2 + 1 := by
    rw [hr50, h57, e56, show (2 : ℕ) = 2 ^ 1 from rfl, word_two_pow (by norm_num),
      ← pow_add] at m50
    exact gen_pow_eq_iff (by omega) (by omega) m50
  have h62 : σ (.n (val% «verify_sub» "kb[0]")) = 1 := by rw [e62, word_one]
  have h63 : σ (.n (val% «verify_sub» "kb[1]")) = gen ^ m := by rw [cp63, hr50]
  refine ⟨n, m, by omega, by omega, h39, by rw [h44, hne]; rfl, by omega, by omega, h15, hr50,
    [σ (.n (val% «verify_sub» "kb[2]")), σ (.n (val% «verify_sub» "kb[3]")), σ (.n (val% «verify_sub» "kb[4]")), σ (.n (val% «verify_sub» "kb[5]")), σ (.n (val% «verify_sub» "kb[6]")), σ (.n (val% «verify_sub» "kb[7]"))], rfl, ?_, ?_,
    fun s hs ↦ ?_, hn⟩
  · intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k
    · simp only [List.getElem_cons_zero]; rw [← hr50]; exact l50
    · exact l0
    · exact l1
    · exact l2
    · exact l3
    · exact l4
    · exact l5
  · intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k
    · simp only [List.getElem_cons_zero]; rw [← h62]; exact s0
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]; rw [← h63]; exact s1
    · exact s2
    · exact s3
    · exact s4
    · exact s5
    · exact s6
    · exact s7
  · change s < 8 at hs
    interval_cases s
    · exact h62
    · exact h63
    all_goals rfl

/-! ## The push total -/

theorem blockKappaSrc_lt : ∀ b < nPush, Tables.blockKappaSrc.getD b 0 < 8 := by
  native_decide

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

theorem push_adj : ∀ b < nPush, Tables.blockKappaAdj b ≠ 0 → Tables.blockKappaSrc.getD b 0 = 0 := by
  native_decide

theorem push_adj_le : ∀ b < nPush, Tables.blockKappaAdj b ≤ 19 := by
  native_decide

theorem pushKappa_lt {logMem : ℕ} {hs : List ℕ} (hh : ∀ x ∈ hs, x < 33) (hm : logMem ≤ 32)
    {b : ℕ} (hb : b < nPush) : pushKappa logMem hs b < 34 := by
  unfold pushKappa
  by_cases h0 : Tables.blockKappaAdj b = 0
  · have := kbase_le hh hm (Tables.blockKappaSrc.getD b 0); omega
  · rw [push_adj b hb h0]
    have := push_adj_le b hb
    simp only [List.cons_append, List.getD_cons_zero]
    omega

/-- One push block: `g_squares[kb[src]·g^adj] = g^(2^(κ + adj))` read at `g_squares·kb[src]`,
offset `adj`. -/
theorem push_read (hexp : ExpTables rd (σ (.n (val% «verify_sub» "g_squares")))) {kb q a : V} {k adj : ℕ} (hk : k + adj < 34)
    (hkb : σ kb = gen ^ k) (ha : σ a = σ (.n (val% «verify_sub» "g_squares")) * σ kb) (hq : LoadHolds rd (σ a) adj (σ q)) :
    σ q = gen ^ 2 ^ (k + adj) := by
  rw [ha, hkb, loadHolds_mul_gen_pow] at hq
  exact loadHolds_unique hq (hexp.1 _ hk)

theorem push_block (hexp : ExpTables rd (σ (.n (val% «verify_sub» "g_squares")))) {logMem : ℕ} {hs : List ℕ}
    (hh : ∀ x ∈ hs, x < 33) (hm : logMem ≤ 32)
    (hkbv : ∀ s < 8, σ (.n ((val% «verify_sub» "kb[0]") + s)) = gen ^ (([0, logMem] ++ hs).getD s 0))
    {b : ℕ} (hb : b < nPush) {q a : V}
    (ha : σ a = σ (.n (val% «verify_sub» "g_squares")) * σ (.n (132 + Tables.blockKappaSrc.getD b 0)))
    (hq : LoadHolds rd (σ a) (Tables.blockKappaAdj b) (σ q)) :
    σ q = gen ^ 2 ^ pushKappa logMem hs b :=
  push_read hexp (pushKappa_lt hh hm hb) (hkbv _ (blockKappaSrc_lt b hb)) ha hq

theorem push_loop (hexp : ExpTables rd (σ (.n (val% «verify_sub» "g_squares")))) {logMem : ℕ} {hs : List ℕ}
    (hh : ∀ x ∈ hs, x < 33) (hm : logMem ≤ 32)
    (hkbv : ∀ s < 8, σ (.n ((val% «verify_sub» "kb[0]") + s)) = gen ^ (([0, logMem] ++ hs).getD s 0)) :
    ∀ n < nPush, ∀ {nx : Prop},
      Stmt.HoldsList C rd σ ((List.range (n + 1)).flatMap vsPushStep) nx kret →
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
    rw [show vsPV 0 = 141 from rfl, push_block hexp hh hm hkbv (b := 0) (by have := nPush_eq; omega) m l]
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

/-- The push total of the memory's log `m` and the heights `hs`. -/
def pushTotal (m : ℕ) (hs : List ℕ) : ℕ := ((List.range nPush).map fun b ↦ 2 ^ pushKappa m hs b).sum

theorem push_sum_lt {logMem : ℕ} {hs : List ℕ} (hh : ∀ x ∈ hs, x < 33) (hm : logMem ≤ 32) :
    pushTotal logMem hs < 2 ^ 40 := by
  unfold pushTotal
  have hle := List.sum_le_length_nsmul ((List.range nPush).map fun b ↦ 2 ^ pushKappa logMem hs b)
    (2 ^ 33) (by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      exact Nat.pow_le_pow_right (by norm_num)
        (by have := pushKappa_lt hh hm (List.mem_range.1 hb); omega))
  simp only [List.length_map, List.length_range, smul_eq_mul] at hle
  have := nPush_eq
  omega

theorem vsPV_last : vsPV (nPush - 1) + 1 = 316 := by native_decide

/-- **The push total**: the bus depth (`316`) is `g^(log2Ceil Σ)` over the push blocks'
`Σ 2^κ_b`. -/
theorem vsPushT_holds {κ : ℕ} (hκ : κ ≤ 32) (hκ6 : 6 ≤ κ) (L : MemoryImage κ) (hrd : rd = L.read)
    (hC : CallRel.Le C (coreProgram.Rel rd)) (hexp : ExpTables rd (σ (.n (val% «verify_sub» "g_squares"))))
    {logMem : ℕ} {hs : List ℕ} (hh : ∀ x ∈ hs, x < 33) (hm : logMem ≤ 32)
    (hkbv : ∀ s < 8, σ (.n ((val% «verify_sub» "kb[0]") + s)) = gen ^ (([0, logMem] ++ hs).getD s 0))
    (h : Stmt.HoldsList C rd σ vsPushT next kret) :
    σ (.n (val% «verify_sub» "g_bus_mu")) = gen ^ log2Ceil (pushTotal logMem hs) ∧ log2Ceil (pushTotal logMem hs) < 34 ∧
      next := by
  unfold vsPushT at h
  rw [holdsList_append, nPush_eq] at h
  obtain ⟨hp, h⟩ := push_loop hexp hh hm hkbv 58 (by rw [nPush_eq]; norm_num) h
  simp only [Stmt.HoldsList, Stmt.Holds, vsCall, vsAlloc, List.map_cons, List.map_nil, Atom.Holds,
    true_and] at h
  obtain ⟨hc, hn⟩ := h
  replace hp : σ (.n (val% «verify_sub» "push_total@59")) = gen ^ pushTotal logMem hs := by rw [pushTotal, nPush_eq]; exact hp
  have hr := (log2_holds.1 hκ hκ6 L _ _ (hrd ▸ hexp) rd hrd _).1 (hC _ _ _ hc)
  rw [show vsPV 58 = 315 from rfl] at hr
  rw [hp, meaningLog2CeilExp_pow (by norm_num) (by have := push_sum_lt hh hm; omega)] at hr
  simp only [List.cons.injEq, and_true, Nat.zero_max] at hr
  exact ⟨hr.2, hr.1, hn⟩

end
end LeanVM.Guest.B1.VerifySub
