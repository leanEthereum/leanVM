/-
  Guest.Functions.Bits.Log2Placed

  `assert_small_g_power` and `log2_ceil_in_the_exponent`, placed and bounded: complete at every
  frame pointer on every memory defined below `2^κ` holding the exponent table, by a tree of at
  most their frames and buffers.
-/

module

public import Guest.Functions.Bits.Log2
public import Guest.Functions.Bits.Tables
public import Guest.CompletenessBounds.Bounded
import Guest.CompletenessBounds.BoundedE
public import Guest.Memory.Uniform
import Guest.ValRef
import Guest.Data.ValNames.assert_small_g_power
import Guest.Data.ValNames.log2_ceil_in_the_exponent__L
import Guest.Value.FieldBits
meta import Common.KernelRfl
import Guest.StmtsAppend
public import Guest.Data.NameStrings
public import Guest.Exact.Atoms
public import Guest.Exact.Every
public import Guest.Memory.PopsNil
public import Guest.Memory.Size
import Guest.Functions.Main.RelAtInE
import Guest.Memory.GuestWf
import Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum

/-!
# `assert_small_g_power` and `log2_ceil_in_the_exponent`, placed

* `assert_small_g_power` is a leaf: on `g^e`, `e < 2^36`, and the exponent
  table (`log2Lin sqE`, the `WIN_TAB_AT` words of `exponent_tables`) it returns, within its frame. Its
  range checks read the memory below `2^4` (`asg_rc_low`), its shares the table (`asg_shares`).
* `log2_ceil_in_the_exponent` at the floor `fl` hints the `34` bits of `N` into
  a run of its frame (read by no instruction), range checks `L` and `L - fl` below `34` (the memory
  below `2^6`), reads `g^(2^L)` (and above the floor `g^(2^(L-1))`) from the table and calls
  `assert_small_g_power` once (`L = fl`) or twice: on `g^N` and the table it returns `g^L`,
  `L = max fl (log2Ceil N)`, within `fs f + 2 · fs fn_idx% «assert_small_g_power»` words. Its walk
  (`lc_walk`) takes the check above the floor as the valuation says.
* `asg_completeAtBE`, `lce_completeAtBE`: the same by trees exact on the memory (`Tree.Every (ExactAt …)`). `assert_small_g_power`'s digits (`asgHint`) are its honest
  valuation's (`asg_holds_ofD`); `log2_ceil_in_the_exponent`'s bits (`lcSites`) are its frame's words (`lcBits`, `N`'s
  bits) and its `⌈log₂⌉` theirs (`bitsNat_bits`, `clog2_eq_log2Ceil`); every other computed hint of
  either body is pinned locally (none is: `asg_sites`, `lc_sites`).
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open Common.KeccakHash Iop
  Common.Parameters
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common

@[expose] public section

/-! ## The template

`log2_ceil_in_the_exponent`'s expansion at the floor `fl` (`lcBody`), equal to both specializations by
kernel evaluation; the placed run below walks it. -/

/-- The check above the floor: `g_N · g⁻¹ / g_squares[g^(L-1)]` a small g-power. -/
def lcMin : List Stmt :=
  [.atom (.const (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#0")) invGenWord), .atom (.mul (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#1")) (.n (valf% «log2_ceil_in_the_exponent» "g_N")) (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#0"))),
    .atom (.const (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#2")) invGenWord), .atom (.mul (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#3")) (.n (valf% «log2_ceil_in_the_exponent» "g_log")) (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#2"))),
    .atom (.mul (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#4")) (.n (valf% «log2_ceil_in_the_exponent» "g_squares")) (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#3"))), .atom (.load (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#5")) (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#4")) 0),
    .atom (.mul (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#1")) (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#6")) (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#5"))), .call fn_idx% «assert_small_g_power» [.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#6"), .n (valf% «log2_ceil_in_the_exponent» "g_squares")] []]

/-- The expansion of `log2_ceil_in_the_exponent` at the floor `fl`, 34 bits. -/
def lcBody (fl : ℕ) : List Stmt :=
  [.atom (.hint (.bitsExp (.n (valf% «log2_ceil_in_the_exponent» "g_N")) 34 (.stack ((List.range 34).map fun k => .n ((valf% «log2_ceil_in_the_exponent» "bits[0]") + k))))),
    .atom (.hint (.log2Ceil (.stack ((List.range 34).map fun k => .n ((valf% «log2_ceil_in_the_exponent» "bits[0]") + k))) 34 fl (.n (valf% «log2_ceil_in_the_exponent» "g_log")))),
    .atom (.const (.n (valf% «log2_ceil_in_the_exponent» "s3#0")) (word (2 ^ 33) 0)),
    .atom (.rangeCheck (.n (valf% «log2_ceil_in_the_exponent» "g_log")) (.n (valf% «log2_ceil_in_the_exponent» "s3#1")) (.n (valf% «log2_ceil_in_the_exponent» "s3#2")) (.n (valf% «log2_ceil_in_the_exponent» "s3#3")) (.n (valf% «log2_ceil_in_the_exponent» "s3#0"))),
    .atom (.const (.n (valf% «log2_ceil_in_the_exponent» "s4#0")) (word (2 ^ 33) 0)), .atom (.const (.n (valf% «log2_ceil_in_the_exponent» "s4#1")) (word (2 ^ fl) 0)),
    .atom (.mul (.n (valf% «log2_ceil_in_the_exponent» "g_log")) (.n (valf% «log2_ceil_in_the_exponent» "s4#2")) (.n (valf% «log2_ceil_in_the_exponent» "s4#1"))),
    .atom (.rangeCheck (.n (valf% «log2_ceil_in_the_exponent» "s4#2")) (.n (valf% «log2_ceil_in_the_exponent» "s4#3")) (.n (valf% «log2_ceil_in_the_exponent» "s4#4")) (.n (valf% «log2_ceil_in_the_exponent» "s4#5")) (.n (valf% «log2_ceil_in_the_exponent» "s4#0"))),
    .atom (.mul (.n (valf% «log2_ceil_in_the_exponent» "s5#0")) (.n (valf% «log2_ceil_in_the_exponent» "g_squares")) (.n (valf% «log2_ceil_in_the_exponent» "g_log"))), .atom (.load (.n (valf% «log2_ceil_in_the_exponent» "s5#1")) (.n (valf% «log2_ceil_in_the_exponent» "s5#0")) 0),
    .atom (.mul (.n (valf% «log2_ceil_in_the_exponent» "s5#1")) (.n (valf% «log2_ceil_in_the_exponent» "s5#2")) (.n (valf% «log2_ceil_in_the_exponent» "g_N"))), .call fn_idx% «assert_small_g_power» [.n (valf% «log2_ceil_in_the_exponent» "s5#2"), .n (valf% «log2_ceil_in_the_exponent» "g_squares")] [],
    .atom (.const (.n (valf% «log2_ceil_in_the_exponent» "s6#0")) (word (2 ^ fl) 0)), .atom (.add (.n (valf% «log2_ceil_in_the_exponent» "s6#1")) (.n (valf% «log2_ceil_in_the_exponent» "g_log")) (.n (valf% «log2_ceil_in_the_exponent» "s6#0"))),
    .ite (.n (valf% «log2_ceil_in_the_exponent» "s6#1")) [] lcMin, .atom (.copy (.n (valf% «log2_ceil_in_the_exponent» "s7#0")) (.n (valf% «log2_ceil_in_the_exponent» "g_log"))), .ret [.n (valf% «log2_ceil_in_the_exponent» "s7#0")]]

theorem log2_ceil_in_the_exponent_L0_L34_body : Fn.body fn% «log2_ceil_in_the_exponent__L0_L34» =
    lcBody 0 := by kernel_rfl

theorem log2_ceil_in_the_exponent_L16_L34_body : Fn.body fn% «log2_ceil_in_the_exponent__L16_L34» =
    lcBody 16 := by kernel_rfl

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## The layouts -/

/-- The exponent table at `sqE` (`ExpTables`, as words). -/
def log2Lin (sqE : ℕ) : Main.Layout := [(sqE, expTableWords)]

theorem length_expTableWords : expTableWords.length = winTabAt := by
  simp [expTableWords, length_etWordsN, winTabAt]

theorem memL_single {rd : Reader} {b : ℕ} {w : List E} (h : MemL rd [(b, w)]) :
    ReadsAt rd (ofK (Common.Parameters.addressOfIndex b)) w := h (b, w) (List.mem_singleton_self _)

theorem expTables_of_memL {rd : Reader} {sqE : ℕ} (h : MemL rd (log2Lin sqE)) :
    ExpTables rd (ofK (Common.Parameters.addressOfIndex sqE)) := by
  refine (expTables_iff_words _ _).2 fun o ho ↦ ?_
  have := memL_single h o (by rw [length_expTableWords]; exact ho)
  rwa [← List.getD_eq_getElem _ (0 : E)] at this

theorem limb_ofK_gpow_gen_off (b n off : ℕ) :
    (ofK (Common.Parameters.addressOfIndex b) * gen ^ n).limb 0 * Common.Parameters.addressOfIndex off =
        Common.Parameters.addressOfIndex (b + n + off) := by
  rw [gen_pow_eq_ofK, ← ofK_mul, limb_ofK]
  simp only [Fin.isValue, Fin.val_zero, ↓reduceIte]
  rw [gpow_add', gpow_add']

theorem regionL_log2Lin {sqE i : ℕ} (h1 : sqE ≤ i) (h2 : i < sqE + winTabAt) :
    RegionL (log2Lin sqE) i :=
  ⟨_, List.mem_singleton_self _, h1, by rw [length_expTableWords]; exact h2⟩

theorem allocDsts_inK (c : V) (es : List Ev) : allocDsts (.inK c :: es) = allocDsts es := rfl
theorem allocs_inK (σ : Val) (c : V) (es : List Ev) : allocs σ (.inK c :: es) = allocs σ es := rfl
theorem addrs_inK (c : V) (es : List Ev) : addrs (.inK c :: es) = addrs es := rfl
theorem calls_inK (c : V) (es : List Ev) : calls (.inK c :: es) = calls es := rfl
theorem loadAddrs_inK (σ : Val) (c : V) (es : List Ev) :
    loadAddrs σ (.inK c :: es) = loadAddrs σ es := rfl
theorem allocDsts_app (a b : List Ev) : allocDsts (a ++ b) = allocDsts a ++ allocDsts b :=
  List.filterMap_append
theorem allocs_app (σ : Val) (a b : List Ev) : allocs σ (a ++ b) = allocs σ a ++ allocs σ b :=
  List.filterMap_append
theorem addrs_app (a b : List Ev) : addrs (a ++ b) = addrs a ++ addrs b := List.filterMap_append
theorem calls_app (a b : List Ev) : calls (a ++ b) = calls a ++ calls b := List.filterMap_append
theorem loadAddrs_app (σ : Val) (a b : List Ev) :
    loadAddrs σ (a ++ b) = loadAddrs σ a ++ loadAddrs σ b := List.filterMap_append

/-! ## `assert_small_g_power`, placed -/

/-- The shares `assert_small_g_power` reads, from the exponent table. -/
theorem asg_shares {rd : Reader} {q : E} (ht : ExpTables rd q) (e : ℕ) :
    ∀ j < 9, LoadHolds rd (q * gen ^ (e / 16 ^ j % 16)) (34 + 16 * j)
      (gen ^ (e / 16 ^ j % 16 * 16 ^ j)) := fun _ hj ↦ asg_load ht hj (Nat.mod_lt _ (by decide))

/-- A digit's range check against `g^15` on a memory defined below `2^κ`, `4 ≤ κ`. -/
theorem asg_rc_low {κ : ℕ} (hκ4 : 4 ≤ κ) {rd : Reader} (hlow : LowDef κ rd) {n : ℕ}
    (hn : n < 16) : ∃ y t1 t2 : E, LoadHolds rd (gen ^ n) 0 t1 ∧
      word (2 ^ (16 - 1)) 0 = gen ^ n * y ∧ LoadHolds rd y 0 t2 := by
  obtain ⟨a, b, c⟩ := rc_complete_low hlow (K := 16)
    (le_trans (by decide) (Nat.pow_le_pow_right (by decide) hκ4)) hn
  refine ⟨_, _, _, by rw [gen_pow_eq_ofK]; exact a, ?_, c⟩
  rw [word_two_pow (by norm_num), gen_pow_eq_ofK, gen_pow_eq_ofK]
  exact b

/-- `assert_small_g_power`'s statements before its `ret`. -/
def asgPre : List Stmt :=
  asgHead ⧺ ((List.range 8).map asgBlk).flatten ⧺ [.atom (.assertEq (.n (val% «assert_small_g_power» "rebuilt@9")) (.n (val% «assert_small_g_power» "x")))]

theorem asgBody_split : asgBody = asgPre ⧺ [.ret []] := by
  simp only [asgBody, asgPre, List.append_assoc, List.singleton_append]

theorem asgPre_straight : asgPre.all Main.Stmt.straight = true := by decide +kernel

theorem asgPre_loads : asgPre.filterMap Stmt.loadS =
    (List.range 9).map fun j ↦ (.n (asgPtr j), 34 + 16 * j) := by decide +kernel

theorem asg_not_loop : coreProgram.loop fn_idx% «assert_small_g_power» = false := by
  rw [Program.loop_of_find? find_assert_small_g_power]; decide +kernel

/-- `assert_small_g_power`'s computed hint: the nine digits of its argument's exponent. -/
def asgHint : Atom :=
  .hint (.digitsExp (.n (val% «assert_small_g_power» "x")) 36 9 4 0 none (.stack [.n (val% «assert_small_g_power» "digits[0]"), .n (val% «assert_small_g_power» "digits[1]"), .n (val% «assert_small_g_power» "digits[2]"), .n (val% «assert_small_g_power» "digits[3]"), .n (val% «assert_small_g_power» "digits[4]"), .n (val% «assert_small_g_power» "digits[5]"), .n (val% «assert_small_g_power» "digits[6]"), .n (val% «assert_small_g_power» "digits[7]"), .n (val% «assert_small_g_power» "digits[8]")]))

theorem asg_sites : Stmt.blockNextOk (fun a => isComputed a && !decide (a ∈ [asgHint])) pinsInverse
    (Fn.body fn% «assert_small_g_power») = true := by
  decide +kernel

theorem asg_noWit : Stmt.noWitList (Fn.body fn% «assert_small_g_power») = true := by decide +kernel

/-- **The digits hint is exact** on a valuation holding `g^e`'s digits. -/
theorem asgHint_exact {rd : Reader} {σ : Val} {e : ℕ} (he : e < 2 ^ 36) (e0 : σ (.n (val% «assert_small_g_power» "x")) = gen ^ e)
    (ed : ∀ j < 9, σ (.n (j + (val% «assert_small_g_power» "digits[0]"))) = gen ^ (e / 16 ^ j % 16)) : asgHint.Exact rd σ := by
  refine ⟨e, 0, he, by rw [e0, gen_pow_eq_ofK], rfl, ?_⟩
  have hl : Dest.words rd σ (.stack [.n (val% «assert_small_g_power» "digits[0]"), .n (val% «assert_small_g_power» "digits[1]"), .n (val% «assert_small_g_power» "digits[2]"), .n (val% «assert_small_g_power» "digits[3]"), .n (val% «assert_small_g_power» "digits[4]"), .n (val% «assert_small_g_power» "digits[5]"), .n (val% «assert_small_g_power» "digits[6]"), .n (val% «assert_small_g_power» "digits[7]"), .n (val% «assert_small_g_power» "digits[8]")]) =
      (List.range 9).map fun j => σ (.n (j + (val% «assert_small_g_power» "digits[0]"))) := rfl
  rw [hl]
  refine List.map_congr_left fun j hj => ?_
  have hj : j < 9 := List.mem_range.mp hj
  rw [ed j hj, gen_pow_eq_ofK, ite_eq_right (show ¬ 128 ≤ 0 + 4 * j by omega), Nat.zero_add, Nat.shiftRight_eq_div_pow,
    show 2 ^ (4 * j) = 16 ^ j by rw [pow_mul]; rfl]

/-- **`assert_small_g_power`'s tree on a memory holding the exponent table**: of its frame's words, popping nothing,
every node exact on the memory. -/
theorem asg_relAtInT (κ : ℕ) (hκ4 : 4 ≤ κ) (sqE e : ℕ) (he : e < 2 ^ 36) (fp : ℕ) (rd : Reader)
    (hlow : LowDef κ rd) (hLin : MemL rd (log2Lin sqE)) :
    RelAtInT coreProgram fs cert rd (RegionL (log2Lin sqE)) (RegionL []) fp (fs fn_idx% «assert_small_g_power»)
      fn_idx% «assert_small_g_power» [gen ^ e, ofK (Common.Parameters.addressOfIndex sqE)] []
      (fun t => t.pops coreProgram rd = [] ∧ t.Every (ExactAt coreProgram rd)) := by
  have h := relAtInT_leafBE (fs := fs) (cert := cert) (Q := fun rd => ExactAt coreProgram rd)
    find_assert_small_g_power asg_not_loop κ (log2Lin sqE) [gen ^ e, ofK (Common.Parameters.addressOfIndex sqE)] [] []
    (fun _ ↦ []) (fun _ ↦ []) (fun _ ↦ List.Forall₂.nil) ?_ fp rd hlow (fun q hq ↦ absurd hq (by simp [bufL]))
    hLin
  · simpa only [List.sum_nil, Nat.add_zero] using h
  clear hlow hLin rd fp
  intro fp rd hlow _ hLin
  have ht := expTables_of_memL hLin
  obtain ⟨σ, e0, e1, ep, ed, hh⟩ := asg_holds_ofD (C := fun _ _ _ ↦ True) (rd := rd)
    (by simpa using he) (fun _ ↦ asg_rc_low hκ4 hlow (Nat.mod_lt _ (by decide))) (asg_shares ht e)
  have hh' : Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (Fn.body fn% «assert_small_g_power») False
      (fun rs ↦ rs = []) := by rw [assert_small_g_power_body]; exact hh
  have hsat := walk_sat (P := coreProgram) _
    (coreProgram_wf _ (List.mem_of_find?_eq_some find_assert_small_g_power)) hh'
  have hw : walk σ (Fn.body fn% «assert_small_g_power») = .ret (asgPre.flatMap (Main.slEvs σ)) []
      := by
    rw [assert_small_g_power_body, asgBody_split, Main.walk_straight σ _ _ asgPre_straight]
  rw [hw] at hsat
  obtain ⟨i1, i2, i3, i4⟩ := Main.straight_parts σ asgPre asgPre_straight
  have ha : asgPre.filterMap Main.Stmt.allocSz = [] := by decide +kernel
  have hd : asgPre.filterMap Main.Stmt.addrS = [] := by decide +kernel
  have hc : asgPre.filterMap Main.Stmt.callS = [] := by decide +kernel
  rw [ha] at i1 i2
  rw [hd] at i3
  rw [hc] at i4
  have hes : ∀ e ∈ asgPre.flatMap (Main.slEvs σ), e.Holds rd σ := fun e he ↦ (hsat.1 e he).1
  have hnw := walk_noWit (σ := σ) _ asg_noWit
  rw [hw] at hnw
  refine ⟨σ, asgPre.flatMap (Main.slEvs σ), [], by
      rw [show Fn.params fn% «assert_small_g_power» = [.n (val% «assert_small_g_power» "x"), .n (val% «assert_small_g_power» "g_squares")] from rfl]; simp [e0, e1], hw,
          rfl, hes, i4, i3, i2, by rw [i1]; rfl, fun A hA ↦ ?_, splice_nil_of _ _ hnw (by simp),
    exactAt_of_walk find_assert_small_g_power hw (exact_of_sites asg_sites hw hes fun a ha _ ↦ ?_)⟩
  · rw [loadAddrs_straight σ _ asgPre_straight, asgPre_loads] at hA
    simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at hA
    obtain ⟨j, hj, rfl⟩ := hA
    refine ⟨sqE + e / 16 ^ j % 16 + (34 + 16 * j), by rw [ep j hj, limb_ofK_gpow_gen_off], Or.inr ?_⟩
    have : e / 16 ^ j % 16 < 16 := Nat.mod_lt _ (by decide)
    have hwt : 34 + 16 * 9 ≤ winTabAt := by decide
    exact regionL_log2Lin (by omega) (by omega)
  · rw [List.mem_singleton.mp ha]
    exact asgHint_exact he e0 ed

/-- **`assert_small_g_power`, placed, bounded and exact**: within its frame, by a tree popping nothing, every node
exact on the memory. -/
theorem asg_completeAtBE (κ : ℕ) (hκ4 : 4 ≤ κ) (sqE e : ℕ) (he : e < 2 ^ 36) :
    CompleteAtDTBR fs cert κ fn_idx% «assert_small_g_power» (log2Lin sqE)
      [gen ^ e, ofK (Common.Parameters.addressOfIndex sqE)] (Returns [])
      (fun rd t => t.pops coreProgram rd = [] ∧ t.Every (ExactAt coreProgram rd)) (fs fn_idx% «assert_small_g_power») :=
  fun fp ↦ ⟨fs fn_idx% «assert_small_g_power», [], [], [], le_rfl, ⟨rfl, rfl⟩, fun q hq ↦ absurd hq (by simp),
    disj_nil, fun rd hlow hL ↦ asg_relAtInT κ hκ4 sqE e he fp rd hlow (by simpa using hL)⟩

/-- **A words bound of `assert_small_g_power`'s trees is at least its frame**, where a memory holds the exponent
table. -/
theorem asg_fs_le {κ : ℕ} (hκ4 : 4 ≤ κ) {sqE B : ℕ}
    (hT : TotalLe coreProgram fs fn_idx% «assert_small_g_power» (fun _ ↦ B))
    (hex : ∃ rd, LowDef κ rd ∧ MemL rd (log2Lin sqE)) : fs fn_idx% «assert_small_g_power» ≤ B := by
  obtain ⟨rd, hl, hm⟩ := hex
  obtain ⟨t, ⟨hn, hv, hb, -, ht, -⟩, -⟩ := asg_relAtInT (fs := fs) (cert := fun _ _ ↦ 0) κ hκ4 sqE 0
    (by norm_num) 0 rd hl hm
  rw [← ht]
  exact hT rd t _ _ hn hv hb

/-! ## `log2_ceil_in_the_exponent`'s walk -/

/-- The statements before the check above the floor. -/
def lcHead (fl : ℕ) : List Stmt := (lcBody fl).take 14

theorem lcBody_split (fl : ℕ) : lcBody fl =
    lcHead fl ++ (.ite (.n (valf% «log2_ceil_in_the_exponent» "s6#1")) [] lcMin :: [.atom (.copy (.n (valf% «log2_ceil_in_the_exponent» "s7#0")) (.n (valf% «log2_ceil_in_the_exponent» "g_log"))), .ret [.n (valf% «log2_ceil_in_the_exponent» "s7#0")]]) := rfl

theorem lcHead_straight (fl : ℕ) : (lcHead fl).all Main.Stmt.straight = true := rfl

theorem lcMin_straight : lcMin.all Main.Stmt.straight = true := rfl

/-- A straight block, then the rest: its events, then the rest's walk. -/
theorem walk_straight_pre (σ : Val) : ∀ (pre rest : List Stmt), pre.all Main.Stmt.straight = true →
    walk σ (pre ++ rest) = (walk σ rest).pre (pre.flatMap (Main.slEvs σ))
  | [], rest, _ => by rw [List.nil_append]; cases walk σ rest <;> rfl
  | s :: pre, rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.cons_append, walk, walk_straight_pre σ pre rest h.2, Main.walk1_straight σ s h.1,
      List.flatMap_cons]
    cases walk σ rest <;> simp [Out.seq, Out.pre]

/-- The events of `log2_ceil_in_the_exponent` at the floor `fl`. -/
noncomputable def lcEvs (fl : ℕ) (σ : Val) : List Ev :=
  (lcHead fl).flatMap (Main.slEvs σ) ++ (.inK (.n (valf% «log2_ceil_in_the_exponent» "s6#1")) ::
    ((if σ (.n (valf% «log2_ceil_in_the_exponent» "s6#1")) = 0 then [] else lcMin).flatMap (Main.slEvs σ) ++
      [.atom (.copy (.n (valf% «log2_ceil_in_the_exponent» "s7#0")) (.n (valf% «log2_ceil_in_the_exponent» "g_log")))]))

theorem lc_walk (fl : ℕ) (σ : Val) : walk σ (lcBody fl) = .ret (lcEvs fl σ) [.n (valf% «log2_ceil_in_the_exponent» "s7#0")] := by
  rw [lcBody_split, walk_straight_pre σ _ _ (lcHead_straight fl), walk, walk1,
    show [Stmt.atom (.copy (.n (valf% «log2_ceil_in_the_exponent» "s7#0")) (.n (valf% «log2_ceil_in_the_exponent» "g_log"))), .ret [.n (valf% «log2_ceil_in_the_exponent» "s7#0")]] = [Stmt.atom (.copy (.n (valf% «log2_ceil_in_the_exponent» "s7#0")) (.n (valf% «log2_ceil_in_the_exponent» "g_log")))] ⧺
      [.ret [.n (valf% «log2_ceil_in_the_exponent» "s7#0")]] from rfl, Main.walk_straight σ _ _ rfl]
  by_cases h : σ (.n (valf% «log2_ceil_in_the_exponent» "s6#1")) = 0
  · simp [h, lcEvs, walk, Out.seq, Out.pre, Main.slEvs]
  · simp [h, lcEvs, Out.seq, Out.pre, walk_straight_fall σ lcMin lcMin_straight, Main.slEvs]

/-- The asserted call on `g^(2^L) / g_N`. -/
def lcCall1 : Call := ⟨fn_idx% «assert_small_g_power», [.n (valf% «log2_ceil_in_the_exponent» "s5#2"), .n (valf% «log2_ceil_in_the_exponent» "g_squares")], [], true⟩

/-- The asserted call above the floor. -/
def lcCall2 : Call := ⟨fn_idx% «assert_small_g_power», [.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#6"), .n (valf% «log2_ceil_in_the_exponent» "g_squares")], [], true⟩

theorem lcEvs_parts (fl : ℕ) (σ : Val) :
    allocDsts (lcEvs fl σ) = [] ∧ allocs σ (lcEvs fl σ) = [] ∧
      addrs (lcEvs fl σ) = [] ∧
      calls (lcEvs fl σ) = lcCall1 :: (if σ (.n (valf% «log2_ceil_in_the_exponent» "s6#1")) = 0 then [] else [lcCall2]) ∧
      loadAddrs σ (lcEvs fl σ) = (σ (.n (valf% «log2_ceil_in_the_exponent» "s5#0"))).limb 0 * addressOfIndex 0 ::
        (if σ (.n (valf% «log2_ceil_in_the_exponent» "s6#1")) = 0 then [] else [(σ (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#4"))).limb 0 * addressOfIndex 0]) := by
  obtain ⟨a1, a2, a3, a4⟩ := Main.straight_parts σ _ (lcHead_straight fl)
  obtain ⟨b1, b2, b3, b4⟩ := Main.straight_parts σ _ lcMin_straight
  have la := loadAddrs_straight σ _ (lcHead_straight fl)
  have lb := loadAddrs_straight σ _ lcMin_straight
  have h1 : (lcHead fl).filterMap Main.Stmt.allocSz = [] := rfl
  have h2 : (lcHead fl).filterMap Main.Stmt.addrS = [] := rfl
  have h3 : (lcHead fl).filterMap Main.Stmt.callS =
      [(none, fn_idx% «assert_small_g_power», [.n (valf% «log2_ceil_in_the_exponent» "s5#2"), .n (valf% «log2_ceil_in_the_exponent» "g_squares")], [])] := rfl
  have h4 : (lcHead fl).filterMap Stmt.loadS = [(.n (valf% «log2_ceil_in_the_exponent» "s5#0"), 0)] := rfl
  have m1 : lcMin.filterMap Main.Stmt.allocSz = [] := rfl
  have m2 : lcMin.filterMap Main.Stmt.addrS = [] := rfl
  have m3 : lcMin.filterMap Main.Stmt.callS =
      [(none, fn_idx% «assert_small_g_power», [.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#6"), .n (valf% «log2_ceil_in_the_exponent» "g_squares")], [])] := rfl
  have m4 : lcMin.filterMap Stmt.loadS = [(.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#4"), 0)] := rfl
  rw [h1] at a1 a2
  rw [h2] at a3
  rw [h3] at a4
  rw [h4] at la
  rw [m1] at b1 b2
  rw [m2] at b3
  rw [m3] at b4
  rw [m4] at lb
  unfold lcEvs
  by_cases h : σ (.n (valf% «log2_ceil_in_the_exponent» "s6#1")) = 0
  · simp only [h, ↓reduceIte, List.flatMap_nil, List.nil_append, allocDsts_app, allocs_app,
      addrs_app, calls_app, loadAddrs_app, a1, a2, a3, a4, la]
    refine ⟨rfl, rfl, rfl, rfl, rfl⟩
  · simp only [h, ↓reduceIte, allocDsts_app, allocs_app, addrs_app, calls_app, loadAddrs_app,
      allocDsts_inK, allocs_inK, addrs_inK, calls_inK, loadAddrs_inK, a1, a2, a3, a4, la, b1, b2,
      b3, b4, lb]
    refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `log2_ceil_in_the_exponent`'s body under any call relation, valuation and continuation. -/
theorem lc_holds_iff (fl : ℕ) (C : CallRel) (rd : Reader) (σ : Val) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (lcBody fl) False kret ↔
      σ (.n (valf% «log2_ceil_in_the_exponent» "s3#0")) = word (2 ^ 33) 0 ∧
      (LoadHolds rd (σ (.n (valf% «log2_ceil_in_the_exponent» "g_log"))) 0 (σ (.n (valf% «log2_ceil_in_the_exponent» "s3#2"))) ∧ σ (.n (valf% «log2_ceil_in_the_exponent» "s3#0")) = σ (.n (valf% «log2_ceil_in_the_exponent» "g_log")) * σ (.n (valf% «log2_ceil_in_the_exponent» "s3#1")) ∧
        LoadHolds rd (σ (.n (valf% «log2_ceil_in_the_exponent» "s3#1"))) 0 (σ (.n (valf% «log2_ceil_in_the_exponent» "s3#3")))) ∧
      σ (.n (valf% «log2_ceil_in_the_exponent» "s4#0")) = word (2 ^ 33) 0 ∧ σ (.n (valf% «log2_ceil_in_the_exponent» "s4#1")) = word (2 ^ fl) 0 ∧
      σ (.n (valf% «log2_ceil_in_the_exponent» "g_log")) = σ (.n (valf% «log2_ceil_in_the_exponent» "s4#2")) * σ (.n (valf% «log2_ceil_in_the_exponent» "s4#1")) ∧
      (LoadHolds rd (σ (.n (valf% «log2_ceil_in_the_exponent» "s4#2"))) 0 (σ (.n (valf% «log2_ceil_in_the_exponent» "s4#4"))) ∧ σ (.n (valf% «log2_ceil_in_the_exponent» "s4#0")) = σ (.n (valf% «log2_ceil_in_the_exponent» "s4#2")) * σ (.n (valf% «log2_ceil_in_the_exponent» "s4#3")) ∧
        LoadHolds rd (σ (.n (valf% «log2_ceil_in_the_exponent» "s4#3"))) 0 (σ (.n (valf% «log2_ceil_in_the_exponent» "s4#5")))) ∧
      σ (.n (valf% «log2_ceil_in_the_exponent» "s5#0")) = σ (.n (valf% «log2_ceil_in_the_exponent» "g_squares")) * σ (.n (valf% «log2_ceil_in_the_exponent» "g_log")) ∧ LoadHolds rd (σ (.n (valf% «log2_ceil_in_the_exponent» "s5#0"))) 0 (σ (.n (valf% «log2_ceil_in_the_exponent» "s5#1"))) ∧
      σ (.n (valf% «log2_ceil_in_the_exponent» "s5#1")) = σ (.n (valf% «log2_ceil_in_the_exponent» "s5#2")) * σ (.n (valf% «log2_ceil_in_the_exponent» "g_N")) ∧
      C fn_idx% «assert_small_g_power» [σ (.n (valf% «log2_ceil_in_the_exponent» "s5#2")), σ (.n (valf% «log2_ceil_in_the_exponent» "g_squares"))] [] ∧
      σ (.n (valf% «log2_ceil_in_the_exponent» "s6#0")) = word (2 ^ fl) 0 ∧ σ (.n (valf% «log2_ceil_in_the_exponent» "s6#1")) = σ (.n (valf% «log2_ceil_in_the_exponent» "g_log")) + σ (.n (valf% «log2_ceil_in_the_exponent» "s6#0")) ∧
      (IsInK (σ (.n (valf% «log2_ceil_in_the_exponent» "s6#1"))) ∧ (σ (.n (valf% «log2_ceil_in_the_exponent» "s6#1")) ≠ 0 →
        σ (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#0")) = invGenWord ∧ σ (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#1")) = σ (.n (valf% «log2_ceil_in_the_exponent» "g_N")) * σ (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#0")) ∧ σ (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#2")) = invGenWord ∧
        σ (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#3")) = σ (.n (valf% «log2_ceil_in_the_exponent» "g_log")) * σ (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#2")) ∧ σ (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#4")) = σ (.n (valf% «log2_ceil_in_the_exponent» "g_squares")) * σ (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#3")) ∧
        LoadHolds rd (σ (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#4"))) 0 (σ (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#5"))) ∧ σ (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#1")) = σ (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#6")) * σ (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#5")) ∧
        C fn_idx% «assert_small_g_power» [σ (.n (valf% «log2_ceil_in_the_exponent» "s6.t.s0#6")), σ (.n (valf% «log2_ceil_in_the_exponent» "g_squares"))] [])) ∧
      σ (.n (valf% «log2_ceil_in_the_exponent» "s7#0")) = σ (.n (valf% «log2_ceil_in_the_exponent» "g_log")) ∧ kret [σ (.n (valf% «log2_ceil_in_the_exponent» "s7#0"))] := by
  rw [lcBody]
  simp only [Stmt.HoldsList]
  simp only [holds_ite_noRet (.n (valf% «log2_ceil_in_the_exponent» "s6#1")) [] lcMin rfl rfl]
  simp only [lcMin, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil, true_and,
    and_true, implies_true]

/-! ## `log2_ceil_in_the_exponent`, placed -/

/-- `assert_small_g_power`'s call on `g^e` and the table at `sqE`. -/
def asgKid (sqE e : ℕ) : Kid :=
  ⟨fn_idx% «assert_small_g_power», true, [gen ^ e, ofK (Common.Parameters.addressOfIndex sqE)], log2Lin sqE,
    Returns []⟩

/-- The run of its frame `log2_ceil_in_the_exponent` hints the bits into. -/
def lcBits : List V := (List.range 34).map fun k => .n (2 + k)

/-- `log2_ceil_in_the_exponent`'s computed hints: the bits of its argument's exponent into its frame, and their
`⌈log₂⌉` above the floor. -/
def lcSites (fl : ℕ) : List Atom :=
  [.hint (.bitsExp (.n (valf% «log2_ceil_in_the_exponent» "g_N")) 34 (.stack lcBits)), .hint (.log2Ceil (.stack lcBits) 34 fl (.n (valf% «log2_ceil_in_the_exponent» "g_log")))]

theorem lc_sites : ∀ fl < 34,
    Stmt.blockNextOk (fun a => isComputed a && !decide (a ∈ lcSites fl)) pinsInverse (lcBody fl) = true := by
  decide +kernel

/-- The integer of a number's bit words is the number. -/
theorem bitsNat_bits {N n : ℕ} (hN : N < 2 ^ n) :
    bitsNat ((List.range n).map fun j => Prover.Exec.bitWord (N.testBit j)) n = N := by
  have key : ∀ m ≤ n, (List.range m).foldl (fun w j => if ((List.range n).map fun j =>
      Prover.Exec.bitWord (N.testBit j)).getD j 0 = 0 then w else w + 2 ^ j) 0 = bitsVal N.testBit m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil, bitsVal,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
      cases h : N.testBit m <;> simp [h, Prover.Exec.bitWord]
  rw [bitsNat, key n le_rfl, bitsVal_testBit hN]

theorem clog2_eq_log2Ceil (w : ℕ) : clog2 w = log2Ceil w := by
  unfold clog2 log2Ceil bitLength
  split_ifs <;> omega

/-- **`log2_ceil_in_the_exponent` at the floor `fl`, placed and exact**: on `g^N`, `N < 2^34`, and the
exponent table it returns `g^L`, `L = max fl (log2Ceil N) < 34`, the hinted bits of `N` in its
frame, within its frame and two frames of `assert_small_g_power`, by a tree every node of which is exact on the memory: its bits are
`N`'s, its `⌈log₂⌉` theirs. -/
theorem lce_completeAtBE (fl : ℕ) (hfl : fl < 34) {name : FnId} {fn : Fn}
    (hf : coreProgram.find? name = some fn) (hp : fn.params = [.n (valf% «log2_ceil_in_the_exponent» "g_N"), .n (valf% «log2_ceil_in_the_exponent» "g_squares")])
    (hb : fn.body = lcBody fl) (hl : coreProgram.loop name = false) (κ : ℕ) (hκ6 : 6 ≤ κ)
    (N sqE : ℕ) (hN : N < 2 ^ 34) (hL : max fl (log2Ceil N) < 34) :
    CompleteAtDTBR fs cert κ name (log2Lin sqE) [gen ^ N, ofK (Common.Parameters.addressOfIndex sqE)]
      (Returns [gen ^ max fl (log2Ceil N)]) (fun rd t => t.Every (ExactAt coreProgram rd))
      (fs name + 2 * fs fn_idx% «assert_small_g_power») := by
  intro fp
  set L := max fl (log2Ceil N) with hLdef
  set b := fp + fs name with hbdef
  set q : E := ofK (Common.Parameters.addressOfIndex sqE) with hq
  have hle : N ≤ 2 ^ L := log2Ceil_le_iff.mp (le_max_right _ _)
  have hflL : fl ≤ L := le_max_left _ _
  have h2L : 2 ^ L < 2 ^ 34 := Nat.pow_lt_pow_right (by decide) hL
  -- above the floor, `2^(L-1) < N`
  have hlow : L ≠ fl → 2 ^ (L - 1) < N := fun hne ↦ by
    have : L = log2Ceil N := by
      rcases max_choice fl (log2Ceil N) with h | h
      · exact absurd (hLdef.trans h) hne
      · exact hLdef.trans h
    exact lt_log2Ceil_iff.mp (by omega)
  have hL1 : L ≠ fl → 2 ^ (L - 1) < 2 ^ 34 := fun _ ↦ Nat.pow_lt_pow_right (by decide) (by omega)
  clear_value L
  let extra : List Kid := if L = fl then [] else [asgKid sqE (N - (2 ^ (L - 1) + 1))]
  let kids : List Kid := asgKid sqE (2 ^ L - N) :: extra
  have hκ4 : 4 ≤ κ := by omega
  let Tk : Reader → List (Tree → Prop) := fun rd =>
    (kids.map fun _ (t : Tree) => t.pops coreProgram rd = []).map fun T t => T t ∧ t.Every (ExactAt coreProgram rd)
  have hkids : KidsDTBR fs cert κ kids Tk (kids.map fun _ ↦ fs fn_idx% «assert_small_g_power») := by
    by_cases hLf : L = fl
    · have hex : extra = [] := ite_pos' hLf
      simp only [kids, Tk, hex, KidsDTBR, List.map_cons, List.map_nil, List.headD_cons, List.tail_cons, asgKid]
      exact ⟨fun _ ↦ asg_completeAtBE κ hκ4 sqE (2 ^ L - N) (by omega), trivial⟩
    · have hex : extra = [asgKid sqE (N - (2 ^ (L - 1) + 1))] := ite_neg' hLf
      simp only [kids, Tk, hex, KidsDTBR, List.map_cons, List.map_nil, List.headD_cons, List.tail_cons, asgKid]
      exact ⟨fun _ ↦ asg_completeAtBE κ hκ4 sqE (2 ^ L - N) (by omega), fun _ ↦ asg_completeAtBE κ hκ4 sqE
        (N - (2 ^ (L - 1) + 1)) (lt_of_le_of_lt (Nat.sub_le _ _) (lt_trans hN (by norm_num))), trivial⟩
  obtain ⟨Nk, Lk, outs, hNb, ho, hW, hD, -, hK⟩ := kidsFromInT_of_kidsDTBR (fs := fs) (cert := cert) κ kids Tk
    _ hkids b
  have hNb' : Nk ≤ 2 * fs fn_idx% «assert_small_g_power» := by
    refine hNb.trans ?_
    by_cases hLf : L = fl
    · simp only [kids, extra, hLf, ↓reduceIte, List.map_cons, List.map_nil, kidsBoundL, asgKid, List.headD_cons,
        List.tail_cons]
      omega
    · simp only [kids, extra, hLf, ↓reduceIte, List.map_cons, List.map_nil, kidsBoundL, asgKid, List.headD_cons,
        List.tail_cons]
      omega
  refine ⟨fs name + Nk, Lk, [gen ^ L], [], by omega, ⟨rfl, rfl⟩, ?_, ?_, fun rd hlowd hL' ↦ ?_⟩
  · simp only [List.nil_append]
    exact hW.mono (by omega) (by omega)
  · simpa using hD
  simp only [List.nil_append] at hL'
  obtain ⟨hLk, hLin⟩ := Main.memL_append.mp hL'
  have ht := expTables_of_memL hLin
  have hK34 : 34 ≤ 2 ^ κ := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hκ6)
  obtain ⟨r1a, r1b, r1c⟩ := rc_complete_low hlowd (K := 34) hK34 hL
  obtain ⟨r2a, r2b, r2c⟩ := rc_complete_low hlowd (K := 34) hK34 (show L - fl < 34 by omega)
  have w33 : word (2 ^ 33) 0 = ofK (addressOfIndex (34 - 1)) := by
    rw [word_two_pow (by norm_num), gen_pow_eq_ofK]
  have wfl : word (2 ^ fl) 0 = gen ^ fl := word_two_pow (by omega)
  -- the valuation
  let w : List E := [gen ^ N, q] ++ (List.range 34).map (fun j => Prover.Exec.bitWord (N.testBit j)) ++
    [gen ^ L, word (2 ^ 33) 0, (rcLow rd L 34).1, (rcLow rd L 34).2.1, (rcLow rd L 34).2.2,
    word (2 ^ 33) 0, word (2 ^ fl) 0, gen ^ (L - fl), (rcLow rd (L - fl) 34).1,
    (rcLow rd (L - fl) 34).2.1, (rcLow rd (L - fl) 34).2.2, q * gen ^ L, gen ^ 2 ^ L,
    gen ^ (2 ^ L - N), word (2 ^ fl) 0, gen ^ L + word (2 ^ fl) 0, invGenWord,
    gen ^ N * invGenWord, invGenWord, gen ^ L * invGenWord, q * (gen ^ L * invGenWord),
    gen ^ 2 ^ (L - 1), gen ^ (N - (2 ^ (L - 1) + 1)), gen ^ L]
  let σ : Val := Val.ofArgs w
  have h19 : σ (.n (valf% «log2_ceil_in_the_exponent» "s6#1")) = 0 ↔ L = fl := by
    show gen ^ L + word (2 ^ fl) 0 = 0 ↔ _
    rw [wfl, e_add_eq_zero_iff]
    exact ⟨fun h ↦ gen_pow_inj (by omega) (by omega) h, fun h ↦ by rw [h]⟩
  have hh : Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (lcBody fl) False (fun r ↦ r = [gen ^ L]) := by
    refine (lc_holds_iff fl _ rd σ _).2 ⟨rfl, ⟨?_, ?_, r1c⟩, rfl, rfl, ?_, ⟨?_, ?_, r2c⟩, rfl,
      ?_, ?_, trivial, rfl, rfl, ⟨?_, fun hne ↦ ?_⟩, rfl, rfl⟩
    · show LoadHolds rd (gen ^ L) 0 _
      rw [gen_pow_eq_ofK]; exact r1a
    · show word (2 ^ 33) 0 = gen ^ L * _
      rw [w33, gen_pow_eq_ofK]; exact r1b
    · show gen ^ L = gen ^ (L - fl) * word (2 ^ fl) 0
      rw [wfl, ← pow_add]; congr 1; omega
    · show LoadHolds rd (gen ^ (L - fl)) 0 _
      rw [gen_pow_eq_ofK]; exact r2a
    · show word (2 ^ 33) 0 = gen ^ (L - fl) * _
      rw [w33, gen_pow_eq_ofK]; exact r2b
    · show LoadHolds rd (q * gen ^ L) 0 (gen ^ 2 ^ L)
      rw [loadHolds_mul_gen_pow, Nat.add_zero]; exact ht.1 L hL
    · show gen ^ 2 ^ L = gen ^ (2 ^ L - N) * gen ^ N
      rw [← pow_add]; congr 1; omega
    · show IsInK (gen ^ L + word (2 ^ fl) 0)
      rw [wfl]; exact isInK_add (gen_pow_isInK _) (gen_pow_isInK _)
    · have hLf : L ≠ fl := fun h ↦ hne (h19.2 h)
      have hlo := hlow hLf
      obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, trivial⟩
      · show LoadHolds rd (q * (gen ^ L * invGenWord)) 0 (gen ^ 2 ^ (L - 1))
        rw [hL', gen_pow_mul_invGen, loadHolds_mul_gen_pow, Nat.add_zero,
          show L' + 1 - 1 = L' by omega]
        exact ht.1 L' (show L' < 34 by omega)
      · show gen ^ N * invGenWord = gen ^ (N - (2 ^ (L - 1) + 1)) * gen ^ 2 ^ (L - 1)
        obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 :=
          ⟨N - 1, (Nat.sub_add_cancel (lt_of_le_of_lt (Nat.zero_le _) hlo)).symm⟩
        rw [hN', gen_pow_mul_invGen, ← pow_add]
        congr 1; omega
  have hh' : Stmt.HoldsList (fun _ _ _ ↦ True) rd σ fn.body False (fun r ↦ r = [gen ^ L]) := by
    rw [hb]; exact hh
  have hsat := walk_sat (P := coreProgram) fn.body
    (coreProgram_wf fn (List.mem_of_find?_eq_some hf)) hh'
  have hw : walk σ fn.body = .ret (lcEvs fl σ) [.n (valf% «log2_ceil_in_the_exponent» "s7#0")] := by rw [hb, lc_walk]
  rw [hw] at hsat
  obtain ⟨p1, p2, p3, p4, p5⟩ := lcEvs_parts fl σ
  set es := lcEvs fl σ with hes
  have hal : allocs σ es = [] := p2
  have hcm : CallsMatch σ (calls es) kids outs := by
    rw [p4]
    by_cases hLf : L = fl
    · have e19 : σ (.n (valf% «log2_ceil_in_the_exponent» "s6#1")) = 0 := h19.2 hLf
      have hex : extra = [] := ite_pos' hLf
      simp only [e19, ↓reduceIte, kids, hex] at ho ⊢
      obtain ⟨o, rfl⟩ : ∃ o, outs = [o] := by
        match outs, ho with
        | [o], _ => exact ⟨o, rfl⟩
      obtain ⟨ho1, -⟩ := ho
      refine ⟨rfl, rfl, fun _ ↦ ⟨rfl, (ho1 rfl).1.symm⟩, trivial⟩
    · have e19 : σ (.n (valf% «log2_ceil_in_the_exponent» "s6#1")) ≠ 0 := fun h ↦ hLf (h19.1 h)
      have hex : extra = [asgKid sqE (N - (2 ^ (L - 1) + 1))] := ite_neg' hLf
      simp only [e19, ↓reduceIte, kids, hex] at ho ⊢
      obtain ⟨o1, o2, rfl⟩ : ∃ o1 o2, outs = [o1, o2] := by
        match outs, ho with
        | [o1, o2], _ => exact ⟨o1, o2, rfl⟩
      obtain ⟨ho1, ho2, -⟩ := ho
      exact ⟨rfl, rfl, fun _ ↦ ⟨rfl, (ho1 rfl).1.symm⟩, rfl, rfl,
        fun _ ↦ ⟨rfl, (ho2 rfl).1.symm⟩, trivial⟩
  have hk := hK rd σ (calls es) (fun i ↦ RegionL (log2Lin sqE) i ∨
      ownData cert fp (fp + fs name) name (allocs σ es) es i) (fun _ ↦ False) hcm hlowd hLk
    (memL_lins fun k hk ↦ by
      simp only [kids, extra, List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact hLin
      · split at hk
        · exact absurd hk List.not_mem_nil
        · rw [List.mem_singleton] at hk; subst hk; exact hLin)
    (regionsOk_of fun k hk _ i hi ↦ by
      have : k.Lin = log2Lin sqE := by
        simp only [kids, extra, List.mem_cons] at hk
        rcases hk with rfl | hk
        · rfl
        · split at hk
          · exact absurd hk List.not_mem_nil
          · rw [List.mem_singleton] at hk; subst hk; rfl
      rw [this] at hi
      exact Or.inl (Or.inl hi))
  have hb' : b = fp + fs name + (allocs σ es).sum := by rw [hal]; simp [hbdef]
  rw [hb'] at hk
  have hes' : ∀ e ∈ es, e.Holds rd σ := fun e he ↦ (hsat.1 e he).1
  have hbits : Dest.words rd σ (.stack lcBits) =
      (List.range 34).map fun j => Prover.Exec.bitWord (N.testBit j) := by
    rfl
  have hexact : ExactAt coreProgram rd name σ := by
    refine exactAt_of_walk hf hw (exact_of_sites (by rw [hb]; exact lc_sites fl hfl) hw hes' fun a ha _ ↦ ?_)
    simp only [lcSites, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨N, hN, by show gen ^ N = _; rw [gen_pow_eq_ofK], hbits⟩
    · show gen ^ L = _
      rw [hbits, bitsNat_bits hN, clog2_eq_log2Ceil, max_comm, ← hLdef, gen_pow_eq_ofK]
  have hlen : (calls es).length ≤ (kids.map fun _ (t : Tree) => t.pops coreProgram rd = []).length := by
    rw [p4, List.length_map]
    by_cases hLf : L = fl
    · simp [h19.2 hLf, kids, extra, hLf]
    · simp [show σ (.n (valf% «log2_ceil_in_the_exponent» "s6#1")) ≠ 0 from fun h ↦ hLf (h19.1 h), kids, extra, hLf]
  -- the logs below `2^34` index the table's first words
  have hwt : 34 ≤ winTabAt := by decide
  have h := RelAtInT.every_of_walk hf hw hlen hexact <| relAtInWT_of_walk (P := coreProgram) (fs := fs) (cert := cert)
    (R := RegionL (log2Lin sqE)) (D := RegionL []) (Dk := fun i ↦ False ∨ outRegion kids outs i)
    (N := Nk) (fp := fp) (args := [gen ^ N, q]) (rets := [gen ^ L])
    coreProgram_wf hf (Or.inl hl) (by rw [hp]; rfl) hw rfl hes'
    (by rw [hal, p1]; simp [bases]) (by rw [p3]; simp) (Tk rd) hk
    (fun A hA ↦ by
      rw [p5] at hA
      simp only [List.mem_cons] at hA
      rcases hA with rfl | hA
      · exact ⟨sqE + L + 0, by
          show (q * gen ^ L).limb 0 * addressOfIndex 0 = _
          rw [hq, limb_ofK_gpow_gen_off], Or.inr (Or.inl (regionL_log2Lin (by omega) (by omega)))⟩
      · split at hA
        · exact absurd hA List.not_mem_nil
        · rename_i hne
          have hLf : L ≠ fl := fun h ↦ hne (h19.2 h)
          obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
          rw [List.mem_singleton] at hA
          subst hA
          refine ⟨sqE + L' + 0, ?_, Or.inr (Or.inl (regionL_log2Lin (by omega) (by omega)))⟩
          show (q * (gen ^ L * invGenWord)).limb 0 * addressOfIndex 0 = _
          rw [hL', gen_pow_mul_invGen, hq, limb_ofK_gpow_gen_off])
    (fun i hi ↦ by obtain ⟨q, hq, _⟩ := hi; simp at hq)
  rw [hal] at h
  obtain ⟨t, ht, -, hE⟩ := h
  exact ⟨t, by simpa using ht, hE⟩

end
end LeanVM.Guest.Functions
