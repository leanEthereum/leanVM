/-
  Guest.Functions.Tables.VerifyTablesComplete.ZSetup

  `verify_tables`' statements `g_zc_n ..< x@9` (positions `2312 ..< 2386`), completely: the table
  sumcheck's round count, the batching challenge's permutation and powers, the target, the first
  record, the rounds' call, the last record and the equality prefix's call.
-/

module

public import Guest.Functions.Tables.VerifyTablesComplete.ZDefs
public import Guest.Functions.Tables.VerifyTablesComplete.Hon
public import Guest.Functions.Eq.MeaningP
import Guest.Functions.Tables.VerifyTablesComplete.BGlue
import Guest.Functions.Eq.EqPrefixRev
import Guest.ValRef
import Guest.Data.ValNames.verify_tables
import Guest.Functions.Common.Atoms
public import Guest.Functions.FiatShamir.Templates
import Guest.Value.Bits
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Two

/-!
# The table sumcheck's setup, completely

Helpers for the honest valuation: a read of a word the memory holds (`z_read`), a product read
as a quotient (`z_div`), a passing range check (`z_rc`, `z_rcd`).

`vtZ_complete`: statements `2312 ..< 2386` hold of the honest valuation: the hinted `g^n` with
`n` the largest `τ_t` (at most `m`, `g^m` the parameter `5`), the capacity cells read through
`1606`, the batching challenge's permutation (`ξ`, cell `2330`) by evaluation, the `frameAddr`
`2355` of its run, `ξ`'s powers and the target, the first record (that address, the cursor
`1607·g`, the target), the first running product, `verify_tables_loop0`'s call (`hloop`), the last
record, `eq_prefix_chain_rev` copying `zc_rk` reversed into `chi` with its prefix weights against
`zeta1`. The records' pointers `tr` are any words, the first the run's address.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters
open LeanVM.Guest.Functions.ForwardEval
open Common

@[expose] public section

section Helpers
variable {rd : Reader} {σ : Val}

/-- A read of a word the memory holds. -/
theorem z_read {d p : V} {off : ℕ} {v : E}
    (hg : Atom.load d p off ∈ vtSL ∨ σ d = rdAt rd (σ p) off) (hS : Atom.load d p off ∉ vtSL)
    (hm : LoadHolds rd (σ p) off v) : σ d = v ∧ (Atom.load d p off).Holds rd σ := by
  have e : σ d = v := by rw [hg.resolve_left hS, rdAt, hm.2]; rfl
  exact ⟨e, by show LoadHolds rd _ _ _; rw [e]; exact hm⟩

/-- A product read as a quotient. -/
theorem z_div {d x y : V} (hg : σ x = σ d * (σ y)⁻¹) (hy : σ y ≠ 0) :
    (Atom.mul d x y).Holds rd σ := by
  show σ d = σ x * σ y
  rw [hg, mul_assoc, inv_mul_cancel₀ hy, mul_one]

theorem z_gen_addr (a : ℕ) : (gen ^ a).limb 0 * Common.Parameters.addressOfIndex 0 =
    Common.Parameters.addressOfIndex a := by
  rw [gen_pow_eq_ofK]; simp [Common.Parameters.addressOfIndex]

theorem z_low_load {a : ℕ} (h : (rd (Common.Parameters.addressOfIndex a)).isSome) :
    LoadHolds rd (gen ^ a) 0 (rdAt rd (gen ^ a) 0) :=
  load_of_rdAt rfl (gen_pow_isInK a) (by rw [z_gen_addr]; exact h)

/-- **A passing range check**: `x = g^a`, `a ≤ K`, `k = g^K`, on a memory defined at `g^a` and
`g^(K - a)`. -/
theorem z_rc {x y t1 t2 k : V} {a K : ℕ} (haK : a ≤ K) (hx : σ x = gen ^ a) (hk : σ k = gen ^ K)
    (hg : σ t1 = rdAt rd (σ x) 0 ∧ σ t2 = rdAt rd (σ y) 0 ∧ σ y = σ k * (σ x)⁻¹)
    (h1 : (rd (Common.Parameters.addressOfIndex a)).isSome) (h2 : (rd (Common.Parameters.addressOfIndex (K -
        a))).isSome) :
    (Atom.rangeCheck x y t1 t2 k).Holds rd σ := by
  obtain ⟨e1, e2, ey⟩ := hg
  have ey' : σ y = gen ^ (K - a) := by rw [ey, hk, hx, ← pow_sub₀ _ gen_ne_zero haK]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, hx]; exact z_low_load h1
  · rw [hk, hx, ey', ← pow_add, Nat.add_sub_cancel' haK]
  · rw [e2, ey']; exact z_low_load h2

/-- A range check's facts, as `eq_prefix_chain_rev` states them. -/
theorem z_rcd {a K : ℕ} (haK : a ≤ K) (h1 : (rd (Common.Parameters.addressOfIndex a)).isSome)
    (h2 : (rd (Common.Parameters.addressOfIndex (K - a))).isSome) : RangeChecked rd (gen ^ a) (gen ^ K) :=
  ⟨gen ^ (K - a), _, _, z_low_load h1, by rw [← pow_add, Nat.add_sub_cancel' haK],
    z_low_load h2⟩

theorem z_w32 : word 4294967296 0 = gen ^ 32 := by
  rw [show (4294967296 : ℕ) = 2 ^ 32 by norm_num, word_two_pow (by norm_num)]

theorem z_w4 : word 4 0 = gen ^ 2 := word_two_pow (a := 2) (by decide)

end Helpers

/-- The bus target on the sides' totals: `ξ^2·T_0 + ξ^3·T_1 + ξ^4·T_2`. -/
def zTarget (σ : Val) (ξ : E) : E :=
  ξ ^ 2 * σ (.n 2171) + ξ ^ 3 * σ (.n 2217) + ξ ^ 4 * σ (.n 2276)

/-- What statements `2312 ..< 2386` give: `g^n`, `ξ`'s powers, the target, the buffers' pointers
(the oracle's words), and the last record (its pointer, the cursor `3n` words on, the final
claim). -/
def ZOut (σ : Val) (w : ℕ → E) (S0 : KeccakState) (tr : ℕ → E) (xs : List E) (n : ℕ) : Prop :=
  σ (.n 2277) = gen ^ n ∧ (∀ k < 5, σ (.n (2343 + k)) = σ (.n 2330) ^ k) ∧
    σ (.n 2352) = zTarget σ (σ (.n 2330)) ∧
    σ (.n 2353) = w 2353 ∧ σ (.n 2354) = w 2354 ∧ σ (.n 2359) = w 2359 ∧ σ (.n 2369) = w 2369 ∧
    σ (.n 2366) = tr n ∧ σ (.n 2367) = σ (.n 1607) * gen * gen ^ (3 * n) ∧
    σ (.n 2368) = (zcRec S0 (σ (.n 2352)) xs n).2

/-- The statements of `2312 ..< 2386` evaluation does not settle. -/
noncomputable def zRest : List Stmt := [
    .atom (.mul (.n 2277) (.n 2279) (.n 20)),
    .atom (.rangeCheck (.n 2279) (.n 2280) (.n 2281) (.n 2282) (.n 2278)),
    .atom (.mul (.n 2277) (.n 2285) (.n 21)),
    .atom (.rangeCheck (.n 2285) (.n 2286) (.n 2287) (.n 2288) (.n 2284)),
    .atom (.mul (.n 2277) (.n 2292) (.n 22)),
    .atom (.rangeCheck (.n 2292) (.n 2293) (.n 2294) (.n 2295) (.n 2291)),
    .atom (.mul (.n 2277) (.n 2299) (.n 23)),
    .atom (.rangeCheck (.n 2299) (.n 2300) (.n 2301) (.n 2302) (.n 2298)),
    .atom (.mul (.n 2277) (.n 2306) (.n 24)),
    .atom (.rangeCheck (.n 2306) (.n 2307) (.n 2308) (.n 2309) (.n 2305)),
    .atom (.mul (.n 2277) (.n 2313) (.n 25)),
    .atom (.rangeCheck (.n 2313) (.n 2314) (.n 2315) (.n 2316) (.n 2312)),
    .atom (.assertEq (.n 2318) (.n 2319)),
    .atom (.mul (.n 5) (.n 2321) (.n 2277)),
    .atom (.rangeCheck (.n 2321) (.n 2322) (.n 2323) (.n 2324) (.n 2320)),
    .atom (.load (.n 2325) (.n 1606) 8),
    .atom (.load (.n 2326) (.n 1606) 9),
    .atom (.load (.n 2327) (.n 1606) 10),
    .atom (.load (.n 2328) (.n 1606) 11),
    .atom (.load (.n 2329) (.n 1606) 12),
    .atom (.keccak ([.n 1611, .n 1612, .n 1543, .n 1543, .n 1543, .n 1544, .n 1545, .n 1546, .n 2325, .n 2326,
      .n 2327, .n 2328, .n 2329] ++ zeroSlots 1543) (vRun 2330 13) fsFlags),
    .atom (.frameAddr (.n 2355) (vRun 2330 13)),
    .atom (.load (.n 2355) (.n 2353) 0),
    .atom (.load (.n 2357) (.n 2353) 1),
    .atom (.load (.n 2352) (.n 2353) 2),
    .atom (.load (.n 2358) (.n 2354) 0),
    .callIf (.n 2361) fn_idx% «verify_tables_loop0» [.n 2362, .n 2277, .n 2353, .n 15, .n 2359, .n 2354],
    .atom (.load (.n 2366) (.n 2365) 0),
    .atom (.load (.n 2367) (.n 2365) 1),
    .atom (.load (.n 2368) (.n 2365) 2),
    .call fn_idx% «eq_prefix_chain_rev» [.n 2369, .n 12, .n 2359, .n 767, .n 2277] []]

theorem zRest_eq : stmtsEqb (((vtAt 2312).take 74).filter (fun s ↦ !autoB s)) zRest = true := by
  decide +kernel

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "σv" => vtσ rd w args

/-- A product read as a quotient: `x = d / y`. -/
theorem vt_divAt (hl : args.length = 18) (n : ℕ) {d x y : ℕ} (hd : ¬(x < d ∧ y < d))
    (heq : stmtsEqb [.atom (.mul (.n d) (.n x) (.n y))] ((vtAt n).take 1) = true) :
    σv (.n x) = σv (.n d) * (σv (.n y))⁻¹ := by
  have h := vt_goodAt (rd := rd) (w := w) hl n _ heq
  simp only [GoodS, fixNe, Good] at h
  rw [ite_neg' hd] at h
  exact h

/-- A range check's equations. -/
theorem vt_rcAt (hl : args.length = 18) (n : ℕ) {x y t1 t2 k : ℕ} (hk : k < y)
    (heq : stmtsEqb [.atom (.rangeCheck (.n x) (.n y) (.n t1) (.n t2) (.n k))] ((vtAt n).take 1) = true) :
    σv (.n t1) = rdAt rd (σv (.n x)) 0 ∧ σv (.n t2) = rdAt rd (σv (.n y)) 0 ∧
      σv (.n y) = σv (.n k) * (σv (.n x))⁻¹ := by
  have h := vt_goodAt (rd := rd) (w := w) hl n _ heq
  simp only [GoodS, fixNe, Good] at h
  rw [ite_pos' hk] at h
  exact h

theorem zM (hl : args.length = 18) (p d x y : ℕ) (hx : x < d) (hy : y < d)
    (heq : stmtsEqb [.atom (.mul (.n d) (.n x) (.n y))] ((vtAt p).take 1) = true) :
    σv (.n d) = σv (.n x) * σv (.n y) :=
  vt_mulAt hl p hx hy heq

theorem zA (hl : args.length = 18) (p d x y : ℕ)
    (heq : stmtsEqb [.atom (.add (.n d) (.n x) (.n y))] ((vtAt p).take 1) = true) :
    σv (.n d) = σv (.n x) + σv (.n y) :=
  vt_goodAt (rd := rd) (w := w) hl p _ heq

theorem zK (hl : args.length = 18) (p d : ℕ) (e : E)
    (heq : stmtsEqb [.atom (.const (.n d) e)] ((vtAt p).take 1) = true) : σv (.n d) = e :=
  vt_constAt hl p heq

/-- A frame variable defined by an earlier statement, read back. -/
theorem vt_store {p d : V} {off : ℕ} {v : E} (hp : LoadHolds rd (σv p) off v) (hd : σv d = v) :
    VSH (coreProgram.Rel rd) rd σv (.atom (.load d p off)) := by
  show LoadHolds rd _ _ _
  rw [hd]; exact hp

/-- **Statements `2312 ..< 2386`, completely.** -/
theorem vtZ_complete (hl : args.length = 18) {m n : ℕ} {τ : ℕ → ℕ} (hτ : ∀ t < 6, τ t ≤ n)
    (hτn : ∃ t < 6, τ t = n) (hnm : n ≤ m) (hm : m ≤ 32) (h5 : σv (.n 5) = gen ^ m)
    (hkb : ∀ t < 6, σv (.n (20 + t)) = gen ^ τ t)
    (hlow : ∀ i < 64, (rd (Common.Parameters.addressOfIndex i)).isSome) (hwn : w 2277 = gen ^ n)
    (hcap : ∀ i < 5, ∃ v, LoadHolds rd (σv (.n 1606)) (8 + i) v)
    (hfa : ∀ k < 13, LoadHolds rd (σv (.n 2355)) k (σv (.n (2330 + k))))
    {S0 : KeccakState} {tr : ℕ → E} (htr : tr 0 = σv (.n 2355))
    {xs : List E} (hxl : xs.length = 3 * n)
    (hR : ReadsAt rd (σv (.n 2353)) (zcRoundsW tr S0 (σv (.n 2352)) (σv (.n 1607) * gen) xs n))
    (hC : ReadsAt rd (σv (.n 2354)) (zcCprodW S0 (σv (.n 2352)) xs n))
    (hrk : ReadsAt rd (σv (.n 2359)) (zcRkW S0 (σv (.n 2352)) xs n))
    (hchi : ReadsAt rd (σv (.n 12)) (zcChis S0 (σv (.n 2352)) xs n))
    {zs1 : List E} (hz1 : ReadsAt rd (σv (.n 767)) zs1) (hz1l : n ≤ zs1.length)
    (hP : ReadsAt rd (σv (.n 2369)) ((List.range (n + 1)).map (prefixProd 1
      (zcChis S0 (σv (.n 2352)) xs n) (zs1.take n))))
    (hloop : 0 < n → coreProgram.Rel rd fn_idx% «verify_tables_loop0»
      [1, gen ^ n, σv (.n 2353), σv (.n 15), σv (.n 2359), σv (.n 2354)] []) :
    (∀ s ∈ (vtPre.drop 2312).take 74, VSH (coreProgram.Rel rd) rd σv s) ∧
      ZOut σv w S0 tr xs n := by
  -- the round count
  have vn : σv (.n 2277) = gen ^ n := by
    have h := vt_goodAt (rd := rd) (w := w) hl 2312
      (.atom (.hint (.witness "zc_tau_max" (.stack [.n 2277])))) (by decide +kernel)
    simp only [GoodS, fixNe, Good] at h
    exact (h _ List.mem_cons_self).trans hwn
  have hx : ∀ {t d : ℕ}, t < 6 → σv (.n d) = σv (.n 2277) * (σv (.n (20 + t)))⁻¹ →
      σv (.n d) = gen ^ (n - τ t) ∧ σv (.n (20 + t)) ≠ 0 := fun {t d} ht hg ↦ by
    rw [hkb t ht] at hg ⊢
    exact ⟨by rw [hg, vn, ← pow_sub₀ _ gen_ne_zero (hτ t ht)], pow_ne_zero _ gen_ne_zero⟩
  have g0 := vt_divAt (rd := rd) (w := w) hl 2314 (d := 2277) (x := 2279) (y := 20) (by omega) (by decide +kernel)
  have g1 := vt_divAt (rd := rd) (w := w) hl 2318 (d := 2277) (x := 2285) (y := 21) (by omega) (by decide +kernel)
  have g2 := vt_divAt (rd := rd) (w := w) hl 2323 (d := 2277) (x := 2292) (y := 22) (by omega) (by decide +kernel)
  have g3 := vt_divAt (rd := rd) (w := w) hl 2328 (d := 2277) (x := 2299) (y := 23) (by omega) (by decide +kernel)
  have g4 := vt_divAt (rd := rd) (w := w) hl 2333 (d := 2277) (x := 2306) (y := 24) (by omega) (by decide +kernel)
  have g5 := vt_divAt (rd := rd) (w := w) hl 2338 (d := 2277) (x := 2313) (y := 25) (by omega) (by decide +kernel)
  obtain ⟨x0, n0⟩ := hx (t := 0) (by norm_num) g0
  obtain ⟨x1, n1⟩ := hx (t := 1) (by norm_num) g1
  obtain ⟨x2, n2⟩ := hx (t := 2) (by norm_num) g2
  obtain ⟨x3, n3⟩ := hx (t := 3) (by norm_num) g3
  obtain ⟨x4, n4⟩ := hx (t := 4) (by norm_num) g4
  obtain ⟨x5, n5⟩ := hx (t := 5) (by norm_num) g5
  have k32 : ∀ (p d : ℕ), stmtsEqb [.atom (.const (.n d) (word 4294967296 0))] ((vtAt p).take 1) = true →
      σv (.n d) = gen ^ 32 := fun p d heq ↦ (zK hl p d _ heq).trans z_w32
  have rc0 := z_rc (rd := rd) (a := n - τ 0) (K := 32) (by omega) x0 (k32 2313 2278 (by decide +kernel))
    (vt_rcAt hl 2315 (x := 2279) (y := 2280) (t1 := 2281) (t2 := 2282) (k := 2278) (by omega) (by decide +kernel)) (hlow _ (by omega)) (hlow _ (by omega))
  have rc1 := z_rc (rd := rd) (a := n - τ 1) (K := 32) (by omega) x1 (k32 2317 2284 (by decide +kernel))
    (vt_rcAt hl 2319 (x := 2285) (y := 2286) (t1 := 2287) (t2 := 2288) (k := 2284) (by omega) (by decide +kernel)) (hlow _ (by omega)) (hlow _ (by omega))
  have rc2 := z_rc (rd := rd) (a := n - τ 2) (K := 32) (by omega) x2 (k32 2322 2291 (by decide +kernel))
    (vt_rcAt hl 2324 (x := 2292) (y := 2293) (t1 := 2294) (t2 := 2295) (k := 2291) (by omega) (by decide +kernel)) (hlow _ (by omega)) (hlow _ (by omega))
  have rc3 := z_rc (rd := rd) (a := n - τ 3) (K := 32) (by omega) x3 (k32 2327 2298 (by decide +kernel))
    (vt_rcAt hl 2329 (x := 2299) (y := 2300) (t1 := 2301) (t2 := 2302) (k := 2298) (by omega) (by decide +kernel)) (hlow _ (by omega)) (hlow _ (by omega))
  have rc4 := z_rc (rd := rd) (a := n - τ 4) (K := 32) (by omega) x4 (k32 2332 2305 (by decide +kernel))
    (vt_rcAt hl 2334 (x := 2306) (y := 2307) (t1 := 2308) (t2 := 2309) (k := 2305) (by omega) (by decide +kernel)) (hlow _ (by omega)) (hlow _ (by omega))
  have rc5 := z_rc (rd := rd) (a := n - τ 5) (K := 32) (by omega) x5 (k32 2337 2312 (by decide +kernel))
    (vt_rcAt hl 2339 (x := 2313) (y := 2314) (t1 := 2315) (t2 := 2316) (k := 2312) (by omega) (by decide +kernel)) (hlow _ (by omega)) (hlow _ (by omega))
  have m0 := z_div (rd := rd) g0 n0
  have m1 := z_div (rd := rd) g1 n1
  have m2 := z_div (rd := rd) g2 n2
  have m3 := z_div (rd := rd) g3 n3
  have m4 := z_div (rd := rd) g4 n4
  have m5 := z_div (rd := rd) g5 n5
  -- n ≤ m
  have g7 := vt_divAt (rd := rd) (w := w) hl 2345 (d := 5) (x := 2321) (y := 2277) (by omega) (by decide +kernel)
  have x7 : σv (.n 2321) = gen ^ (m - n) := by rw [g7, h5, vn, ← pow_sub₀ _ gen_ne_zero hnm]
  have rc7 := z_rc (rd := rd) (a := m - n) (K := 32) (by omega) x7 (k32 2344 2320 (by decide +kernel))
    (vt_rcAt hl 2346 (x := 2321) (y := 2322) (t1 := 2323) (t2 := 2324) (k := 2320) (by omega) (by decide +kernel)) (hlow _ (by omega)) (hlow _ (by omega))
  have m7 := z_div (rd := rd) g7 (by rw [vn]; exact pow_ne_zero _ gen_ne_zero)
  -- some τ_t is n
  have hz : σv (.n 2318) = 0 := by
    rw [zM hl 2341 2318 2311 2317 (by omega) (by omega) (by decide +kernel),
      zM hl 2336 2311 2304 2310 (by omega) (by omega) (by decide +kernel),
      zM hl 2331 2304 2297 2303 (by omega) (by omega) (by decide +kernel),
      zM hl 2326 2297 2290 2296 (by omega) (by omega) (by decide +kernel),
      zM hl 2321 2290 2283 2289 (by omega) (by omega) (by decide +kernel),
      zA hl 2316 2283 2277 20 (by decide +kernel), zA hl 2320 2289 2277 21 (by decide +kernel),
      zA hl 2325 2296 2277 22 (by decide +kernel), zA hl 2330 2303 2277 23 (by decide +kernel),
      zA hl 2335 2310 2277 24 (by decide +kernel), zA hl 2340 2317 2277 25 (by decide +kernel),
      vn, hkb 0 (by norm_num), hkb 1 (by norm_num), hkb 2 (by norm_num), hkb 3 (by norm_num),
      hkb 4 (by norm_num), hkb 5 (by norm_num)]
    obtain ⟨t, ht, hte⟩ := hτn
    interval_cases t <;> simp [hte, CharTwo.add_self_eq_zero]
  have a2343 : VSH (coreProgram.Rel rd) rd σv (.atom (.assertEq (.n 2318) (.n 2319))) := by
    show σv (.n 2318) + σv (.n 2319) = 0
    rw [hz, zK hl 2342 2319 (word 0 0) (by decide +kernel), word_zero, add_zero]
  -- the capacity cells and ξ's permutation
  have rdc : ∀ i < 5, VSH (coreProgram.Rel rd) rd σv (.atom (.load (.n (2325 + i)) (.n 1606) (8 + i))) := by
    intro i hi
    obtain ⟨v, hv⟩ := hcap i hi
    interval_cases i
    · exact (vt_readAt hl 2347 (by decide +kernel) (by decide +kernel) hv).2
    · exact (vt_readAt hl 2348 (by decide +kernel) (by decide +kernel) hv).2
    · exact (vt_readAt hl 2349 (by decide +kernel) (by decide +kernel) hv).2
    · exact (vt_readAt hl 2350 (by decide +kernel) (by decide +kernel) hv).2
    · exact (vt_readAt hl 2351 (by decide +kernel) (by decide +kernel) hv).2
  have kk := vtB_keccakAt (rd := rd) (wo := w) (ins := [.n 1611, .n 1612, .n 1543, .n 1543, .n 1543, .n 1544,
    .n 1545, .n 1546, .n 2325, .n 2326, .n 2327, .n 2328, .n 2329]) (outs := vRun 2330 13) (z := 1543) hl 2352
    (by decide +kernel) rfl (by simp)
    ⟨(vt_constAt hl 1606 (by decide +kernel)).trans word_zero, (vt_constAt hl 1607 (by decide +kernel)).trans word_zero⟩
  have hfa' : VSH (coreProgram.Rel rd) rd σv (.atom (.frameAddr (.n 2355) (vRun 2330 13))) := by
    refine ⟨(hfa 0 (by norm_num)).1, fun k hk v hv ↦ ?_⟩
    simp only [length_vRun] at hk
    rw [(hfa k hk).2] at hv
    simp only [Option.some.injEq] at hv
    simp [vRun, ← hv]
  -- ξ's powers and the target
  have p0 : σv (.n 2343) = 1 := (zK hl 2353 2343 (word 1 0) (by decide +kernel)).trans word_one
  have p1 : σv (.n 2344) = σv (.n 2330) ^ 1 := by
    rw [zM hl 2354 2344 2343 2330 (by omega) (by omega) (by decide +kernel), p0, one_mul, pow_one]
  have p2 : σv (.n 2345) = σv (.n 2330) ^ 2 := by
    rw [zM hl 2355 2345 2344 2330 (by omega) (by omega) (by decide +kernel), p1, ← pow_succ]
  have p3 : σv (.n 2346) = σv (.n 2330) ^ 3 := by
    rw [zM hl 2356 2346 2345 2330 (by omega) (by omega) (by decide +kernel), p2, ← pow_succ]
  have p4 : σv (.n 2347) = σv (.n 2330) ^ 4 := by
    rw [zM hl 2357 2347 2346 2330 (by omega) (by omega) (by decide +kernel), p3, ← pow_succ]
  have vT : σv (.n 2352) = zTarget σv (σv (.n 2330)) := by
    rw [zA hl 2362 2352 2350 2351 (by decide +kernel), zA hl 2360 2350 2348 2349 (by decide +kernel),
      zM hl 2358 2348 2345 2171 (by omega) (by omega) (by decide +kernel),
      zM hl 2359 2349 2346 2217 (by omega) (by omega) (by decide +kernel),
      zM hl 2361 2351 2347 2276 (by omega) (by omega) (by decide +kernel), p2, p3, p4, zTarget]
  -- the buffers
  have alloc : ∀ (p d k : ℕ), stmtsEqb [.atom (.hint (.alloc (.n d) k))] ((vtAt p).take 1) = true →
      σv (.n d) = w d := fun p d k heq ↦ vt_goodAt (rd := rd) (w := w) hl p _ heq
  have vR : σv (.n 2353) = w 2353 := alloc 2363 2353 105 (by decide +kernel)
  have vCp : σv (.n 2354) = w 2354 := alloc 2364 2354 35 (by decide +kernel)
  have vRk : σv (.n 2359) = w 2359 := alloc 2373 2359 34 (by decide +kernel)
  have vPeq : σv (.n 2369) = w 2369 := alloc 2384 2369 35 (by decide +kernel)
  have r0 := zcRoundsW_reads hR 0 (by omega)
  simp only [zcRecW, zcRec, Nat.mul_zero, pow_zero, mul_one] at r0
  have r00 : LoadHolds rd (σv (.n 2353)) 0 (tr 0) := by
    have h := r0 0 (by simp)
    simpa [zcRec] using h
  have r01 : LoadHolds rd (σv (.n 2353)) 1 (σv (.n 1607) * gen) := by
    have h := r0 1 (by simp)
    simpa [zcRec] using h
  have r02 : LoadHolds rd (σv (.n 2353)) 2 (σv (.n 2352)) := by
    have h := r0 2 (by simp)
    simpa [zcRec] using h
  have s2366 := vt_store (rd := rd) (w := w) (args := args) (d := .n 2355) r00 htr.symm
  have v2357 : σv (.n 2357) = σv (.n 1607) * gen := by
    rw [zM hl 2368 2357 1607 2356 (by omega) (by omega) (by decide +kernel),
      zK hl 2367 2356 (word 2 0) (by decide +kernel), word_gen]
  have s2369 := vt_store (rd := rd) (w := w) (args := args) (d := .n 2357) r01 v2357
  have s2370 := vt_store (rd := rd) (w := w) (args := args) (d := .n 2352) r02 rfl
  have hc0 : LoadHolds rd (σv (.n 2354)) 0 1 := by
    simpa [zcCprodW] using hC 0 (by simp [zcCprodW])
  have s2372 := vt_store (rd := rd) (w := w) (args := args) (d := .n 2358) hc0
    ((zK hl 2371 2358 (word 1 0) (by decide +kernel)).trans word_one)
  -- the rounds
  have v2361 : σv (.n 2361) = 1 + gen ^ n := by
    rw [zA hl 2375 2361 2360 2277 (by decide +kernel), zK hl 2374 2360 (word 1 0) (by decide +kernel), word_one, vn]
  have c2377 : VSH (coreProgram.Rel rd) rd σv
      (.callIf (.n 2361) fn_idx% «verify_tables_loop0» [.n 2362, .n 2277, .n 2353, .n 15, .n 2359, .n 2354]) := by
    refine ⟨by rw [v2361]; exact isInK_add (by simpa using gen_pow_isInK 0) (gen_pow_isInK n),
      fun hne => ?_⟩
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exact absurd (by rw [v2361, pow_zero]; exact CharTwo.add_self_eq_zero 1) hne
      · exact h
    simp only [List.map_cons, List.map_nil]
    rw [(zK hl 2376 2362 (word 1 0) (by decide +kernel)).trans word_one, vn]
    exact hloop hn0
  -- the last record
  have vL : σv (.n 2365) = σv (.n 2353) * gen ^ (3 * n) := by
    rw [zM hl 2380 2365 2353 2364 (by omega) (by omega) (by decide +kernel),
      zM hl 2379 2364 2363 2277 (by omega) (by omega) (by decide +kernel),
      zM hl 2378 2363 2277 2277 (by omega) (by omega) (by decide +kernel), vn]
    ring
  have rn := zcRoundsW_reads hR n le_rfl
  rw [zcRecW, ← vL] at rn
  obtain ⟨e42, r42⟩ := vt_readAt hl 2381 (d := .n 2366) (by decide +kernel) (by decide +kernel) (rn 0 (by simp))
  obtain ⟨e43, r43⟩ := vt_readAt hl 2382 (d := .n 2367) (by decide +kernel) (by decide +kernel) (rn 1 (by simp))
  obtain ⟨e44, r44⟩ := vt_readAt hl 2383 (d := .n 2368) (by decide +kernel) (by decide +kernel) (rn 2 (by simp))
  -- the equality prefix
  have c2385 : VSH (coreProgram.Rel rd) rd σv
      (.call fn_idx% «eq_prefix_chain_rev» [.n 2369, .n 12, .n 2359, .n 767, .n 2277] []) := by
    show coreProgram.Rel rd _ _ _
    simp only [List.map_cons, List.map_nil]
    rw [vn]
    refine (eq_prefix_chain_rev_holds rd _ _).mpr ⟨rfl, z_rcd (by omega) (hlow _ (by omega))
      (hlow _ (by omega)), n, by omega, rfl, zc_chiRev hrk hchi, zcChis S0 _ xs n, zs1.take n,
      by simp [zcChis, zcRkW],
      by simp; omega, hchi, fun k hk => by rw [List.getElem_take]; exact hz1 _ _, fun j hj => ?_⟩
    have := hP j (by simp; omega)
    simpa using this
  refine ⟨vt_blockR hl 2312 74 zRest zRest_eq fun s hs _ ↦ ?_, vn, ?_, vT, vR, vCp, vRk, vPeq, e42,
    ?_, e44⟩
  · simp only [zRest, List.mem_cons, List.not_mem_nil, or_false] at hs
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hs
    · exact m0
    · exact rc0
    · exact m1
    · exact rc1
    · exact m2
    · exact rc2
    · exact m3
    · exact rc3
    · exact m4
    · exact rc4
    · exact m5
    · exact rc5
    · exact a2343
    · exact m7
    · exact rc7
    · exact rdc 0 (by norm_num)
    · exact rdc 1 (by norm_num)
    · exact rdc 2 (by norm_num)
    · exact rdc 3 (by norm_num)
    · exact rdc 4 (by norm_num)
    · exact kk
    · exact hfa'
    · exact s2366
    · exact s2369
    · exact s2370
    · exact s2372
    · exact c2377
    · exact r42
    · exact r43
    · exact r44
    · exact c2385
  · intro k hk
    interval_cases k
    · rw [p0, pow_zero]
    · exact p1
    · exact p2
    · exact p3
    · exact p4
  · rw [e43]; simp

end

end
end LeanVM.Guest.Functions.Tables
