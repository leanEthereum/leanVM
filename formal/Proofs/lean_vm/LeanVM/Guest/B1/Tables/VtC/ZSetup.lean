/-
  LeanVM.Guest.B1.Tables.VtC.ZSetup

  `verify_tables`' statements `g_zc_n ..< x@10` (`vtZLo ..< vtZHi`), completely: the table
  sumcheck's round count, the batching challenge's permutation and powers, the target, the first
  record, the rounds' call, the last record and the equality prefix's call.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.ZDefs
public import LeanVM.Guest.B1.Tables.VtC.Hon
public import LeanVM.Guest.B1.Eq.MeaningP
import LeanVM.Guest.B1.Tables.VtC.BGlue
import LeanVM.Guest.B1.Eq.EqPrefixRev
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import LeanVM.Guest.B1.Common.Atoms
public import LeanVM.Guest.B1.Fs.Templates
public import LeanVM.Guest.B1.Tables.Vt.EvalsT
import LeanVM.Guest.Value.Bits
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Two

/-!
# The table sumcheck's setup, completely

Helpers for the honest valuation: a product read
as a quotient (`z_div`), a passing range check (`z_rc`, `z_rcd`).

`vtZ_complete`: statements `vtZLo ..< vtZHi` hold of the honest valuation: the hinted `g^n` with
`n` the largest `τ_t` (at most `m`, `g^m` the parameter `5`), the capacity cells read through
`bfs0@3`, the batching challenge's permutation by evaluation and its challenge `ξ`, the
`frameAddr` of its run, `ξ`'s powers and the target, the first record (that address, the cursor
`cursor@4·g`, the target), the first running product, `verify_tables_loop0`'s call (`hloop`), the
last record, `eq_prefix_chain_rev` copying `zc_rk` reversed into `chi` with its prefix weights
against `zeta1`. The records' pointers `tr` are any words, the first the run's address.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

section Helpers
variable {rd : Reader} {σ : Val}

/-- A product read as a quotient. -/
theorem z_div {d x y : V} (hg : σ x = σ d * (σ y)⁻¹) (hy : σ y ≠ 0) :
    (Atom.mul d x y).Holds rd σ := by
  show σ d = σ x * σ y
  rw [hg, mul_assoc, inv_mul_cancel₀ hy, mul_one]

theorem z_gen_addr (a : ℕ) : (gen ^ a).limb 0 * Parameters.addressOfIndex 0 =
    Parameters.addressOfIndex a := by
  rw [gen_pow_eq_ofK]; simp [Parameters.addressOfIndex]

theorem z_low_load {a : ℕ} (h : (rd (Parameters.addressOfIndex a)).isSome) :
    LoadHolds rd (gen ^ a) 0 (rdAt rd (gen ^ a) 0) :=
  load_of_rdAt rfl (gen_pow_isInK a) (by rw [z_gen_addr]; exact h)

/-- **A passing range check**: `x = g^a`, `a ≤ K`, `k = g^K`, on a memory defined at `g^a` and
`g^(K - a)`. -/
theorem z_rc {x y t1 t2 k : V} {a K : ℕ} (haK : a ≤ K) (hx : σ x = gen ^ a) (hk : σ k = gen ^ K)
    (hg : σ t1 = rdAt rd (σ x) 0 ∧ σ t2 = rdAt rd (σ y) 0 ∧ σ y = σ k * (σ x)⁻¹)
    (h1 : (rd (Parameters.addressOfIndex a)).isSome) (h2 : (rd (Parameters.addressOfIndex (K -
        a))).isSome) :
    (Atom.rangeCheck x y t1 t2 k).Holds rd σ := by
  obtain ⟨e1, e2, ey⟩ := hg
  have ey' : σ y = gen ^ (K - a) := by rw [ey, hk, hx, ← pow_sub₀ _ gen_ne_zero haK]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, hx]; exact z_low_load h1
  · rw [hk, hx, ey', ← pow_add, Nat.add_sub_cancel' haK]
  · rw [e2, ey']; exact z_low_load h2

/-- A range check's facts, as `eq_prefix_chain_rev` states them. -/
theorem z_rcd {a K : ℕ} (haK : a ≤ K) (h1 : (rd (Parameters.addressOfIndex a)).isSome)
    (h2 : (rd (Parameters.addressOfIndex (K - a))).isSome) : RangeChecked rd (gen ^ a) (gen ^ K) :=
  ⟨gen ^ (K - a), _, _, z_low_load h1, by rw [← pow_add, Nat.add_sub_cancel' haK],
    z_low_load h2⟩

theorem z_w32 : word 4294967296 0 = gen ^ 32 := by
  rw [show (4294967296 : ℕ) = 2 ^ 32 by norm_num, word_two_pow (by norm_num)]

end Helpers

/-- The bus target on the sides' totals: `ξ^0·T_0 + ξ^1·T_1 + ξ^2·T_2`. -/
def zTarget (σ : Val) (ξ : E) : E :=
  ξ ^ 0 * σ (.n (val% «verify_tables» "bus_table_total[0]")) + ξ ^ 1 * σ (.n
  (val% «verify_tables» "bus_table_total[1]")) + ξ ^ 2 * σ (.n (val% «verify_tables» "bus_table_total[2]"))

/-- The table sumcheck's setup: from `g_zc_n`'s hint to the first evaluation's read. -/
abbrev vtZLo : ℕ := pos% «verify_tables» "g_zc_n"
abbrev vtZHi : ℕ := pos% «verify_tables» "x@10"

/-- What statements `vtZLo ..< vtZHi` give: `g^n`, `ξ`'s powers, the target, the buffers' pointers
(the oracle's words), and the last record (its pointer, the cursor `3n` words on, the final
claim). -/
def ZOut (σ : Val) (w : ℕ → E) (S0 : KeccakState) (tr : ℕ → E) (xs : List E) (n : ℕ) : Prop :=
  σ (.n (val% «verify_tables» "g_zc_n")) = gen ^ n ∧ (∀ k < 3,
  σ (.n ((val% «verify_tables» "zc_xi_pows[0]") + k)) = σ (.n (val% «verify_tables» "challenge@2")) ^ k) ∧
    σ (.n (val% «verify_tables» "bus_target@3")) = zTarget σ (σ (.n (val% «verify_tables» "challenge@2"))) ∧
    σ (.n (val% «verify_tables» "zc_rounds")) = w (val% «verify_tables» "zc_rounds") ∧ σ (.n
    (val% «verify_tables» "zc_cprod")) = w (val% «verify_tables» "zc_cprod") ∧ σ (.n (val% «verify_tables» "zc_rk")) = w
    (val% «verify_tables» "zc_rk") ∧ σ (.n (val% «verify_tables» "zc_peq")) = w (val% «verify_tables» "zc_peq") ∧
    σ (.n (val% «verify_tables» "sp@2")) = tr n ∧ σ (.n (val% «verify_tables» "cursor@5")) = σ (.n
    (val% «verify_tables» "cursor@4")) * gen * gen ^ (3 * n) ∧
    σ (.n (val% «verify_tables» "claim")) = (zcRec S0 (σ (.n (val% «verify_tables» "bus_target@3"))) xs n).2

/-- The statements of `vtZLo ..< vtZHi` evaluation does not settle. -/
noncomputable def zRest : List Stmt := [
    .atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s50.u0.s1#1")) (.n
        (val% «verify_tables» "kb[2]"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s50.u0.s1#1")) (.n (val% «verify_tables» "s50.u0.s1#2")) (.n
        (val% «verify_tables» "s50.u0.s1#3")) (.n (val% «verify_tables» "s50.u0.s1#4")) (.n
        (val% «verify_tables» "s50.u0.s1#0"))),
    .atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s50.u1.s1#1")) (.n
        (val% «verify_tables» "kb[3]"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s50.u1.s1#1")) (.n (val% «verify_tables» "s50.u1.s1#2")) (.n
        (val% «verify_tables» "s50.u1.s1#3")) (.n (val% «verify_tables» "s50.u1.s1#4")) (.n
        (val% «verify_tables» "s50.u1.s1#0"))),
    .atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s50.u2.s1#1")) (.n
        (val% «verify_tables» "kb[4]"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s50.u2.s1#1")) (.n (val% «verify_tables» "s50.u2.s1#2")) (.n
        (val% «verify_tables» "s50.u2.s1#3")) (.n (val% «verify_tables» "s50.u2.s1#4")) (.n
        (val% «verify_tables» "s50.u2.s1#0"))),
    .atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s50.u3.s1#1")) (.n
        (val% «verify_tables» "kb[5]"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s50.u3.s1#1")) (.n (val% «verify_tables» "s50.u3.s1#2")) (.n
        (val% «verify_tables» "s50.u3.s1#3")) (.n (val% «verify_tables» "s50.u3.s1#4")) (.n
        (val% «verify_tables» "s50.u3.s1#0"))),
    .atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s50.u4.s1#1")) (.n
        (val% «verify_tables» "kb[6]"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s50.u4.s1#1")) (.n (val% «verify_tables» "s50.u4.s1#2")) (.n
        (val% «verify_tables» "s50.u4.s1#3")) (.n (val% «verify_tables» "s50.u4.s1#4")) (.n
        (val% «verify_tables» "s50.u4.s1#0"))),
    .atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s50.u5.s1#1")) (.n
        (val% «verify_tables» "kb[7]"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s50.u5.s1#1")) (.n (val% «verify_tables» "s50.u5.s1#2")) (.n
        (val% «verify_tables» "s50.u5.s1#3")) (.n (val% «verify_tables» "s50.u5.s1#4")) (.n
        (val% «verify_tables» "s50.u5.s1#0"))),
    .atom (.assertEq (.n (val% «verify_tables» "zc_is_a_tau@6")) (.n (val% «verify_tables» "s51#0"))),
    .atom (.mul (.n (val% «verify_tables» "g_bus_mu")) (.n (val% «verify_tables» "s52#1")) (.n
        (val% «verify_tables» "g_zc_n"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s52#1")) (.n (val% «verify_tables» "s52#2")) (.n
        (val% «verify_tables» "s52#3")) (.n (val% «verify_tables» "s52#4")) (.n (val% «verify_tables» "s52#0"))),
    .atom (.load (.n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0")) (.n
        (val% «verify_tables» "bfs0@3")) 8),
    .atom (.load (.n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[1]")) (.n
        (val% «verify_tables» "bfs0@3")) 9),
    .atom (.load (.n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[2]")) (.n
        (val% «verify_tables» "bfs0@3")) 10),
    .atom (.load (.n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[3]")) (.n
        (val% «verify_tables» "bfs0@3")) 11),
    .atom (.load (.n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[4]")) (.n
        (val% «verify_tables» "bfs0@3")) 12),
    .atom (.keccak ([.n (val% «verify_tables» "rate[0]@3"), .n (val% «verify_tables» "rate[1]@3"), .n vtZ, .n vtZ,
        .n vtZ, .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#1[2]"),
        .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#1[3]"),
        .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#1[4]"),
        .n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0"),
        .n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[1]"),
      .n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[2]"),
          .n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[3]"),
          .n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[4]")] ++ zeroSlots vtZ)
              (vRun (val% «verify_tables» "nxt[0]@3") 13) fsFlags),
    .atom (.frameAddr (.n (val% «verify_tables» "s61.i0:fs_store.s1#0")) (vRun (val% «verify_tables» "nxt[0]@3") 13)),
    .atom (.load (.n (val% «verify_tables» "s61.i0:fs_store.s1#0")) (.n (val% «verify_tables» "zc_rounds")) 0),
    .atom (.load (.n (val% «verify_tables» "s62#1")) (.n (val% «verify_tables» "zc_rounds")) 1),
    .atom (.load (.n (val% «verify_tables» "bus_target@3")) (.n (val% «verify_tables» "zc_rounds")) 2),
    .atom (.load (.n (val% «verify_tables» "s64#0")) (.n (val% «verify_tables» "zc_cprod")) 0),
    .callIf (.n (val% «verify_tables» "s66#1")) fn_idx% «verify_tables_loop0» [.n (val% «verify_tables» "s66#2"),
        .n (val% «verify_tables» "g_zc_n"), .n (val% «verify_tables» "zc_rounds"), .n (val% «verify_tables» "zc_rk"),
        .n (val% «verify_tables» "zc_cprod")],
    .atom (.load (.n (val% «verify_tables» "sp@2")) (.n (val% «verify_tables» "zc_last")) 0),
    .atom (.load (.n (val% «verify_tables» "cursor@5")) (.n (val% «verify_tables» "zc_last")) 1),
    .atom (.load (.n (val% «verify_tables» "claim")) (.n (val% «verify_tables» "zc_last")) 2),
    .call fn_idx% «eq_prefix_chain_rev» [.n (val% «verify_tables» "zc_peq"), .n (val% «verify_tables» "chi"),
        .n (val% «verify_tables» "zc_rk"), .n (val% «verify_tables» "zeta1"), .n (val% «verify_tables» "g_zc_n")] []]

theorem zRest_eq : stmtsEqb (((vtAt vtZLo).take (vtZHi - vtZLo)).filter (fun s ↦ !autoB s)) zRest = true := by
  decide +kernel

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "σv" => vtσ rd w args

/-- A product read as a quotient: `x = d / y`. -/
theorem vt_divAt (hl : args.length = 17) (n : ℕ) {d x y : ℕ} (hd : ¬(x < d ∧ y < d))
    (heq : stmtsEqb [.atom (.mul (.n d) (.n x) (.n y))] ((vtAt n).take 1) = true) :
    σv (.n x) = σv (.n d) * (σv (.n y))⁻¹ := by
  have h := vt_goodAt (rd := rd) (w := w) hl n _ heq
  simp only [GoodS, fixNe, Good] at h
  rw [ite_neg' hd] at h
  exact h

/-- A range check's equations. -/
theorem vt_rcAt (hl : args.length = 17) (n : ℕ) {x y t1 t2 k : ℕ} (hk : k < y)
    (heq : stmtsEqb [.atom (.rangeCheck (.n x) (.n y) (.n t1) (.n t2) (.n k))] ((vtAt n).take 1) = true) :
    σv (.n t1) = rdAt rd (σv (.n x)) 0 ∧ σv (.n t2) = rdAt rd (σv (.n y)) 0 ∧
      σv (.n y) = σv (.n k) * (σv (.n x))⁻¹ := by
  have h := vt_goodAt (rd := rd) (w := w) hl n _ heq
  simp only [GoodS, fixNe, Good] at h
  rw [ite_pos' hk] at h
  exact h

theorem zM (hl : args.length = 17) (p d x y : ℕ) (hx : x < d) (hy : y < d)
    (heq : stmtsEqb [.atom (.mul (.n d) (.n x) (.n y))] ((vtAt p).take 1) = true) :
    σv (.n d) = σv (.n x) * σv (.n y) :=
  vt_mulAt hl p hx hy heq

theorem zA (hl : args.length = 17) (p d x y : ℕ)
    (heq : stmtsEqb [.atom (.add (.n d) (.n x) (.n y))] ((vtAt p).take 1) = true) :
    σv (.n d) = σv (.n x) + σv (.n y) :=
  vt_goodAt (rd := rd) (w := w) hl p _ heq

theorem zK (hl : args.length = 17) (p d : ℕ) (e : E)
    (heq : stmtsEqb [.atom (.const (.n d) e)] ((vtAt p).take 1) = true) : σv (.n d) = e :=
  vt_constAt hl p heq

/-- A frame variable defined by an earlier statement, read back. -/
theorem vt_store {p d : V} {off : ℕ} {v : E} (hp : LoadHolds rd (σv p) off v) (hd : σv d = v) :
    VSH (coreProgram.Rel rd) rd σv (.atom (.load d p off)) := by
  show LoadHolds rd _ _ _
  rw [hd]; exact hp

/-- The padding run's zeros, the rate's last cells. -/
theorem vt_zeros (hl : args.length = 17) : ∀ i < 4, σv (.n (vtZ + i)) = 0 := by
  intro i hi
  interval_cases i
  · exact (vt_constAt hl
  ((pos% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#1") + 1)
  (by decide +kernel)).trans word_zero
  · exact (vt_constAt hl
  ((pos% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#1") + 2)
  (by decide +kernel)).trans word_zero
  · exact (vt_constAt hl
  ((pos% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#1") + 3)
  (by decide +kernel)).trans word_zero
  · exact (vt_constAt hl
  ((pos% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#1") + 4)
  (by decide +kernel)).trans word_zero

/-- **Statements `vtZLo ..< vtZHi`, completely.** -/
theorem vtZ_complete (hl : args.length = 17) {m n : ℕ} {τ : ℕ → ℕ} (hτ : ∀ t < 6, τ t ≤ n)
    (hτn : ∃ t < 6, τ t = n) (hnm : n ≤ m) (hm : m ≤ 32) (h5 : σv (.n (val% «verify_tables» "g_bus_mu")) = gen ^ m)
    (hkb : ∀ t < 6, σv (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ τ t)
    (hlow : ∀ i < 64, (rd (Parameters.addressOfIndex i)).isSome) (hwn : w (val% «verify_tables» "g_zc_n") = gen ^ n)
    (hcap : ∀ i < 5, ∃ v, LoadHolds rd (σv (.n (val% «verify_tables» "bfs0@3"))) (8 + i) v ∧ v.limb 2 = 0)
    (hfa : ∀ k < 13, LoadHolds rd (σv (.n (val% «verify_tables» "s61.i0:fs_store.s1#0"))) k (σv (.n
    ((val% «verify_tables» "nxt[0]@3") + k))))
    {S0 : KeccakState} {tr : ℕ → E} (htr : tr 0 = σv (.n (val% «verify_tables» "s61.i0:fs_store.s1#0")))
    {xs : List E} (hxl : xs.length = 3 * n)
    (hR : ReadsAt rd (σv (.n (val% «verify_tables» "zc_rounds"))) (zcRoundsW tr S0 (σv (.n
    (val% «verify_tables» "bus_target@3"))) (σv (.n (val% «verify_tables» "cursor@4")) * gen) xs n))
    (hC : ReadsAt rd (σv (.n (val% «verify_tables» "zc_cprod"))) (zcCprodW S0 (σv (.n
    (val% «verify_tables» "bus_target@3"))) xs n))
    (hrk : ReadsAt rd (σv (.n (val% «verify_tables» "zc_rk"))) (zcRkW S0 (σv (.n
    (val% «verify_tables» "bus_target@3"))) xs n))
    (hchi : ReadsAt rd (σv (.n (val% «verify_tables» "chi"))) (zcChis S0 (σv (.n
    (val% «verify_tables» "bus_target@3"))) xs n))
    {zs1 : List E} (hz1 : ReadsAt rd (σv (.n (val% «verify_tables» "zeta1"))) zs1) (hz1l : n ≤ zs1.length)
    (hP : ReadsAt rd (σv (.n (val% «verify_tables» "zc_peq"))) ((List.range (n + 1)).map (prefixProd 1
      (zcChis S0 (σv (.n (val% «verify_tables» "bus_target@3"))) xs n) (zs1.take n))))
    (hloop : 0 < n → coreProgram.Rel rd fn_idx% «verify_tables_loop0»
      [1, gen ^ n, σv (.n (val% «verify_tables» "zc_rounds")), σv (.n (val% «verify_tables» "zc_rk")),
      σv (.n (val% «verify_tables» "zc_cprod"))] []) :
    (∀ s ∈ (vtPre.drop vtZLo).take (vtZHi - vtZLo), VSH (coreProgram.Rel rd) rd σv s) ∧
      ZOut σv w S0 tr xs n := by
  -- the round count
  have vn : σv (.n (val% «verify_tables» "g_zc_n")) = gen ^ n := by
    have h := vt_goodAt (rd := rd) (w := w) hl (pos% «verify_tables» "g_zc_n")
      (.atom (.hint (.witness "zc_tau_max" (.stack [.n (val% «verify_tables» "g_zc_n")])))) (by decide +kernel)
    simp only [GoodS, fixNe, Good] at h
    exact (h _ List.mem_cons_self).trans hwn
  have hx : ∀ {t d : ℕ},
      t < 6 → σv (.n d) = σv (.n (val% «verify_tables» "g_zc_n")) * (σv (.n ((val% «verify_tables» "kb[2]") + t)))⁻¹ →
      σv (.n d) = gen ^ (n - τ t) ∧ σv (.n ((val% «verify_tables» "kb[2]") + t)) ≠ 0 := fun {t d} ht hg ↦ by
    rw [hkb t ht] at hg ⊢
    exact ⟨by rw [hg, vn, ← pow_sub₀ _ gen_ne_zero (hτ t ht)], pow_ne_zero _ gen_ne_zero⟩
  have g0 := vt_divAt (rd := rd) (w := w) hl (pos% «verify_tables» "s50.u0.s1#1") (d := (val% «verify_tables» "g_zc_n")) (x := (val% «verify_tables» "s50.u0.s1#1")) (y := (val% «verify_tables» "kb[2]")) (by omega) (by decide +kernel)
  have g1 := vt_divAt (rd := rd) (w := w) hl (pos% «verify_tables» "s50.u1.s1#1") (d := (val% «verify_tables» "g_zc_n")) (x := (val% «verify_tables» "s50.u1.s1#1")) (y := (val% «verify_tables» "kb[3]")) (by omega) (by decide +kernel)
  have g2 := vt_divAt (rd := rd) (w := w) hl (pos% «verify_tables» "s50.u2.s1#1") (d := (val% «verify_tables» "g_zc_n")) (x := (val% «verify_tables» "s50.u2.s1#1")) (y := (val% «verify_tables» "kb[4]")) (by omega) (by decide +kernel)
  have g3 := vt_divAt (rd := rd) (w := w) hl (pos% «verify_tables» "s50.u3.s1#1") (d := (val% «verify_tables» "g_zc_n")) (x := (val% «verify_tables» "s50.u3.s1#1")) (y := (val% «verify_tables» "kb[5]")) (by omega) (by decide +kernel)
  have g4 := vt_divAt (rd := rd) (w := w) hl (pos% «verify_tables» "s50.u4.s1#1") (d := (val% «verify_tables» "g_zc_n")) (x := (val% «verify_tables» "s50.u4.s1#1")) (y := (val% «verify_tables» "kb[6]")) (by omega) (by decide +kernel)
  have g5 := vt_divAt (rd := rd) (w := w) hl (pos% «verify_tables» "s50.u5.s1#1") (d := (val% «verify_tables» "g_zc_n")) (x := (val% «verify_tables» "s50.u5.s1#1")) (y := (val% «verify_tables» "kb[7]")) (by omega) (by decide +kernel)
  obtain ⟨x0, n0⟩ := hx (t := 0) (by norm_num) g0
  obtain ⟨x1, n1⟩ := hx (t := 1) (by norm_num) g1
  obtain ⟨x2, n2⟩ := hx (t := 2) (by norm_num) g2
  obtain ⟨x3, n3⟩ := hx (t := 3) (by norm_num) g3
  obtain ⟨x4, n4⟩ := hx (t := 4) (by norm_num) g4
  obtain ⟨x5, n5⟩ := hx (t := 5) (by norm_num) g5
  have k32 : ∀ (p d : ℕ), stmtsEqb [.atom (.const (.n d) (word 4294967296 0))] ((vtAt p).take 1) = true →
      σv (.n d) = gen ^ 32 := fun p d heq ↦ (zK hl p d _ heq).trans z_w32
  have rc0 := z_rc (rd := rd) (a := n - τ 0) (K := 32) (by omega) x0 (k32 (pos% «verify_tables» "s50.u0.s1#0") (val% «verify_tables» "s50.u0.s1#0") (by decide +kernel))
    (vt_rcAt hl (pos% «verify_tables» "s50.u0.s1#1" + 1) (x := (val% «verify_tables» "s50.u0.s1#1")) (y := (val% «verify_tables» "s50.u0.s1#2")) (t1 := (val% «verify_tables» "s50.u0.s1#3")) (t2 := (val% «verify_tables» "s50.u0.s1#4")) (k := (val% «verify_tables» "s50.u0.s1#0")) (by omega) (by decide +kernel)) (hlow _ (by omega)) (hlow _ (by omega))
  have rc1 := z_rc (rd := rd) (a := n - τ 1) (K := 32) (by omega) x1 (k32 (pos% «verify_tables» "s50.u1.s1#0") (val% «verify_tables» "s50.u1.s1#0") (by decide +kernel))
    (vt_rcAt hl (pos% «verify_tables» "s50.u1.s1#1" + 1) (x := (val% «verify_tables» "s50.u1.s1#1")) (y := (val% «verify_tables» "s50.u1.s1#2")) (t1 := (val% «verify_tables» "s50.u1.s1#3")) (t2 := (val% «verify_tables» "s50.u1.s1#4")) (k := (val% «verify_tables» "s50.u1.s1#0")) (by omega) (by decide +kernel)) (hlow _ (by omega)) (hlow _ (by omega))
  have rc2 := z_rc (rd := rd) (a := n - τ 2) (K := 32) (by omega) x2 (k32 (pos% «verify_tables» "s50.u2.s1#0") (val% «verify_tables» "s50.u2.s1#0") (by decide +kernel))
    (vt_rcAt hl (pos% «verify_tables» "s50.u2.s1#1" + 1) (x := (val% «verify_tables» "s50.u2.s1#1")) (y := (val% «verify_tables» "s50.u2.s1#2")) (t1 := (val% «verify_tables» "s50.u2.s1#3")) (t2 := (val% «verify_tables» "s50.u2.s1#4")) (k := (val% «verify_tables» "s50.u2.s1#0")) (by omega) (by decide +kernel)) (hlow _ (by omega)) (hlow _ (by omega))
  have rc3 := z_rc (rd := rd) (a := n - τ 3) (K := 32) (by omega) x3 (k32 (pos% «verify_tables» "s50.u3.s1#0") (val% «verify_tables» "s50.u3.s1#0") (by decide +kernel))
    (vt_rcAt hl (pos% «verify_tables» "s50.u3.s1#1" + 1) (x := (val% «verify_tables» "s50.u3.s1#1")) (y := (val% «verify_tables» "s50.u3.s1#2")) (t1 := (val% «verify_tables» "s50.u3.s1#3")) (t2 := (val% «verify_tables» "s50.u3.s1#4")) (k := (val% «verify_tables» "s50.u3.s1#0")) (by omega) (by decide +kernel)) (hlow _ (by omega)) (hlow _ (by omega))
  have rc4 := z_rc (rd := rd) (a := n - τ 4) (K := 32) (by omega) x4 (k32 (pos% «verify_tables» "s50.u4.s1#0") (val% «verify_tables» "s50.u4.s1#0") (by decide +kernel))
    (vt_rcAt hl (pos% «verify_tables» "s50.u4.s1#1" + 1) (x := (val% «verify_tables» "s50.u4.s1#1")) (y := (val% «verify_tables» "s50.u4.s1#2")) (t1 := (val% «verify_tables» "s50.u4.s1#3")) (t2 := (val% «verify_tables» "s50.u4.s1#4")) (k := (val% «verify_tables» "s50.u4.s1#0")) (by omega) (by decide +kernel)) (hlow _ (by omega)) (hlow _ (by omega))
  have rc5 := z_rc (rd := rd) (a := n - τ 5) (K := 32) (by omega) x5 (k32 (pos% «verify_tables» "s50.u5.s1#0") (val% «verify_tables» "s50.u5.s1#0") (by decide +kernel))
    (vt_rcAt hl (pos% «verify_tables» "s50.u5.s1#1" + 1) (x := (val% «verify_tables» "s50.u5.s1#1")) (y := (val% «verify_tables» "s50.u5.s1#2")) (t1 := (val% «verify_tables» "s50.u5.s1#3")) (t2 := (val% «verify_tables» "s50.u5.s1#4")) (k := (val% «verify_tables» "s50.u5.s1#0")) (by omega) (by decide +kernel)) (hlow _ (by omega)) (hlow _ (by omega))
  have m0 := z_div (rd := rd) g0 n0
  have m1 := z_div (rd := rd) g1 n1
  have m2 := z_div (rd := rd) g2 n2
  have m3 := z_div (rd := rd) g3 n3
  have m4 := z_div (rd := rd) g4 n4
  have m5 := z_div (rd := rd) g5 n5
  -- n ≤ m
  have g7 := vt_divAt (rd := rd) (w := w) hl (pos% «verify_tables» "s52#1") (d := (val% «verify_tables» "g_bus_mu")) (x := (val% «verify_tables» "s52#1")) (y := (val% «verify_tables» "g_zc_n")) (by omega) (by decide +kernel)
  have x7 : σv (.n (val% «verify_tables» "s52#1")) = gen ^ (m - n) := by rw [g7, h5, vn, ← pow_sub₀ _ gen_ne_zero hnm]
  have rc7 := z_rc (rd := rd) (a := m - n) (K := 32) (by omega) x7 (k32 (pos% «verify_tables» "s52#0") (val% «verify_tables» "s52#0") (by decide +kernel))
    (vt_rcAt hl (pos% «verify_tables» "s52#1" + 1) (x := (val% «verify_tables» "s52#1")) (y := (val% «verify_tables» "s52#2")) (t1 := (val% «verify_tables» "s52#3")) (t2 := (val% «verify_tables» "s52#4")) (k := (val% «verify_tables» "s52#0")) (by omega) (by decide +kernel)) (hlow _ (by omega)) (hlow _ (by omega))
  have m7 := z_div (rd := rd) g7 (by rw [vn]; exact pow_ne_zero _ gen_ne_zero)
  -- some τ_t is n
  have hz : σv (.n (val% «verify_tables» "zc_is_a_tau@6")) = 0 := by
    rw [zM hl (pos% «verify_tables» "zc_is_a_tau@6") (val% «verify_tables» "zc_is_a_tau@6") (val% «verify_tables» "zc_is_a_tau@5") (val% «verify_tables» "zc_is_a_tau@6~0") (by omega) (by omega) (by decide +kernel),
      zM hl (pos% «verify_tables» "zc_is_a_tau@5") (val% «verify_tables» "zc_is_a_tau@5") (val% «verify_tables» "zc_is_a_tau@4") (val% «verify_tables» "zc_is_a_tau@5~0") (by omega) (by omega) (by decide +kernel),
      zM hl (pos% «verify_tables» "zc_is_a_tau@4") (val% «verify_tables» "zc_is_a_tau@4") (val% «verify_tables» "zc_is_a_tau@3") (val% «verify_tables» "zc_is_a_tau@4~0") (by omega) (by omega) (by decide +kernel),
      zM hl (pos% «verify_tables» "zc_is_a_tau@3") (val% «verify_tables» "zc_is_a_tau@3") (val% «verify_tables» "zc_is_a_tau@2") (val% «verify_tables» "zc_is_a_tau@3~0") (by omega) (by omega) (by decide +kernel),
      zM hl (pos% «verify_tables» "zc_is_a_tau@2") (val% «verify_tables» "zc_is_a_tau@2") (val% «verify_tables» "zc_is_a_tau@1") (val% «verify_tables» "zc_is_a_tau@2~0") (by omega) (by omega) (by decide +kernel),
      zA hl (pos% «verify_tables» "zc_is_a_tau@1") (val% «verify_tables» "zc_is_a_tau@1") (val% «verify_tables» "g_zc_n") (val% «verify_tables» "kb[2]") (by decide +kernel), zA hl (pos% «verify_tables» "zc_is_a_tau@2~0") (val% «verify_tables» "zc_is_a_tau@2~0") (val% «verify_tables» "g_zc_n") (val% «verify_tables» "kb[3]") (by decide +kernel),
      zA hl (pos% «verify_tables» "zc_is_a_tau@3~0") (val% «verify_tables» "zc_is_a_tau@3~0") (val% «verify_tables» "g_zc_n") (val% «verify_tables» "kb[4]") (by decide +kernel), zA hl (pos% «verify_tables» "zc_is_a_tau@4~0") (val% «verify_tables» "zc_is_a_tau@4~0") (val% «verify_tables» "g_zc_n") (val% «verify_tables» "kb[5]") (by decide +kernel),
      zA hl (pos% «verify_tables» "zc_is_a_tau@5~0") (val% «verify_tables» "zc_is_a_tau@5~0") (val% «verify_tables» "g_zc_n") (val% «verify_tables» "kb[6]") (by decide +kernel), zA hl (pos% «verify_tables» "zc_is_a_tau@6~0") (val% «verify_tables» "zc_is_a_tau@6~0") (val% «verify_tables» "g_zc_n") (val% «verify_tables» "kb[7]") (by decide +kernel),
      vn, hkb 0 (by norm_num), hkb 1 (by norm_num), hkb 2 (by norm_num), hkb 3 (by norm_num),
      hkb 4 (by norm_num), hkb 5 (by norm_num)]
    obtain ⟨t, ht, hte⟩ := hτn
    interval_cases t <;> simp [hte, CharTwo.add_self_eq_zero]
  have a2418 : VSH (coreProgram.Rel rd) rd σv (.atom (.assertEq (.n (val% «verify_tables» "zc_is_a_tau@6")) (.n
      (val% «verify_tables» "s51#0")))) := by
    show σv (.n (val% «verify_tables» "zc_is_a_tau@6")) + σv (.n (val% «verify_tables» "s51#0")) = 0
    rw [hz, zK hl (pos% «verify_tables» "s51#0") (val% «verify_tables» "s51#0") (word 0 0) (by decide +kernel), word_zero, add_zero]
  -- the capacity cells and ξ's permutation
  have rdc : ∀ i < 5, (σv (.n ((val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0") + i))).limb 2 = 0 ∧
      VSH (coreProgram.Rel rd) rd σv (.atom (.load (.n
      ((val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0") + i)) (.n (val% «verify_tables» "bfs0@3"))
      (8 + i))) := by
    intro i hi
    obtain ⟨v, hv, hv2⟩ := hcap i hi
    have key : ∀ p, stmtsEqb [.atom (.load (.n ((val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0") + i)) (.n (val% «verify_tables» "bfs0@3"))
        (8 + i))] ((vtAt p).take 1) = true →
        Atom.load (.n ((val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0") + i)) (.n (val% «verify_tables» "bfs0@3")) (8 + i) ∉ vtSL → (σv (.n
        ((val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0") + i))).limb 2 = 0 ∧
          VSH (coreProgram.Rel rd) rd σv (.atom (.load (.n ((val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0") + i)) (.n (val% «verify_tables» "bfs0@3")) (8 + i))) :=
      fun p h1 h2 ↦ by
        obtain ⟨e, r⟩ := vt_readAt hl p h1 h2 hv
        exact ⟨by rw [e]; exact hv2, r⟩
    interval_cases i
    · exact key (pos% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0") (by decide +kernel) (by decide +kernel)
    · exact key (pos% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[1]") (by decide +kernel) (by decide +kernel)
    · exact key (pos% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[2]") (by decide +kernel) (by decide +kernel)
    · exact key (pos% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[3]") (by decide +kernel) (by decide +kernel)
    · exact key (pos% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[4]") (by decide +kernel) (by decide +kernel)
  have hpk := vtc_packTop (rd := rd) (wo := w) hl (x := .n (val% «verify_tables» "x@9")) (b :=
      (val% «verify_tables» "x@9") + 1) (t := dsObserve)
    (pos := (pos% «verify_tables» "x@9") + 1) (by simp) (by decide +kernel)
  have hzs := vt_zeros (rd := rd) (w := w) (args := args) hl
  have kk := vtB_keccakAt (rd := rd) (wo := w) (ins := [.n (val% «verify_tables» "rate[0]@3"),
      .n (val% «verify_tables» "rate[1]@3"), .n vtZ, .n vtZ, .n vtZ,
      .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#1[2]"),
    .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#1[3]"),
        .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#1[4]"),
        .n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0"),
        .n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[1]"),
        .n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[2]"),
        .n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[3]"),
        .n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[4]")]) (outs := vRun (val% «verify_tables» "nxt[0]@3") 13)
            (z := vtZ) hl (pos% «verify_tables» "nxt[0]@3")
    (by decide +kernel) rfl (by simp) ⟨hzs 0 (by norm_num), hzs 1 (by norm_num)⟩ (by
      have z0 : ∀ i < 4, (σv (.n (vtZ + i))).limb 2 = 0 := fun i hi ↦ by rw [hzs i hi]; rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro v (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact hpk.1
      · exact hpk.2
      · exact z0 0 (by norm_num)
      · exact z0 0 (by norm_num)
      · exact z0 0 (by norm_num)
      · exact z0 1 (by norm_num)
      · exact z0 2 (by norm_num)
      · exact z0 3 (by norm_num)
      · exact (rdc 0 (by norm_num)).1
      · exact (rdc 1 (by norm_num)).1
      · exact (rdc 2 (by norm_num)).1
      · exact (rdc 3 (by norm_num)).1
      · exact (rdc 4 (by norm_num)).1)
  have hfa' : VSH (coreProgram.Rel rd) rd σv (.atom (.frameAddr (.n (val% «verify_tables» "s61.i0:fs_store.s1#0"))
      (vRun (val% «verify_tables» "nxt[0]@3") 13))) := by
    refine ⟨(hfa 0 (by norm_num)).1, fun k hk v hv ↦ ?_⟩
    simp only [length_vRun] at hk
    rw [(hfa k hk).2] at hv
    simp only [Option.some.injEq] at hv
    simp [vRun, ← hv]
  -- ξ's powers and the target
  have p0 : σv (.n (val% «verify_tables» "zc_xi_pows[0]")) = 1 := (zK hl (pos% «verify_tables» "zc_xi_pows[0]") (val% «verify_tables» "zc_xi_pows[0]") (word 1 0)
      (by decide +kernel)).trans word_one
  have p1 : σv (.n (val% «verify_tables» "zc_xi_pows[1]")) = σv (.n (val% «verify_tables» "challenge@2")) ^ 1 := by
    rw [zM hl (pos% «verify_tables» "zc_xi_pows[1]") (val% «verify_tables» "zc_xi_pows[1]") (val% «verify_tables» "zc_xi_pows[0]") (val% «verify_tables» "challenge@2") (by omega) (by omega) (by decide +kernel), p0, one_mul, pow_one]
  have p2 : σv (.n (val% «verify_tables» "zc_xi_pows[2]")) = σv (.n (val% «verify_tables» "challenge@2")) ^ 2 := by
    rw [zM hl (pos% «verify_tables» "zc_xi_pows[2]") (val% «verify_tables» "zc_xi_pows[2]") (val% «verify_tables» "zc_xi_pows[1]") (val% «verify_tables» "challenge@2") (by omega) (by omega) (by decide +kernel), p1, ← pow_succ]
  have vT : σv (.n (val% «verify_tables» "bus_target@3")) = zTarget σv (σv (.n
      (val% «verify_tables» "challenge@2"))) := by
    rw [zA hl (pos% «verify_tables» "bus_target@3") (val% «verify_tables» "bus_target@3") (val% «verify_tables» "bus_target@2") (val% «verify_tables» "bus_target@3~0") (by decide +kernel), zA hl (pos% «verify_tables» "bus_target@2") (val% «verify_tables» "bus_target@2") (val% «verify_tables» "bus_target@1") (val% «verify_tables» "bus_target@2~0") (by decide +kernel),
      zM hl (pos% «verify_tables» "bus_target@1") (val% «verify_tables» "bus_target@1") (val% «verify_tables» "zc_xi_pows[0]") (val% «verify_tables» "bus_table_total[0]") (by omega) (by omega) (by decide +kernel),
      zM hl (pos% «verify_tables» "bus_target@2~0") (val% «verify_tables» "bus_target@2~0") (val% «verify_tables» "zc_xi_pows[1]") (val% «verify_tables» "bus_table_total[1]") (by omega) (by omega) (by decide +kernel),
      zM hl (pos% «verify_tables» "bus_target@3~0") (val% «verify_tables» "bus_target@3~0") (val% «verify_tables» "zc_xi_pows[2]") (val% «verify_tables» "bus_table_total[2]") (by omega) (by omega) (by decide +kernel), p0, p1, p2, zTarget]
    ring
  -- the buffers
  have alloc : ∀ (p d k : ℕ), stmtsEqb [.atom (.hint (.alloc (.n d) k))] ((vtAt p).take 1) = true →
      σv (.n d) = w d := fun p d k heq ↦ vt_goodAt (rd := rd) (w := w) hl p _ heq
  have vR : σv (.n (val% «verify_tables» "zc_rounds")) = w (val% «verify_tables» "zc_rounds") := alloc (pos% «verify_tables» "zc_rounds") (val% «verify_tables» "zc_rounds") 105 (by decide +kernel)
  have vCp : σv (.n (val% «verify_tables» "zc_cprod")) = w (val% «verify_tables» "zc_cprod") := alloc (pos% «verify_tables» "zc_cprod") (val% «verify_tables» "zc_cprod") 35 (by decide +kernel)
  have vRk : σv (.n (val% «verify_tables» "zc_rk")) = w (val% «verify_tables» "zc_rk") := alloc (pos% «verify_tables» "zc_rk") (val% «verify_tables» "zc_rk") 34 (by decide +kernel)
  have vPeq : σv (.n (val% «verify_tables» "zc_peq")) = w (val% «verify_tables» "zc_peq") := alloc (pos% «verify_tables» "zc_peq") (val% «verify_tables» "zc_peq") 35 (by decide +kernel)
  have r0 := zcRoundsW_reads hR 0 (by omega)
  simp only [zcRecW, zcRec, Nat.mul_zero, pow_zero, mul_one] at r0
  have r00 : LoadHolds rd (σv (.n (val% «verify_tables» "zc_rounds"))) 0 (tr 0) := by
    have h := r0 0 (by simp)
    simpa [zcRec] using h
  have r01 : LoadHolds rd (σv (.n (val% «verify_tables» "zc_rounds"))) 1 (σv (.n
      (val% «verify_tables» "cursor@4")) * gen) := by
    have h := r0 1 (by simp)
    simpa [zcRec] using h
  have r02 : LoadHolds rd (σv (.n (val% «verify_tables» "zc_rounds"))) 2 (σv (.n
      (val% «verify_tables» "bus_target@3"))) := by
    have h := r0 2 (by simp)
    simpa [zcRec] using h
  have s2444 := vt_store (rd := rd) (w := w) (args := args) (d := .n
      (val% «verify_tables» "s61.i0:fs_store.s1#0")) r00 htr.symm
  have v2424 : σv (.n (val% «verify_tables» "s62#1")) = σv (.n (val% «verify_tables» "cursor@4")) * gen := by
    rw [zM hl (pos% «verify_tables» "s62#1") (val% «verify_tables» "s62#1") (val% «verify_tables» "cursor@4") (val% «verify_tables» "s62#0") (by omega) (by omega) (by decide +kernel),
      zK hl (pos% «verify_tables» "s62#0") (val% «verify_tables» "s62#0") (word 2 0) (by decide +kernel), word_gen]
  have s2447 := vt_store (rd := rd) (w := w) (args := args) (d := .n (val% «verify_tables» "s62#1")) r01 v2424
  have s2448 := vt_store (rd := rd) (w := w) (args := args) (d := .n (val% «verify_tables» "bus_target@3")) r02 rfl
  have hc0 : LoadHolds rd (σv (.n (val% «verify_tables» "zc_cprod"))) 0 1 := by
    simpa [zcCprodW] using hC 0 (by simp [zcCprodW])
  have s2450 := vt_store (rd := rd) (w := w) (args := args) (d := .n (val% «verify_tables» "s64#0")) hc0
    ((zK hl (pos% «verify_tables» "s64#0") (val% «verify_tables» "s64#0") (word 1 0) (by decide +kernel)).trans word_one)
  -- the rounds
  have v2428 : σv (.n (val% «verify_tables» "s66#1")) = 1 + gen ^ n := by
    rw [zA hl (pos% «verify_tables» "s66#1") (val% «verify_tables» "s66#1") (val% «verify_tables» "s66#0") (val% «verify_tables» "g_zc_n") (by decide +kernel), zK hl (pos% «verify_tables» "s66#0") (val% «verify_tables» "s66#0") (word 1 0) (by decide +kernel), word_one, vn]
  have c2455 : VSH (coreProgram.Rel rd) rd σv
      (.callIf (.n (val% «verify_tables» "s66#1")) fn_idx% «verify_tables_loop0» [.n (val% «verify_tables» "s66#2"),
      .n (val% «verify_tables» "g_zc_n"), .n (val% «verify_tables» "zc_rounds"), .n (val% «verify_tables» "zc_rk"),
      .n (val% «verify_tables» "zc_cprod")]) := by
    refine ⟨by rw [v2428]; exact isInK_add (by simpa using gen_pow_isInK 0) (gen_pow_isInK n),
      fun hne => ?_⟩
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exact absurd (by rw [v2428, pow_zero]; exact CharTwo.add_self_eq_zero 1) hne
      · exact h
    simp only [List.map_cons, List.map_nil]
    rw [(zK hl (pos% «verify_tables» "s66#2") (val% «verify_tables» "s66#2") (word 1 0) (by decide +kernel)).trans word_one, vn]
    exact hloop hn0
  -- the last record
  have vL : σv (.n (val% «verify_tables» "zc_last")) = σv (.n (val% «verify_tables» "zc_rounds")) * gen ^ (3 * n) := by
    rw [zM hl (pos% «verify_tables» "zc_last") (val% «verify_tables» "zc_last") (val% «verify_tables» "zc_rounds") (val% «verify_tables» "zc_last~1") (by omega) (by omega) (by decide +kernel),
      zM hl (pos% «verify_tables» "zc_last~1") (val% «verify_tables» "zc_last~1") (val% «verify_tables» "zc_last~0") (val% «verify_tables» "g_zc_n") (by omega) (by omega) (by decide +kernel),
      zM hl (pos% «verify_tables» "zc_last~0") (val% «verify_tables» "zc_last~0") (val% «verify_tables» "g_zc_n") (val% «verify_tables» "g_zc_n") (by omega) (by omega) (by decide +kernel), vn]
    ring
  have rn := zcRoundsW_reads hR n le_rfl
  rw [zcRecW, ← vL] at rn
  obtain ⟨e42, r42⟩ := vt_readAt hl (pos% «verify_tables» "sp@2") (d := .n
      (val% «verify_tables» "sp@2")) (by decide +kernel) (by decide +kernel) (rn 0 (by simp))
  obtain ⟨e43, r43⟩ := vt_readAt hl (pos% «verify_tables» "cursor@5") (d := .n
      (val% «verify_tables» "cursor@5")) (by decide +kernel) (by decide +kernel) (rn 1 (by simp))
  obtain ⟨e44, r44⟩ := vt_readAt hl (pos% «verify_tables» "claim") (d := .n
      (val% «verify_tables» "claim")) (by decide +kernel) (by decide +kernel) (rn 2 (by simp))
  -- the equality prefix
  have c2463 : VSH (coreProgram.Rel rd) rd σv
      (.call fn_idx% «eq_prefix_chain_rev» [.n (val% «verify_tables» "zc_peq"), .n (val% «verify_tables» "chi"),
      .n (val% «verify_tables» "zc_rk"), .n (val% «verify_tables» "zeta1"),
      .n (val% «verify_tables» "g_zc_n")] []) := by
    show coreProgram.Rel rd _ _ _
    simp only [List.map_cons, List.map_nil]
    rw [vn]
    refine (eq_prefix_chain_rev_holds rd _ _).mpr ⟨rfl, z_rcd (by omega) (hlow _ (by omega))
      (hlow _ (by omega)), n, by omega, rfl, zc_chiRev hrk hchi, zcChis S0 _ xs n, zs1.take n,
      by simp [zcChis, zcRkW],
      by simp; omega, hchi, fun k hk => by rw [List.getElem_take]; exact hz1 _ _, fun j hj => ?_⟩
    have := hP j (by simp; omega)
    simpa using this
  refine ⟨vt_blockR hl vtZLo (vtZHi - vtZLo) zRest zRest_eq fun s hs _ ↦ ?_, vn, ?_, vT, vR, vCp, vRk,
    vPeq, e42, ?_, e44⟩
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
    · exact a2418
    · exact m7
    · exact rc7
    · exact (rdc 0 (by norm_num)).2
    · exact (rdc 1 (by norm_num)).2
    · exact (rdc 2 (by norm_num)).2
    · exact (rdc 3 (by norm_num)).2
    · exact (rdc 4 (by norm_num)).2
    · exact kk
    · exact hfa'
    · exact s2444
    · exact s2447
    · exact s2448
    · exact s2450
    · exact c2455
    · exact r42
    · exact r43
    · exact r44
    · exact c2463
  · intro k hk
    interval_cases k
    · rw [p0, pow_zero]
    · exact p1
    · exact p2
  · rw [e43]; simp

end

end
end LeanVM.Guest.B1.Tables
