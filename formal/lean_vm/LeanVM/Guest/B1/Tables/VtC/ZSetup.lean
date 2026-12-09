/-
  LeanVM.Guest.B1.Tables.VtC.ZSetup

  `verify_tables`' statements `g_zc_n ..< zc_peq`'s call, completely: the table sumcheck's round
  count, its batching challenge's grind and powers, its target, its rounds and its equality prefix.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.ZBase
import LeanVM.Guest.B1.Eq.EqPrefixRev
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
public import LeanVM.Guest.B1.Tables.VtC.Hon
public import LeanVM.Guest.B1.Eq.MeaningP
public import LeanVM.Guest.B1.Bits.GrindFwd
public import LeanVM.Guest.B1.Tables.Vt.SpecPhase
import LeanVM.Guest.B1.Common.Atoms
import LeanVM.Guest.B1.Fs.Templates
import LeanVM.Guest.Value.Bits
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Two

/-!
# The table sumcheck's setup, completely

Helpers for the honest valuation: a read of a word the memory holds (`z_read`), a product read
as a quotient (`z_div`), a passing range check (`z_rc`, `z_rcd`).

The statements split in three slices: `zA` (the round count, the first permutation of `ξ`'s
grind), the grind check (`gcInlineT`, `vt_xiGrind`), `zC` (`ξ`'s powers, the target, the rounds,
the last record, the equality prefix).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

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

theorem z_w4 : word 4 0 = gen ^ 2 := word_two_pow (a := 2) (by decide)

end Helpers

/-- The bus target: `ξ^11·T_0 + ξ^12·T_1 + ξ^13·T_2` on the sides' totals. -/
def zTarget (σ : Val) (ξ : E) : E :=
  ξ ^ 11 * σ (.n (val% «verify_tables» "bus_table_total[0]")) + ξ ^ 12 * σ (.n (val% «verify_tables» "bus_table_total[1]")) +
    ξ ^ 13 * σ (.n (val% «verify_tables» "bus_table_total[2]"))

/-- What statements `g_zc_n ..< zc_peq`'s call give: `g^n`, `ξ` and the token after it (the
oracle's words), the target, the buffers' pointers, and the last record (its token, the cursor
`3n` words on, the final claim). -/
def ZOut (σ : Val) (w : ℕ → E) (S0 : KeccakState) (tr : ℕ → E) (xs : List E) (n : ℕ) : Prop :=
  σ (.n (val% «verify_tables» "g_zc_n")) = gen ^ n ∧ σ (.n (val% «verify_tables» "nxt[0]@3")) = w (val% «verify_tables» "nxt[0]@3") ∧
    σ (.n (val% «verify_tables» "nxt[2]@3")) = w (val% «verify_tables» "nxt[2]@3") ∧
    σ (.n (val% «verify_tables» "bus_target@3")) = zTarget σ (w (val% «verify_tables» "nxt[0]@3")) ∧
    σ (.n (val% «verify_tables» "zc_rounds")) = w (val% «verify_tables» "zc_rounds") ∧ σ (.n (val% «verify_tables» "zc_cprod")) = w (val% «verify_tables» "zc_cprod") ∧
    σ (.n (val% «verify_tables» "zc_rk")) = w (val% «verify_tables» "zc_rk") ∧ σ (.n (val% «verify_tables» "zc_peq")) = w (val% «verify_tables» "zc_peq") ∧ σ (.n (val% «verify_tables» "sp")) = tr n ∧
    σ (.n (val% «verify_tables» "cursor@5")) = σ (.n (val% «verify_tables» "cursor@4")) * gen ^ 2 * gen ^ (3 * n) ∧
    σ (.n (val% «verify_tables» "claim")) = (zcRec S0 (zTarget σ (w (val% «verify_tables» "nxt[0]@3"))) xs n).2

/-! ## The slices -/

/-- Statements `g_zc_n ..< wins[0]`: the round count, the nonce, `ξ`'s permutation. -/
noncomputable def zA : List Stmt := [
    .atom (.hint (.witness "zc_tau_max" (.stack [.n (val% «verify_tables» "g_zc_n")]))),
    .atom (.const (.n (val% «verify_tables» "s51.u0.s1#0")) (word 4294967296 0)),
    .atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s51.u0.s1#1")) (.n (val% «verify_tables» "kb[2]"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s51.u0.s1#1")) (.n (val% «verify_tables» "s51.u0.s1#2")) (.n (val% «verify_tables» "s51.u0.s1#3")) (.n (val% «verify_tables» "s51.u0.s1#4")) (.n (val% «verify_tables» "s51.u0.s1#0"))),
    .atom (.add (.n (val% «verify_tables» "zc_is_a_tau@1")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "kb[2]"))),
    .atom (.const (.n (val% «verify_tables» "s51.u1.s1#0")) (word 4294967296 0)),
    .atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s51.u1.s1#1")) (.n (val% «verify_tables» "kb[3]"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s51.u1.s1#1")) (.n (val% «verify_tables» "s51.u1.s1#2")) (.n (val% «verify_tables» "s51.u1.s1#3")) (.n (val% «verify_tables» "s51.u1.s1#4")) (.n (val% «verify_tables» "s51.u1.s1#0"))),
    .atom (.add (.n (val% «verify_tables» "zc_is_a_tau@2~0")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "kb[3]"))),
    .atom (.mul (.n (val% «verify_tables» "zc_is_a_tau@2")) (.n (val% «verify_tables» "zc_is_a_tau@1")) (.n (val% «verify_tables» "zc_is_a_tau@2~0"))),
    .atom (.const (.n (val% «verify_tables» "s51.u2.s1#0")) (word 4294967296 0)),
    .atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s51.u2.s1#1")) (.n (val% «verify_tables» "kb[4]"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s51.u2.s1#1")) (.n (val% «verify_tables» "s51.u2.s1#2")) (.n (val% «verify_tables» "s51.u2.s1#3")) (.n (val% «verify_tables» "s51.u2.s1#4")) (.n (val% «verify_tables» "s51.u2.s1#0"))),
    .atom (.add (.n (val% «verify_tables» "zc_is_a_tau@3~0")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "kb[4]"))),
    .atom (.mul (.n (val% «verify_tables» "zc_is_a_tau@3")) (.n (val% «verify_tables» "zc_is_a_tau@2")) (.n (val% «verify_tables» "zc_is_a_tau@3~0"))),
    .atom (.const (.n (val% «verify_tables» "s51.u3.s1#0")) (word 4294967296 0)),
    .atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s51.u3.s1#1")) (.n (val% «verify_tables» "kb[5]"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s51.u3.s1#1")) (.n (val% «verify_tables» "s51.u3.s1#2")) (.n (val% «verify_tables» "s51.u3.s1#3")) (.n (val% «verify_tables» "s51.u3.s1#4")) (.n (val% «verify_tables» "s51.u3.s1#0"))),
    .atom (.add (.n (val% «verify_tables» "zc_is_a_tau@4~0")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "kb[5]"))),
    .atom (.mul (.n (val% «verify_tables» "zc_is_a_tau@4")) (.n (val% «verify_tables» "zc_is_a_tau@3")) (.n (val% «verify_tables» "zc_is_a_tau@4~0"))),
    .atom (.const (.n (val% «verify_tables» "s51.u4.s1#0")) (word 4294967296 0)),
    .atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s51.u4.s1#1")) (.n (val% «verify_tables» "kb[6]"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s51.u4.s1#1")) (.n (val% «verify_tables» "s51.u4.s1#2")) (.n (val% «verify_tables» "s51.u4.s1#3")) (.n (val% «verify_tables» "s51.u4.s1#4")) (.n (val% «verify_tables» "s51.u4.s1#0"))),
    .atom (.add (.n (val% «verify_tables» "zc_is_a_tau@5~0")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "kb[6]"))),
    .atom (.mul (.n (val% «verify_tables» "zc_is_a_tau@5")) (.n (val% «verify_tables» "zc_is_a_tau@4")) (.n (val% «verify_tables» "zc_is_a_tau@5~0"))),
    .atom (.const (.n (val% «verify_tables» "s51.u5.s1#0")) (word 4294967296 0)),
    .atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s51.u5.s1#1")) (.n (val% «verify_tables» "kb[7]"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s51.u5.s1#1")) (.n (val% «verify_tables» "s51.u5.s1#2")) (.n (val% «verify_tables» "s51.u5.s1#3")) (.n (val% «verify_tables» "s51.u5.s1#4")) (.n (val% «verify_tables» "s51.u5.s1#0"))),
    .atom (.add (.n (val% «verify_tables» "zc_is_a_tau@6~0")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "kb[7]"))),
    .atom (.mul (.n (val% «verify_tables» "zc_is_a_tau@6")) (.n (val% «verify_tables» "zc_is_a_tau@5")) (.n (val% «verify_tables» "zc_is_a_tau@6~0"))),
    .atom (.const (.n (val% «verify_tables» "s52#0")) (word 0 0)),
    .atom (.assertEq (.n (val% «verify_tables» "zc_is_a_tau@6")) (.n (val% «verify_tables» "s52#0"))),
    .atom (.const (.n (val% «verify_tables» "s53#0")) (word 4294967296 0)),
    .atom (.mul (.n (val% «verify_tables» "g_bus_mu")) (.n (val% «verify_tables» "s53#1")) (.n (val% «verify_tables» "g_zc_n"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s53#1")) (.n (val% «verify_tables» "s53#2")) (.n (val% «verify_tables» "s53#3")) (.n (val% «verify_tables» "s53#4")) (.n (val% «verify_tables» "s53#0"))),
    .atom (.load (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s0#0")) (.n (val% «verify_tables» "cursor@4")) 1),
    .atom (.copy (.n (val% «verify_tables» "rate[2]@3")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s0#0"))),
    .atom (.const (.n (val% «verify_tables» "rate[3]@3")) (word 0 4)),
    .atom (.keccak [.n (val% «verify_tables» "rate[0]@3"), .n (val% «verify_tables» "rate[1]@3"), .n (val% «verify_tables» "rate[2]@3"), .n (val% «verify_tables» "rate[3]@3"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[2]"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]")] (.n (val% «verify_tables» "bfs0@3")) [.n (val% «verify_tables» "nxt[0]@3"), .n (val% «verify_tables» "nxt[1]@3"), .n (val% «verify_tables» "nxt[2]@3")] 0 (.ofBits { w0 := true, w1 := true, more := true, cont := true }))]

/-- Statements `zc_xi_pows[0] ..< zc_peq`'s call, the call included. -/
noncomputable def zC : List Stmt := [
    .atom (.const (.n (val% «verify_tables» "zc_xi_pows[0]")) (word 1 0)),
    .atom (.mul (.n (val% «verify_tables» "zc_xi_pows[1]")) (.n (val% «verify_tables» "zc_xi_pows[0]")) (.n (val% «verify_tables» "nxt[0]@3"))),
    .atom (.mul (.n (val% «verify_tables» "zc_xi_pows[2]")) (.n (val% «verify_tables» "zc_xi_pows[1]")) (.n (val% «verify_tables» "nxt[0]@3"))),
    .atom (.mul (.n (val% «verify_tables» "zc_xi_pows[3]")) (.n (val% «verify_tables» "zc_xi_pows[2]")) (.n (val% «verify_tables» "nxt[0]@3"))),
    .atom (.mul (.n (val% «verify_tables» "zc_xi_pows[4]")) (.n (val% «verify_tables» "zc_xi_pows[3]")) (.n (val% «verify_tables» "nxt[0]@3"))),
    .atom (.mul (.n (val% «verify_tables» "zc_xi_pows[5]")) (.n (val% «verify_tables» "zc_xi_pows[4]")) (.n (val% «verify_tables» "nxt[0]@3"))),
    .atom (.mul (.n (val% «verify_tables» "zc_xi_pows[6]")) (.n (val% «verify_tables» "zc_xi_pows[5]")) (.n (val% «verify_tables» "nxt[0]@3"))),
    .atom (.mul (.n (val% «verify_tables» "zc_xi_pows[7]")) (.n (val% «verify_tables» "zc_xi_pows[6]")) (.n (val% «verify_tables» "nxt[0]@3"))),
    .atom (.mul (.n (val% «verify_tables» "zc_xi_pows[8]")) (.n (val% «verify_tables» "zc_xi_pows[7]")) (.n (val% «verify_tables» "nxt[0]@3"))),
    .atom (.mul (.n (val% «verify_tables» "zc_xi_pows[9]")) (.n (val% «verify_tables» "zc_xi_pows[8]")) (.n (val% «verify_tables» "nxt[0]@3"))),
    .atom (.mul (.n (val% «verify_tables» "zc_xi_pows[10]")) (.n (val% «verify_tables» "zc_xi_pows[9]")) (.n (val% «verify_tables» "nxt[0]@3"))),
    .atom (.mul (.n (val% «verify_tables» "zc_xi_pows[11]")) (.n (val% «verify_tables» "zc_xi_pows[10]")) (.n (val% «verify_tables» "nxt[0]@3"))),
    .atom (.mul (.n (val% «verify_tables» "zc_xi_pows[12]")) (.n (val% «verify_tables» "zc_xi_pows[11]")) (.n (val% «verify_tables» "nxt[0]@3"))),
    .atom (.mul (.n (val% «verify_tables» "zc_xi_pows[13]")) (.n (val% «verify_tables» "zc_xi_pows[12]")) (.n (val% «verify_tables» "nxt[0]@3"))),
    .atom (.mul (.n (val% «verify_tables» "bus_target@1")) (.n (val% «verify_tables» "zc_xi_pows[11]")) (.n (val% «verify_tables» "bus_table_total[0]"))),
    .atom (.mul (.n (val% «verify_tables» "bus_target@2~0")) (.n (val% «verify_tables» "zc_xi_pows[12]")) (.n (val% «verify_tables» "bus_table_total[1]"))),
    .atom (.add (.n (val% «verify_tables» "bus_target@2")) (.n (val% «verify_tables» "bus_target@1")) (.n (val% «verify_tables» "bus_target@2~0"))),
    .atom (.mul (.n (val% «verify_tables» "bus_target@3~0")) (.n (val% «verify_tables» "zc_xi_pows[13]")) (.n (val% «verify_tables» "bus_table_total[2]"))),
    .atom (.add (.n (val% «verify_tables» "bus_target@3")) (.n (val% «verify_tables» "bus_target@2")) (.n (val% «verify_tables» "bus_target@3~0"))),
    .atom (.hint (.alloc (.n (val% «verify_tables» "zc_rounds")) 105)),
    .atom (.hint (.alloc (.n (val% «verify_tables» "zc_cprod")) 35)),
    .atom (.load (.n (val% «verify_tables» "nxt[2]@3")) (.n (val% «verify_tables» "zc_rounds")) 0),
    .atom (.const (.n (val% «verify_tables» "s63#0")) (word 4 0)),
    .atom (.mul (.n (val% «verify_tables» "s63#1")) (.n (val% «verify_tables» "cursor@4")) (.n (val% «verify_tables» "s63#0"))),
    .atom (.load (.n (val% «verify_tables» "s63#1")) (.n (val% «verify_tables» "zc_rounds")) 1),
    .atom (.load (.n (val% «verify_tables» "bus_target@3")) (.n (val% «verify_tables» "zc_rounds")) 2),
    .atom (.const (.n (val% «verify_tables» "s65#0")) (word 1 0)),
    .atom (.load (.n (val% «verify_tables» "s65#0")) (.n (val% «verify_tables» "zc_cprod")) 0),
    .atom (.hint (.alloc (.n (val% «verify_tables» "zc_rk")) 34)),
    .atom (.const (.n (val% «verify_tables» "s67#0")) (word 1 0)),
    .atom (.add (.n (val% «verify_tables» "s67#1")) (.n (val% «verify_tables» "s67#0")) (.n (val% «verify_tables» "g_zc_n"))),
    .atom (.const (.n (val% «verify_tables» "s67#2")) (word 1 0)),
    .callIf (.n (val% «verify_tables» "s67#1")) fn_idx% «verify_tables_loop0» [.n (val% «verify_tables» "s67#2"), .n (val% «verify_tables» "g_zc_n"), .n (val% «verify_tables» "zc_rounds"), .n (val% «verify_tables» "tabs"), .n (val% «verify_tables» "zc_rk"), .n (val% «verify_tables» "zc_cprod")],
    .atom (.mul (.n (val% «verify_tables» "zc_last~0")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "g_zc_n"))),
    .atom (.mul (.n (val% «verify_tables» "zc_last~1")) (.n (val% «verify_tables» "zc_last~0")) (.n (val% «verify_tables» "g_zc_n"))),
    .atom (.mul (.n (val% «verify_tables» "zc_last")) (.n (val% «verify_tables» "zc_rounds")) (.n (val% «verify_tables» "zc_last~1"))),
    .atom (.load (.n (val% «verify_tables» "sp")) (.n (val% «verify_tables» "zc_last")) 0),
    .atom (.load (.n (val% «verify_tables» "cursor@5")) (.n (val% «verify_tables» "zc_last")) 1),
    .atom (.load (.n (val% «verify_tables» "claim")) (.n (val% «verify_tables» "zc_last")) 2),
    .atom (.hint (.alloc (.n (val% «verify_tables» "zc_peq")) 35)),
    .call fn_idx% «eq_prefix_chain_rev» [.n (val% «verify_tables» "zc_peq"), .n (val% «verify_tables» "chi"), .n (val% «verify_tables» "zc_rk"), .n (val% «verify_tables» "zeta1"), .n (val% «verify_tables» "g_zc_n")] []]

/-- `zA`'s statements evaluation alone does not settle. -/
noncomputable def zARest : List Stmt := [
    .atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s51.u0.s1#1")) (.n (val% «verify_tables» "kb[2]"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s51.u0.s1#1")) (.n (val% «verify_tables» "s51.u0.s1#2")) (.n (val% «verify_tables» "s51.u0.s1#3")) (.n (val% «verify_tables» "s51.u0.s1#4")) (.n (val% «verify_tables» "s51.u0.s1#0"))),
    .atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s51.u1.s1#1")) (.n (val% «verify_tables» "kb[3]"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s51.u1.s1#1")) (.n (val% «verify_tables» "s51.u1.s1#2")) (.n (val% «verify_tables» "s51.u1.s1#3")) (.n (val% «verify_tables» "s51.u1.s1#4")) (.n (val% «verify_tables» "s51.u1.s1#0"))),
    .atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s51.u2.s1#1")) (.n (val% «verify_tables» "kb[4]"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s51.u2.s1#1")) (.n (val% «verify_tables» "s51.u2.s1#2")) (.n (val% «verify_tables» "s51.u2.s1#3")) (.n (val% «verify_tables» "s51.u2.s1#4")) (.n (val% «verify_tables» "s51.u2.s1#0"))),
    .atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s51.u3.s1#1")) (.n (val% «verify_tables» "kb[5]"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s51.u3.s1#1")) (.n (val% «verify_tables» "s51.u3.s1#2")) (.n (val% «verify_tables» "s51.u3.s1#3")) (.n (val% «verify_tables» "s51.u3.s1#4")) (.n (val% «verify_tables» "s51.u3.s1#0"))),
    .atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s51.u4.s1#1")) (.n (val% «verify_tables» "kb[6]"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s51.u4.s1#1")) (.n (val% «verify_tables» "s51.u4.s1#2")) (.n (val% «verify_tables» "s51.u4.s1#3")) (.n (val% «verify_tables» "s51.u4.s1#4")) (.n (val% «verify_tables» "s51.u4.s1#0"))),
    .atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s51.u5.s1#1")) (.n (val% «verify_tables» "kb[7]"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s51.u5.s1#1")) (.n (val% «verify_tables» "s51.u5.s1#2")) (.n (val% «verify_tables» "s51.u5.s1#3")) (.n (val% «verify_tables» "s51.u5.s1#4")) (.n (val% «verify_tables» "s51.u5.s1#0"))),
    .atom (.assertEq (.n (val% «verify_tables» "zc_is_a_tau@6")) (.n (val% «verify_tables» "s52#0"))),
    .atom (.mul (.n (val% «verify_tables» "g_bus_mu")) (.n (val% «verify_tables» "s53#1")) (.n (val% «verify_tables» "g_zc_n"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s53#1")) (.n (val% «verify_tables» "s53#2")) (.n (val% «verify_tables» "s53#3")) (.n (val% «verify_tables» "s53#4")) (.n (val% «verify_tables» "s53#0"))),
    .atom (.load (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s0#0")) (.n (val% «verify_tables» "cursor@4")) 1),
    .atom (.keccak [.n (val% «verify_tables» "rate[0]@3"), .n (val% «verify_tables» "rate[1]@3"), .n (val% «verify_tables» "rate[2]@3"), .n (val% «verify_tables» "rate[3]@3"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[2]"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]")] (.n (val% «verify_tables» "bfs0@3")) [.n (val% «verify_tables» "nxt[0]@3"), .n (val% «verify_tables» "nxt[1]@3"), .n (val% «verify_tables» "nxt[2]@3")] 0 (.ofBits { w0 := true, w1 := true, more := true, cont := true }))]

/-- `zC`'s statements evaluation alone does not settle. -/
noncomputable def zCRest : List Stmt := [
    .atom (.load (.n (val% «verify_tables» "nxt[2]@3")) (.n (val% «verify_tables» "zc_rounds")) 0),
    .atom (.load (.n (val% «verify_tables» "s63#1")) (.n (val% «verify_tables» "zc_rounds")) 1),
    .atom (.load (.n (val% «verify_tables» "bus_target@3")) (.n (val% «verify_tables» "zc_rounds")) 2),
    .atom (.load (.n (val% «verify_tables» "s65#0")) (.n (val% «verify_tables» "zc_cprod")) 0),
    .callIf (.n (val% «verify_tables» "s67#1")) fn_idx% «verify_tables_loop0» [.n (val% «verify_tables» "s67#2"), .n (val% «verify_tables» "g_zc_n"), .n (val% «verify_tables» "zc_rounds"), .n (val% «verify_tables» "tabs"), .n (val% «verify_tables» "zc_rk"), .n (val% «verify_tables» "zc_cprod")],
    .atom (.load (.n (val% «verify_tables» "sp")) (.n (val% «verify_tables» "zc_last")) 0),
    .atom (.load (.n (val% «verify_tables» "cursor@5")) (.n (val% «verify_tables» "zc_last")) 1),
    .atom (.load (.n (val% «verify_tables» "claim")) (.n (val% «verify_tables» "zc_last")) 2),
    .call fn_idx% «eq_prefix_chain_rev» [.n (val% «verify_tables» "zc_peq"), .n (val% «verify_tables» "chi"), .n (val% «verify_tables» "zc_rk"), .n (val% «verify_tables» "zeta1"), .n (val% «verify_tables» "g_zc_n")] []]

/-- `ξ`'s grind check, inlined. -/
noncomputable def zG : List Stmt :=
  gcInlineT vtXiBits (val% «verify_tables» "wins[0]") (.n (val% «verify_tables» "nxt[1]@3")) (.n (val% «verify_tables» "tabs"))

theorem zA_at : stmtsEqb zA ((vtPre.drop (pos% «verify_tables» "g_zc_n")).take 39) = true := by
  simp only [vtPre_drop]; decide +kernel

theorem zC_at : stmtsEqb zC ((vtPre.drop (pos% «verify_tables» "zc_xi_pows[0]")).take 41) = true := by
  simp only [vtPre_drop]; decide +kernel

theorem zG_at : stmtsEqb zG ((vtPre.drop (pos% «verify_tables» "wins[0]")).take 49) = true := by
  simp only [vtPre_drop]; decide +kernel

theorem zA_rest : stmtsEqb (((vtAt (pos% «verify_tables» "g_zc_n")).take 39).filter (fun s ↦ !autoB s)) zARest = true := by
  decide +kernel

theorem zC_rest : stmtsEqb (((vtAt (pos% «verify_tables» "zc_xi_pows[0]")).take 41).filter (fun s ↦ !autoB s)) zCRest = true := by
  decide +kernel

theorem zG_atomsB : zG.all (fun s ↦ match s with | .atom (.assertNe ..) => false | .atom _ => true | _ => false) = true := by
  decide +kernel

theorem zG_atoms : AllAtoms zG := fun s hs ↦ by
  have := List.all_eq_true.mp zG_atomsB s hs
  match s, this with
  | .atom a, _ => exact ⟨a, rfl⟩

theorem zG_fixNe {s : Stmt} (hs : s ∈ zG) : fixNe s = s := by
  have := List.all_eq_true.mp zG_atomsB s hs
  cases s with
  | atom a => cases a <;> first | rfl | simp at this
  | _ => rfl

theorem zG_stores : ∀ a ∈ vtSL, loadInto (val% «verify_tables» "wins[0]") ((val% «verify_tables» "wins[0]") + (gcLen vtXiBits - 2)) a = false := by
  decide +kernel

/-- **`ξ`'s grind check holds** on the honest valuation, the oracle's windows the honest ones of the
permutation's cell `1`, which passes the proof of work. -/
theorem vt_xiGrind {rd : Reader} {w : ℕ → E} {args : List E} (hl : args.length = 18)
    (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2)
    (ht : WinTabs rd (vtσ rd w args (.n (val% «verify_tables» "tabs"))))
    (hwin : ∀ j ≤ gcW vtXiBits, w ((val% «verify_tables» "wins[0]") + j) = gcWin vtXiBits (w (val% «verify_tables» "nxt[1]@3")) j)
    (hpow : ((w (val% «verify_tables» "nxt[1]@3")).limb 0).lane.toNat % 2 ^ vtXiBits = 0)
    (h1 : vtσ rd w args (.n (val% «verify_tables» "nxt[1]@3")) = w (val% «verify_tables» "nxt[1]@3")) :
    ∀ s ∈ (vtPre.drop (pos% «verify_tables» "wins[0]")).take 49,
      VSH (coreProgram.Rel rd) rd (vtσ rd w args) s := by
  have hgi : ∀ s ∈ zG, GoodS rd vtSL w (vtσ rd w args) s := fun s hs ↦ by
    have := vt_goodS (rd := rd) (w := w) hl (vt_mem_slice zG_at hs)
    rwa [zG_fixNe hs] at this
  have HG := gcInline_holds_of_good (C := coreProgram.Rel rd) (kret := fun _ ↦ True) (next := True)
    (by decide) (by decide) (by decide) hgi zG_stores hrc ht (by rw [h1]; exact hwin)
    (by rw [h1]; exact hpow) trivial
  have hall := ((holdsList_atoms zG_atoms True (fun _ ↦ True)).mp HG).1
  intro s hs
  rw [← stmtsEqb_sound zG_at] at hs
  obtain ⟨a, rfl⟩ := zG_atoms s hs
  exact hall a hs

/-- **Statements `g_zc_n ..< zc_peq`'s call, completely**, on a free reader: the hinted `g^n` with
`n` the largest `τ_t` (at most `m = |point|`), the nonce read, `ξ`'s permutation and grind (the
oracle's words passing it), `ξ`'s powers, the target, the first record, `verify_tables_loop0`'s
rounds on the honest buffers (records with any tokens `tr`, running products, `chi`) and the
words `xs` at the cursor past the nonce, the last record, `eq_prefix_chain_rev` copying `zc_rk`
reversed into `chi` and its prefix weights against `zeta1`. -/
theorem vtZ_complete {rd : Reader} (hf : rd.free = true) {w : ℕ → E} {args : List E}
    (hl : args.length = 18) {m n : ℕ} {τ : ℕ → ℕ} (hτ : ∀ t < 6, τ t ≤ n) (hτn : ∃ t < 6, τ t = n)
    (hnm : n ≤ m) (hm : m ≤ 32) (h9 : (vtσ rd w args (.n (val% «verify_tables» "g_bus_mu"))) = gen ^ m)
    (hkb : ∀ t < 6, vtσ rd w args (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ τ t)
    (hlow : ∀ i < 64, (rd (Parameters.addressOfIndex i)).isSome) (hwn : w (val% «verify_tables» "g_zc_n") = gen ^ n)
    {nc : E} (hnc : LoadHolds rd (vtσ rd w args (.n (val% «verify_tables» "cursor@4"))) 1 nc)
    (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2)
    (ht : WinTabs rd (vtσ rd w args (.n (val% «verify_tables» "tabs"))))
    (hwin : ∀ j ≤ gcW vtXiBits, w ((val% «verify_tables» "wins[0]") + j) = gcWin vtXiBits (w (val% «verify_tables» "nxt[1]@3")) j)
    (hpow : ((w (val% «verify_tables» "nxt[1]@3")).limb 0).lane.toNat % 2 ^ vtXiBits = 0)
    {S0 : KeccakState} {tr : ℕ → E} (htr : tr 0 = w (val% «verify_tables» "nxt[2]@3"))
    {xs : List E} (hxl : xs.length = 3 * n) (hxs : ReadsAt rd ((vtσ rd w args (.n (val% «verify_tables» "cursor@4"))) * gen ^ 2) xs)
    (hR : ReadsAt rd (w (val% «verify_tables» "zc_rounds")) (zcRoundsW tr S0 (zTarget (vtσ rd w args) (w (val% «verify_tables» "nxt[0]@3"))) ((vtσ rd w args (.n (val% «verify_tables» "cursor@4"))) * gen ^ 2) xs n))
    (hC : ReadsAt rd (w (val% «verify_tables» "zc_cprod")) (zcCprodW S0 (zTarget (vtσ rd w args) (w (val% «verify_tables» "nxt[0]@3"))) xs n))
    (hrk : ReadsAt rd (w (val% «verify_tables» "zc_rk")) (zcRkW S0 (zTarget (vtσ rd w args) (w (val% «verify_tables» "nxt[0]@3"))) xs n))
    (hchi : ReadsAt rd (vtσ rd w args (.n (val% «verify_tables» "chi"))) (zcChis S0 (zTarget (vtσ rd w args) (w (val% «verify_tables» "nxt[0]@3"))) xs n))
    {zs1 : List E} (hz1 : ReadsAt rd (vtσ rd w args (.n (val% «verify_tables» "zeta1"))) zs1) (hz1l : n ≤ zs1.length)
    (hP : ReadsAt rd (w (val% «verify_tables» "zc_peq")) ((List.range (n + 1)).map (prefixProd 1
      (zcChis S0 (zTarget (vtσ rd w args) (w (val% «verify_tables» "nxt[0]@3"))) xs n) (zs1.take n)))) :
    (∀ s ∈ (vtPre.drop (pos% «verify_tables» "g_zc_n")).take 129,
      VSH (coreProgram.Rel rd) rd (vtσ rd w args) s) ∧ ZOut (vtσ rd w args) w S0 tr xs n := by
  have gA : GoodL rd w (vtσ rd w args) zA := vt_goodL hl _ zA zA_at
  have gC : GoodL rd w (vtσ rd w args) zC := vt_goodL hl _ zC zC_at
  simp only [zA, GoodL, GoodS, Good, fixNe, List.forall_mem_cons, Nat.reduceLT, and_true,
    and_false, ↓reduceIte] at gA
  simp only [zC, GoodL, GoodS, Good, fixNe, Nat.reduceLT, and_true, ↓reduceIte] at gC
  obtain ⟨
    gA0, gA1, gA2, gA3, gA4, gA5, gA6, gA7, gA8, gA9, gA10, gA11, gA12, gA13, gA14, gA15, gA16,
    gA17, gA18, gA19, gA20, gA21, gA22, gA23, gA24, gA25, gA26, gA27, gA28, gA29, gA30, gA31, gA32,
    gA33, gA34, gA35, gA36, gA37, gA38⟩ := gA
  obtain ⟨
    gC0, gC1, gC2, gC3, gC4, gC5, gC6, gC7, gC8, gC9, gC10, gC11, gC12, gC13, gC14, gC15, gC16,
    gC17, gC18, gC19, gC20, gC21, gC22, gC23, gC24, gC25, gC26, gC27, gC28, gC29, gC30, gC31, gC32,
    gC33, gC34, gC35, gC36, gC37, gC38, gC39, gC40⟩ := gC
  have h1 : (vtσ rd w args (.n (val% «verify_tables» "nxt[1]@3"))) = w (val% «verify_tables» "nxt[1]@3") := gA38.2.2.2.1
  have hG := vt_xiGrind hl hrc ht hwin hpow h1
  set σ := vtσ rd w args with hσ
  have vn : σ (.n (val% «verify_tables» "g_zc_n")) = gen ^ n := gA0.1.trans hwn
  -- n dominates every τ_t
  have hx : ∀ {t d : ℕ}, t < 6 → σ (.n d) = σ (.n (val% «verify_tables» "g_zc_n")) * (σ (.n ((val% «verify_tables» "kb[2]") + t)))⁻¹ →
      σ (.n d) = gen ^ (n - τ t) ∧ σ (.n ((val% «verify_tables» "kb[2]") + t)) ≠ 0 := fun {t d} ht hg ↦ by
    rw [hkb t ht] at hg ⊢
    exact ⟨by rw [hg, vn, ← pow_sub₀ _ gen_ne_zero (hτ t ht)], pow_ne_zero _ gen_ne_zero⟩
  obtain ⟨x0, n0⟩ := hx (t := 0) (by norm_num) gA2
  obtain ⟨x1, n1⟩ := hx (t := 1) (by norm_num) gA6
  obtain ⟨x2, n2⟩ := hx (t := 2) (by norm_num) gA11
  obtain ⟨x3, n3⟩ := hx (t := 3) (by norm_num) gA16
  obtain ⟨x4, n4⟩ := hx (t := 4) (by norm_num) gA21
  obtain ⟨x5, n5⟩ := hx (t := 5) (by norm_num) gA26
  have rc0 := z_rc (a := n - τ 0) (K := 32) (by omega) x0 (gA1.trans z_w32) gA3
    (hlow _ (by omega)) (hlow _ (by omega))
  have rc1 := z_rc (a := n - τ 1) (K := 32) (by omega) x1 (gA5.trans z_w32) gA7
    (hlow _ (by omega)) (hlow _ (by omega))
  have rc2 := z_rc (a := n - τ 2) (K := 32) (by omega) x2 (gA10.trans z_w32) gA12
    (hlow _ (by omega)) (hlow _ (by omega))
  have rc3 := z_rc (a := n - τ 3) (K := 32) (by omega) x3 (gA15.trans z_w32) gA17
    (hlow _ (by omega)) (hlow _ (by omega))
  have rc4 := z_rc (a := n - τ 4) (K := 32) (by omega) x4 (gA20.trans z_w32) gA22
    (hlow _ (by omega)) (hlow _ (by omega))
  have rc5 := z_rc (a := n - τ 5) (K := 32) (by omega) x5 (gA25.trans z_w32) gA27
    (hlow _ (by omega)) (hlow _ (by omega))
  have m0 := z_div (rd := rd) gA2 n0
  have m1 := z_div (rd := rd) gA6 n1
  have m2 := z_div (rd := rd) gA11 n2
  have m3 := z_div (rd := rd) gA16 n3
  have m4 := z_div (rd := rd) gA21 n4
  have m5 := z_div (rd := rd) gA26 n5
  -- n ≤ m
  have x7 : σ (.n (val% «verify_tables» "s53#1")) = gen ^ (m - n) := by
    rw [gA33, h9, vn, ← pow_sub₀ _ gen_ne_zero hnm]
  have rc7 := z_rc (a := m - n) (K := 32) (by omega) x7 (gA32.trans z_w32) gA34
    (hlow _ (by omega)) (hlow _ (by omega))
  have m7 := z_div (rd := rd) gA33 (by rw [vn]; exact pow_ne_zero _ gen_ne_zero)
  -- some τ_t is n
  have hz : σ (.n (val% «verify_tables» "zc_is_a_tau@6")) = 0 := by
    rw [gA29, gA24, gA19, gA14, gA9, gA4, gA8, gA13, gA18, gA23, gA28, vn, hkb 0 (by norm_num),
      hkb 1 (by norm_num), hkb 2 (by norm_num), hkb 3 (by norm_num), hkb 4 (by norm_num), hkb 5 (by norm_num)]
    obtain ⟨t, ht, hte⟩ := hτn
    interval_cases t <;> simp [hte, CharTwo.add_self_eq_zero]
  have a31 : (Atom.assertEq (.n (val% «verify_tables» "zc_is_a_tau@6")) (.n (val% «verify_tables» "s52#0"))).Holds rd σ := by
    show σ (.n (val% «verify_tables» "zc_is_a_tau@6")) + σ (.n (val% «verify_tables» "s52#0")) = 0
    rw [hz, gA30, word_zero, add_zero]
  -- the nonce and ξ's permutation
  obtain ⟨-, r35⟩ := z_read gA35 (by decide +kernel) hnc
  have hξ : σ (.n (val% «verify_tables» "nxt[0]@3")) = w (val% «verify_tables» "nxt[0]@3") := gA38.2.2.1
  have htok : σ (.n (val% «verify_tables» "nxt[2]@3")) = w (val% «verify_tables» "nxt[2]@3") := gA38.2.2.2.2.1
  -- ξ's powers and the target
  have p0 : σ (.n (val% «verify_tables» "zc_xi_pows[0]")) = 1 := gC0.trans word_one
  have p1 : σ (.n (val% «verify_tables» "zc_xi_pows[1]")) = w (val% «verify_tables» "nxt[0]@3") ^ 1 := by rw [gC1, p0, hξ, one_mul, pow_one]
  have p2 : σ (.n (val% «verify_tables» "zc_xi_pows[2]")) = w (val% «verify_tables» "nxt[0]@3") ^ 2 := by rw [gC2, p1, hξ, ← pow_succ]
  have p3 : σ (.n (val% «verify_tables» "zc_xi_pows[3]")) = w (val% «verify_tables» "nxt[0]@3") ^ 3 := by rw [gC3, p2, hξ, ← pow_succ]
  have p4 : σ (.n (val% «verify_tables» "zc_xi_pows[4]")) = w (val% «verify_tables» "nxt[0]@3") ^ 4 := by rw [gC4, p3, hξ, ← pow_succ]
  have p5 : σ (.n (val% «verify_tables» "zc_xi_pows[5]")) = w (val% «verify_tables» "nxt[0]@3") ^ 5 := by rw [gC5, p4, hξ, ← pow_succ]
  have p6 : σ (.n (val% «verify_tables» "zc_xi_pows[6]")) = w (val% «verify_tables» "nxt[0]@3") ^ 6 := by rw [gC6, p5, hξ, ← pow_succ]
  have p7 : σ (.n (val% «verify_tables» "zc_xi_pows[7]")) = w (val% «verify_tables» "nxt[0]@3") ^ 7 := by rw [gC7, p6, hξ, ← pow_succ]
  have p8 : σ (.n (val% «verify_tables» "zc_xi_pows[8]")) = w (val% «verify_tables» "nxt[0]@3") ^ 8 := by rw [gC8, p7, hξ, ← pow_succ]
  have p9 : σ (.n (val% «verify_tables» "zc_xi_pows[9]")) = w (val% «verify_tables» "nxt[0]@3") ^ 9 := by rw [gC9, p8, hξ, ← pow_succ]
  have p10 : σ (.n (val% «verify_tables» "zc_xi_pows[10]")) = w (val% «verify_tables» "nxt[0]@3") ^ 10 := by rw [gC10, p9, hξ, ← pow_succ]
  have p11 : σ (.n (val% «verify_tables» "zc_xi_pows[11]")) = w (val% «verify_tables» "nxt[0]@3") ^ 11 := by rw [gC11, p10, hξ, ← pow_succ]
  have p12 : σ (.n (val% «verify_tables» "zc_xi_pows[12]")) = w (val% «verify_tables» "nxt[0]@3") ^ 12 := by rw [gC12, p11, hξ, ← pow_succ]
  have p13 : σ (.n (val% «verify_tables» "zc_xi_pows[13]")) = w (val% «verify_tables» "nxt[0]@3") ^ 13 := by rw [gC13, p12, hξ, ← pow_succ]
  have vT : σ (.n (val% «verify_tables» "bus_target@3")) = zTarget σ (w (val% «verify_tables» "nxt[0]@3")) := by
    rw [gC18, gC16, gC14, gC15, gC17, p11, p12, p13, zTarget]
  -- the buffers
  have vR : σ (.n (val% «verify_tables» "zc_rounds")) = w (val% «verify_tables» "zc_rounds") := gC19
  have vCp : σ (.n (val% «verify_tables» "zc_cprod")) = w (val% «verify_tables» "zc_cprod") := gC20
  have vRk : σ (.n (val% «verify_tables» "zc_rk")) = w (val% «verify_tables» "zc_rk") := gC28
  have vPeq : σ (.n (val% «verify_tables» "zc_peq")) = w (val% «verify_tables» "zc_peq") := gC39
  have r0 := zcRoundsW_reads hR 0 (by omega)
  simp only [zcRecW, zcRec, Nat.mul_zero, pow_zero, mul_one] at r0
  have s27 : (Atom.load (.n (val% «verify_tables» "nxt[2]@3")) (.n (val% «verify_tables» "zc_rounds")) 0).Holds rd σ := by
    show LoadHolds rd (σ (.n (val% «verify_tables» "zc_rounds"))) 0 (σ (.n (val% «verify_tables» "nxt[2]@3")))
    rw [vR, htok, ← htr]; exact r0 0 (by simp)
  have v29 : σ (.n (val% «verify_tables» "s63#1")) = σ (.n (val% «verify_tables» "cursor@4")) * gen ^ 2 := by rw [gC23, gC22, z_w4]
  have s30 : (Atom.load (.n (val% «verify_tables» "s63#1")) (.n (val% «verify_tables» "zc_rounds")) 1).Holds rd σ := by
    show LoadHolds rd (σ (.n (val% «verify_tables» "zc_rounds"))) 1 (σ (.n (val% «verify_tables» "s63#1")))
    rw [vR, v29]; exact r0 1 (by simp)
  have s31 : (Atom.load (.n (val% «verify_tables» "bus_target@3")) (.n (val% «verify_tables» "zc_rounds")) 2).Holds rd σ := by
    show LoadHolds rd (σ (.n (val% «verify_tables» "zc_rounds"))) 2 (σ (.n (val% «verify_tables» "bus_target@3")))
    rw [vR, vT]; exact r0 2 (by simp)
  have s33 : (Atom.load (.n (val% «verify_tables» "s65#0")) (.n (val% «verify_tables» "zc_cprod")) 0).Holds rd σ := by
    show LoadHolds rd _ _ _
    rw [gC26, word_one, vCp]
    simpa [zcCprodW] using hC 0 (by simp [zcCprodW])
  -- the rounds
  have v36 : σ (.n (val% «verify_tables» "s67#1")) = 1 + gen ^ n := by rw [gC30, gC29, word_one, vn]
  have c38 : VSH (coreProgram.Rel rd) rd σ
      (.callIf (.n (val% «verify_tables» "s67#1")) fn_idx% «verify_tables_loop0» [.n (val% «verify_tables» "s67#2"), .n (val% «verify_tables» "g_zc_n"),
        .n (val% «verify_tables» "zc_rounds"), .n (val% «verify_tables» "tabs"), .n (val% «verify_tables» "zc_rk"), .n (val% «verify_tables» "zc_cprod")]) := by
    refine ⟨by rw [v36]; exact isInK_add (by simpa using gen_pow_isInK 0) (gen_pow_isInK n),
      fun hne => ?_⟩
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exact absurd (by rw [v36, pow_zero]; exact CharTwo.add_self_eq_zero 1) hne
      · exact h
    simp only [List.map_cons, List.map_nil]
    rw [gC31, word_one, vn, vR, vCp, vRk]
    exact l10_complete hn0 (zc_l10B hf hR hC hrk hxs hxl)
  -- the last record
  have vL : σ (.n (val% «verify_tables» "zc_last")) = w (val% «verify_tables» "zc_rounds") * gen ^ (3 * n) := by
    rw [gC35, gC34, gC33, vn, vR]; ring
  have rn := zcRoundsW_reads hR n le_rfl
  rw [zcRecW, ← vL] at rn
  obtain ⟨e42, r42⟩ := z_read gC36 (by decide +kernel) (rn 0 (by simp))
  obtain ⟨e43, r43⟩ := z_read gC37 (by decide +kernel) (rn 1 (by simp))
  obtain ⟨e44, r44⟩ := z_read gC38 (by decide +kernel) (rn 2 (by simp))
  -- the equality prefix
  have c46 : VSH (coreProgram.Rel rd) rd σ
      (.call fn_idx% «eq_prefix_chain_rev» [.n (val% «verify_tables» "zc_peq"), .n (val% «verify_tables» "chi"), .n (val% «verify_tables» "zc_rk"), .n (val% «verify_tables» "zeta1"),
        .n (val% «verify_tables» "g_zc_n")] []) := by
    show coreProgram.Rel rd _ _ _
    simp only [List.map_cons, List.map_nil]
    rw [vn, vPeq, vRk]
    refine (eq_prefix_chain_rev_holds rd _ _).mpr ⟨rfl, z_rcd (by omega) (hlow _ (by omega))
      (hlow _ (by omega)), n, by omega, rfl, zc_chiRev hrk hchi, zcChis S0 _ xs n, zs1.take n,
      by simp [zcChis, zcRkW],
      by simp; omega, hchi, fun k hk => by rw [List.getElem_take]; exact hz1 _ _, fun j hj => ?_⟩
    have := hP j (by simp; omega)
    simpa using this
  -- the slices
  have hA : ∀ s ∈ (vtPre.drop (pos% «verify_tables» "g_zc_n")).take 39,
      VSH (coreProgram.Rel rd) rd σ s := by
    refine vt_blockR hl _ 39 zARest zA_rest fun s hs _ ↦ ?_
    simp only [zARest, List.mem_cons, List.not_mem_nil, or_false] at hs
    obtain
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl := hs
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
    · exact a31
    · exact m7
    · exact rc7
    · exact r35
    · exact ⟨gA38.1, gA38.2.1, Or.inl hf⟩
  have hCC : ∀ s ∈ (vtPre.drop (pos% «verify_tables» "zc_xi_pows[0]")).take 41,
      VSH (coreProgram.Rel rd) rd σ s := by
    refine vt_blockR hl _ 41 zCRest zC_rest fun s hs _ ↦ ?_
    simp only [zCRest, List.mem_cons, List.not_mem_nil, or_false] at hs
    obtain
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hs
    · exact s27
    · exact s30
    · exact s31
    · exact s33
    · exact c38
    · exact r42
    · exact r43
    · exact r44
    · exact c46
  refine ⟨forall_slice_join (l1 := 88) (l2 := 41) (forall_slice_join (l1 := 39) (l2 := 49) hA hG)
    hCC, vn, hξ, htok, vT, vR, vCp, vRk, vPeq, ?_, ?_, ?_⟩
  · exact e42
  · exact e43
  · exact e44

end
end LeanVM.Guest.B1.Tables
