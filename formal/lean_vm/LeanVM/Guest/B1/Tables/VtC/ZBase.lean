/-
  LeanVM.Guest.B1.Tables.VtC.ZBase

  The table sumcheck's honest rounds (from the transcript words, the capacity and the target), the
  buffers they fill, and `verify_tables`' statements `g_zc_n ..< x@9` and `rate[6]@45 ..< ret`.
-/

module

public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.B1.Common.Find
public import LeanVM.Guest.B1.Tables.Vt.Loop10
public import LeanVM.Guest.B1.Tables.Vt.Base
public import LeanVM.Guest.B1.Bits.GrindT
import LeanVM.Guest.B1.Sumcheck.Run
import LeanVM.Guest.B1.Common.Run
import LeanVM.Guest.Vc
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# `verify_tables_loop0`, completely

`l10_complete`: when every iteration `j < n` has its facts (`L10B`: the round on the record
`rounds·g^(7j)` with the tables `tabs`, the next record's cursor and claim, the challenge in `rk`, the running product
in `cprod`), `verify_tables_loop0` holds from `1` below `g^n`. An iteration's body, its round
inlined, holds at any depth reaching the next iteration (`l10_body`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-- **An iteration of `verify_tables_loop0`**, at a depth reaching the next iteration. -/
theorem l10_body {rd : Reader} {N rounds tabs rkb cprod x : E} (e : ℕ)
    {cur claim ncur nclaim rk cp : E}
    (l5 : LoadHolds rd (rounds * x ^ 7) 5 cur) (l6 : LoadHolds rd (rounds * x ^ 7) 6 claim)
    (hm : MeaningSumcheckRound4 rd [rounds * x ^ 7, cur, claim, tabs] [ncur, nclaim, rk])
    (l12 : LoadHolds rd (rounds * x ^ 7) 12 ncur) (l13 : LoadHolds rd (rounds * x ^ 7) 13 nclaim)
    (lrk : LoadHolds rd (rkb * x) 0 rk)
    (lc0 : LoadHolds rd (cprod * x) 0 cp) (lc1 : LoadHolds rd (cprod * x) 1 (cp * rk))
    (hK : IsInK (x * gen + N)) (hnext : x * gen + N ≠ 0 →
      coreProgram.relN rd e fn_idx% «verify_tables_loop0» (x * gen :: [N, rounds, tabs, rkb, cprod]) []) :
    coreProgram.relN rd (e + 1) fn_idx% «verify_tables_loop0» (x :: [N, rounds, tabs, rkb, cprod]) [] := by
  simp only [MeaningSumcheckRound4, exists_and_left, exists_capAt] at hm
  simp only [capAt5, ReadsAt, round4_sponge, Fs.squeeze, capOf, perm_eq_cells, pendCells,
    List.flatMap_cons, List.flatMap_nil, List.replicate, scalarCells_eq, word_dsObserve,
    Keccak.challengeOf_cells, loadHolds_mul_gen_pow, List.length_cons, List.length_nil,
    Nat.forall_lt_succ_left', Nat.not_lt_zero, IsEmpty.forall_iff, implies_true,
    List.getElem_cons_zero, List.getElem_cons_succ, and_true, Nat.zero_add, Nat.mul_one,
    Nat.add_zero, List.cons_append, List.nil_append, exists_and_left, and_assoc,
    ← round4_eval, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Nat.reduceLeDiff,
    List.cons.injEq] at hm
  obtain ⟨a0, m0, a1, m1, a2, m2, a3, m3, a4, m4, c0, r0, c2, r2, c3, r3, n7, n8, n9, n10, n11,
    rfl, rfl, rfl⟩ := hm
  rw [B1.relN_succ_iff_fnSem (coreProgram_find?_at (j := idx% «verify_tables_loop0») rfl)]
  vc [B1.word_gen, keccakF_cells, word_zero, word_one, word_eight]
  simp only [show x * x * x * (x * x * x) * x = x ^ 7 by ring]
  exact ⟨cur, l5, claim, l6, a0, m0, a1, m1, a2, m2, a3, m3, a4, m4, c0, r0, c2, r2, c3, r3, n7, n8,
    n9, n10, n11, lrk, l12, l13, cp, lc0, lc1, hK, hnext, trivial⟩

/-- **`verify_tables_loop0`, completely**: every iteration's facts give the loop from `1` below
`g^n`. -/
theorem l10_complete {rd : Reader} {rounds tabs rkb cprod : E} {n : ℕ} (hn0 : 0 < n)
    (hB : ∀ j < n, L10B rd rounds tabs rkb cprod (gen ^ j)) :
    coreProgram.Rel rd fn_idx% «verify_tables_loop0» [1, gen ^ n, rounds, tabs, rkb, cprod] [] := by
  have hK : ∀ j, IsInK (gen ^ j * gen + gen ^ n) := fun j =>
    isInK_add (isInK_mul (gen_pow_isInK j) (by simpa using gen_pow_isInK 1)) (gen_pow_isInK _)
  have key : ∀ t k, k + 1 + t = n → coreProgram.relN rd (t + 1) fn_idx% «verify_tables_loop0»
      (gen ^ k :: [gen ^ n, rounds, tabs, rkb, cprod]) [] := by
    intro t
    induction t with
    | zero =>
      intro k hk
      obtain ⟨c1, c2, c3, c4, c5, l5, l6, hm, l12, l13, lrk, cp, lc0, lc1⟩ := hB k (by omega)
      refine l10_body 0 l5 l6 hm l12 l13 lrk lc0 lc1 (hK k) fun h0 => ?_
      exact absurd ((gen_pow_add_eq_zero_iff k).mpr (by rw [show k + 1 = n by omega])) h0
    | succ t ih =>
      intro k hk
      obtain ⟨c1, c2, c3, c4, c5, l5, l6, hm, l12, l13, lrk, cp, lc0, lc1⟩ := hB k (by omega)
      refine l10_body (t + 1) l5 l6 hm l12 l13 lrk lc0 lc1 (hK k) fun _ => ?_
      rw [gen_pow_mul_gen]
      exact ih (k + 1) (by omega)
  have := key (n - 1) 0 (by omega)
  rw [pow_zero] at this
  exact ⟨_, this⟩

end
end LeanVM.Guest.B1.Tables

/-!
# The table sumcheck, honestly

`zcRec cap0 cl0 xs j`: the capacity and the claim before round `j` of the plain degree-4
sumcheck from the capacity `cap0` and the claim `cl0`, round `j` reading the words
`xs[3j], xs[3j+1], xs[3j+2]` (`c0, c2, c3`); `zcCh`: round `j`'s challenge. The buffers:
`zcRoundsW` (record `j ≤ n`: the capacity, the cursor `cur0·g^(3j)`, the claim), `zcCprodW`
(the challenges' running products), `zcRkW` (the challenges, as `zc_rk` holds them), `zcChis` (the
challenges, last first, as `chi` holds them).

`zc_run`: the rounds are the specification's `sumcheck cl0 4 (replicate n none)`.
`zc_l10B`: on a memory holding the buffers and the words, every iteration of `verify_tables_loop0`
has its facts; `zc_chiRev`: `chi` is `zc_rk` reversed, as `eq_prefix_chain_rev` writes it.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The statements -/

/-- `verify_tables`' statements `g_zc_n ..< wins[0]`: the round count's checks, the grind's nonce
and its permutation. -/
noncomputable def zBlkA : List Stmt := [
    .atom (.hint (.witness "zc_tau_max" (.stack [.n (val% «verify_tables» "g_zc_n")]))),
    .atom (.const (.n (val% «verify_tables» "s57.u0.s1#0")) (word 4294967296 0)),
    .atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s57.u0.s1#1")) (.n (val% «verify_tables» "kb[2]"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s57.u0.s1#1")) (.n (val% «verify_tables» "s57.u0.s1#2")) (.n (val% «verify_tables» "s57.u0.s1#3")) (.n (val% «verify_tables» "s57.u0.s1#4")) (.n (val% «verify_tables» "s57.u0.s1#0"))),
    .atom (.add (.n (val% «verify_tables» "zc_is_a_tau@1")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "kb[2]"))),
    .atom (.const (.n (val% «verify_tables» "s57.u1.s1#0")) (word 4294967296 0)),
    .atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s57.u1.s1#1")) (.n (val% «verify_tables» "kb[3]"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s57.u1.s1#1")) (.n (val% «verify_tables» "s57.u1.s1#2")) (.n (val% «verify_tables» "s57.u1.s1#3")) (.n (val% «verify_tables» "s57.u1.s1#4")) (.n (val% «verify_tables» "s57.u1.s1#0"))),
    .atom (.add (.n (val% «verify_tables» "zc_is_a_tau@2~0")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "kb[3]"))),
    .atom (.mul (.n (val% «verify_tables» "zc_is_a_tau@2")) (.n (val% «verify_tables» "zc_is_a_tau@1")) (.n (val% «verify_tables» "zc_is_a_tau@2~0"))),
    .atom (.const (.n (val% «verify_tables» "s57.u2.s1#0")) (word 4294967296 0)),
    .atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s57.u2.s1#1")) (.n (val% «verify_tables» "kb[4]"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s57.u2.s1#1")) (.n (val% «verify_tables» "s57.u2.s1#2")) (.n (val% «verify_tables» "s57.u2.s1#3")) (.n (val% «verify_tables» "s57.u2.s1#4")) (.n (val% «verify_tables» "s57.u2.s1#0"))),
    .atom (.add (.n (val% «verify_tables» "zc_is_a_tau@3~0")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "kb[4]"))),
    .atom (.mul (.n (val% «verify_tables» "zc_is_a_tau@3")) (.n (val% «verify_tables» "zc_is_a_tau@2")) (.n (val% «verify_tables» "zc_is_a_tau@3~0"))),
    .atom (.const (.n (val% «verify_tables» "s57.u3.s1#0")) (word 4294967296 0)),
    .atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s57.u3.s1#1")) (.n (val% «verify_tables» "kb[5]"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s57.u3.s1#1")) (.n (val% «verify_tables» "s57.u3.s1#2")) (.n (val% «verify_tables» "s57.u3.s1#3")) (.n (val% «verify_tables» "s57.u3.s1#4")) (.n (val% «verify_tables» "s57.u3.s1#0"))),
    .atom (.add (.n (val% «verify_tables» "zc_is_a_tau@4~0")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "kb[5]"))),
    .atom (.mul (.n (val% «verify_tables» "zc_is_a_tau@4")) (.n (val% «verify_tables» "zc_is_a_tau@3")) (.n (val% «verify_tables» "zc_is_a_tau@4~0"))),
    .atom (.const (.n (val% «verify_tables» "s57.u4.s1#0")) (word 4294967296 0)),
    .atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s57.u4.s1#1")) (.n (val% «verify_tables» "kb[6]"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s57.u4.s1#1")) (.n (val% «verify_tables» "s57.u4.s1#2")) (.n (val% «verify_tables» "s57.u4.s1#3")) (.n (val% «verify_tables» "s57.u4.s1#4")) (.n (val% «verify_tables» "s57.u4.s1#0"))),
    .atom (.add (.n (val% «verify_tables» "zc_is_a_tau@5~0")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "kb[6]"))),
    .atom (.mul (.n (val% «verify_tables» "zc_is_a_tau@5")) (.n (val% «verify_tables» "zc_is_a_tau@4")) (.n (val% «verify_tables» "zc_is_a_tau@5~0"))),
    .atom (.const (.n (val% «verify_tables» "s57.u5.s1#0")) (word 4294967296 0)),
    .atom (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s57.u5.s1#1")) (.n (val% «verify_tables» "kb[7]"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s57.u5.s1#1")) (.n (val% «verify_tables» "s57.u5.s1#2")) (.n (val% «verify_tables» "s57.u5.s1#3")) (.n (val% «verify_tables» "s57.u5.s1#4")) (.n (val% «verify_tables» "s57.u5.s1#0"))),
    .atom (.add (.n (val% «verify_tables» "zc_is_a_tau@6~0")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "kb[7]"))),
    .atom (.mul (.n (val% «verify_tables» "zc_is_a_tau@6")) (.n (val% «verify_tables» "zc_is_a_tau@5")) (.n (val% «verify_tables» "zc_is_a_tau@6~0"))),
    .atom (.const (.n (val% «verify_tables» "s58#0")) (word 0 0)),
    .atom (.assertEq (.n (val% «verify_tables» "zc_is_a_tau@6")) (.n (val% «verify_tables» "s58#0"))),
    .atom (.const (.n (val% «verify_tables» "s59#0")) (word 4294967296 0)),
    .atom (.mul (.n (val% «verify_tables» "g_bus_mu")) (.n (val% «verify_tables» "s59#1")) (.n (val% «verify_tables» "g_zc_n"))),
    .atom (.rangeCheck (.n (val% «verify_tables» "s59#1")) (.n (val% «verify_tables» "s59#2")) (.n (val% «verify_tables» "s59#3")) (.n (val% «verify_tables» "s59#4")) (.n (val% «verify_tables» "s59#0"))),
    .atom (.load (.n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.e.s0.e.s0#0")) (.n (val% «verify_tables» "cursor@4")) 1),
    .atom (.copy (.n (val% «verify_tables» "rate[2]@3")) (.n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.e.s0.e.s0#0"))),
    .atom (.const (.n (val% «verify_tables» "rate[3]@3")) (word 0 4)),
    .atom (.const (.n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s3.t.s0#0")) (word 1 0)),
    .atom (.const (.n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s3.t.s0#0[1]")) (word 0 0)),
    .atom (.const (.n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s3.t.s0#0[2]")) (word 0 0)),
    .atom (.const (.n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s3.t.s0#0[3]")) (word 0 0)),
    .atom (.const (.n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s3.t.s0#0[4]")) (word 0 0)),
    .atom (.keccak [.n (val% «verify_tables» "rate[0]@3"), .n (val% «verify_tables» "rate[1]@3"), .n (val% «verify_tables» "rate[2]@3"), .n (val% «verify_tables» "rate[3]@3"), .n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s3.t.s0#0[1]"), .n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s3.t.s0#0[2]"), .n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s3.t.s0#0[3]"), .n (val% «verify_tables» "s60.i0:fs_grind_squeeze.s0.e.s0.e.s0.i1:fs_absorb_nonce.s1.i0:fs_perm.s3.t.s0#0[4]"), .n (val% «verify_tables» "sp[0]@2"), .n (val% «verify_tables» "sp[1]@2"), .n (val% «verify_tables» "sp[2]@2"), .n (val% «verify_tables» "sp[3]@2"), .n (val% «verify_tables» "sp[4]@2")] [.n (val% «verify_tables» "nxt[0]@3"), .n (val% «verify_tables» "nxt[1]@3"), .n (val% «verify_tables» "nxt[2]@3"), .n (val% «verify_tables» "nxt[3]@3"), .n (val% «verify_tables» "nxt[4]@3"), .n (val% «verify_tables» "nxt[5]@3"), .n (val% «verify_tables» "nxt[6]@3"), .n (val% «verify_tables» "nxt[7]@3"), .n (val% «verify_tables» "nxt[8]@3"), .n (val% «verify_tables» "nxt[9]@3"), .n (val% «verify_tables» "nxt[10]@3"), .n (val% «verify_tables» "nxt[11]@3"), .n (val% «verify_tables» "nxt[12]@3")] false false)]

/-- The grind's `grind_check`, inlined on the permutation's cell `1`. -/
noncomputable def zGc : List Stmt :=
  gcInlineT 2 (val% «verify_tables» "wins[0]") (.n (val% «verify_tables» "nxt[1]@3")) (.n (val% «verify_tables» "tabs"))

/-- `verify_tables`' statements `zc_xi_pows[0] ..< x@9`: the batching challenge's powers, the
target, the rounds and the equality prefix. -/
noncomputable def zBlkC : List Stmt := [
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
    .atom (.mul (.n (val% «verify_tables» "zc_xi_pows[14]")) (.n (val% «verify_tables» "zc_xi_pows[13]")) (.n (val% «verify_tables» "nxt[0]@3"))),
    .atom (.mul (.n (val% «verify_tables» "zc_xi_pows[15]")) (.n (val% «verify_tables» "zc_xi_pows[14]")) (.n (val% «verify_tables» "nxt[0]@3"))),
    .atom (.mul (.n (val% «verify_tables» "zc_xi_pows[16]")) (.n (val% «verify_tables» "zc_xi_pows[15]")) (.n (val% «verify_tables» "nxt[0]@3"))),
    .atom (.mul (.n (val% «verify_tables» "zc_xi_pows[17]")) (.n (val% «verify_tables» "zc_xi_pows[16]")) (.n (val% «verify_tables» "nxt[0]@3"))),
    .atom (.mul (.n (val% «verify_tables» "bus_target@1")) (.n (val% «verify_tables» "zc_xi_pows[15]")) (.n (val% «verify_tables» "bus_table_total[0]"))),
    .atom (.mul (.n (val% «verify_tables» "bus_target@2~0")) (.n (val% «verify_tables» "zc_xi_pows[16]")) (.n (val% «verify_tables» "bus_table_total[1]"))),
    .atom (.add (.n (val% «verify_tables» "bus_target@2")) (.n (val% «verify_tables» "bus_target@1")) (.n (val% «verify_tables» "bus_target@2~0"))),
    .atom (.mul (.n (val% «verify_tables» "bus_target@3~0")) (.n (val% «verify_tables» "zc_xi_pows[17]")) (.n (val% «verify_tables» "bus_table_total[2]"))),
    .atom (.add (.n (val% «verify_tables» "bus_target@3")) (.n (val% «verify_tables» "bus_target@2")) (.n (val% «verify_tables» "bus_target@3~0"))),
    .atom (.hint (.alloc (.n (val% «verify_tables» "zc_rounds")) 245)),
    .atom (.hint (.alloc (.n (val% «verify_tables» "zc_cprod")) 35)),
    .atom (.load (.n (val% «verify_tables» "nxt[8]@3")) (.n (val% «verify_tables» "zc_rounds")) 0),
    .atom (.load (.n (val% «verify_tables» "nxt[9]@3")) (.n (val% «verify_tables» "zc_rounds")) 1),
    .atom (.load (.n (val% «verify_tables» "nxt[10]@3")) (.n (val% «verify_tables» "zc_rounds")) 2),
    .atom (.load (.n (val% «verify_tables» "nxt[11]@3")) (.n (val% «verify_tables» "zc_rounds")) 3),
    .atom (.load (.n (val% «verify_tables» "nxt[12]@3")) (.n (val% «verify_tables» "zc_rounds")) 4),
    .atom (.const (.n (val% «verify_tables» "s69#0")) (word 4 0)),
    .atom (.mul (.n (val% «verify_tables» "s69#1")) (.n (val% «verify_tables» "cursor@4")) (.n (val% «verify_tables» "s69#0"))),
    .atom (.load (.n (val% «verify_tables» "s69#1")) (.n (val% «verify_tables» "zc_rounds")) 5),
    .atom (.load (.n (val% «verify_tables» "bus_target@3")) (.n (val% «verify_tables» "zc_rounds")) 6),
    .atom (.const (.n (val% «verify_tables» "s71#0")) (word 1 0)),
    .atom (.load (.n (val% «verify_tables» "s71#0")) (.n (val% «verify_tables» "zc_cprod")) 0),
    .atom (.hint (.alloc (.n (val% «verify_tables» "zc_rk")) 34)),
    .atom (.const (.n (val% «verify_tables» "s73#0")) (word 1 0)),
    .atom (.add (.n (val% «verify_tables» "s73#1")) (.n (val% «verify_tables» "s73#0")) (.n (val% «verify_tables» "g_zc_n"))),
    .atom (.const (.n (val% «verify_tables» "s73#2")) (word 1 0)),
    .callIf (.n (val% «verify_tables» "s73#1")) fn_idx% «verify_tables_loop0» [.n (val% «verify_tables» "s73#2"), .n (val% «verify_tables» "g_zc_n"), .n (val% «verify_tables» "zc_rounds"), .n (val% «verify_tables» "tabs"), .n (val% «verify_tables» "zc_rk"), .n (val% «verify_tables» "zc_cprod")],
    .atom (.mul (.n (val% «verify_tables» "zc_last~0")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "g_zc_n"))),
    .atom (.mul (.n (val% «verify_tables» "zc_last~1")) (.n (val% «verify_tables» "zc_last~0")) (.n (val% «verify_tables» "g_zc_n"))),
    .atom (.mul (.n (val% «verify_tables» "zc_last~2")) (.n (val% «verify_tables» "zc_last~1")) (.n (val% «verify_tables» "zc_last~1"))),
    .atom (.mul (.n (val% «verify_tables» "zc_last~3")) (.n (val% «verify_tables» "zc_last~2")) (.n (val% «verify_tables» "g_zc_n"))),
    .atom (.mul (.n (val% «verify_tables» "zc_last")) (.n (val% «verify_tables» "zc_rounds")) (.n (val% «verify_tables» "zc_last~3"))),
    .atom (.load (.n (val% «verify_tables» "fs_load.sp[0]")) (.n (val% «verify_tables» "zc_last")) 0),
    .atom (.load (.n (val% «verify_tables» "fs_load.sp[1]")) (.n (val% «verify_tables» "zc_last")) 1),
    .atom (.load (.n (val% «verify_tables» "fs_load.sp[2]")) (.n (val% «verify_tables» "zc_last")) 2),
    .atom (.load (.n (val% «verify_tables» "fs_load.sp[3]")) (.n (val% «verify_tables» "zc_last")) 3),
    .atom (.load (.n (val% «verify_tables» "fs_load.sp[4]")) (.n (val% «verify_tables» "zc_last")) 4),
    .atom (.load (.n (val% «verify_tables» "cursor@5")) (.n (val% «verify_tables» "zc_last")) 5),
    .atom (.load (.n (val% «verify_tables» "claim")) (.n (val% «verify_tables» "zc_last")) 6),
    .atom (.hint (.alloc (.n (val% «verify_tables» "zc_peq")) 35)),
    .call fn_idx% «eq_prefix_chain_rev» [.n (val% «verify_tables» "zc_peq"), .n (val% «verify_tables» "chi"), .n (val% «verify_tables» "zc_rk"), .n (val% «verify_tables» "zeta1"), .n (val% «verify_tables» "g_zc_n")] []]

/-- `verify_tables`' statements `g_zc_n ..< x@9`. -/
noncomputable def zBlk : List Stmt := zBlkA ++ zGc ++ zBlkC

/-- `verify_tables`' statements `rate[6]@45 ..< ret`. -/
noncomputable def zTail : List Stmt := [
    .atom (.const (.n (val% «verify_tables» "rate[6]@45")) (word 0 0)),
    .atom (.const (.n (val% «verify_tables» "rate[7]@45")) (word 0 0)),
    .atom (.keccak [.n (val% «verify_tables» "rate[0]@46"), .n (val% «verify_tables» "rate[1]@46"), .n (val% «verify_tables» "rate[2]@46"), .n (val% «verify_tables» "rate[3]@46"), .n (val% «verify_tables» "rate[4]@45"), .n (val% «verify_tables» "rate[5]@45"), .n (val% «verify_tables» "rate[6]@45"), .n (val% «verify_tables» "rate[7]@45"), .n (val% «verify_tables» "nxt[8]@45"), .n (val% «verify_tables» "nxt[9]@45"), .n (val% «verify_tables» "nxt[10]@45"), .n (val% «verify_tables» "nxt[11]@45"), .n (val% «verify_tables» "nxt[12]@45")] [.n (val% «verify_tables» "nxt[0]@46"), .n (val% «verify_tables» "nxt[1]@46"), .n (val% «verify_tables» "nxt[2]@46"), .n (val% «verify_tables» "nxt[3]@46"), .n (val% «verify_tables» "nxt[4]@46"), .n (val% «verify_tables» "nxt[5]@46"), .n (val% «verify_tables» "nxt[6]@46"), .n (val% «verify_tables» "nxt[7]@46"), .n (val% «verify_tables» "nxt[8]@46"), .n (val% «verify_tables» "nxt[9]@46"), .n (val% «verify_tables» "nxt[10]@46"), .n (val% «verify_tables» "nxt[11]@46"), .n (val% «verify_tables» "nxt[12]@46")] false false),
    .atom (.hint (.limbs (.n (val% «verify_tables» "pi_0")) [.n (val% «verify_tables» "lo[0]@1")])),
    .atom (.add (.n (val% «verify_tables» "hi@1~0")) (.n (val% «verify_tables» "pi_0")) (.n (val% «verify_tables» "lo[0]@1"))),
    .atom (.const (.n (val% «verify_tables» "hi@1~1")) (word 2 1)),
    .atom (.mul (.n (val% «verify_tables» "hi@1")) (.n (val% «verify_tables» "hi@1~0")) (.n (val% «verify_tables» "hi@1~1"))),
    .atom (.assertInK (.n (val% «verify_tables» "lo[0]@1")) (.n (val% «verify_tables» "hi@1"))),
    .atom (.hint (.limbs (.n (val% «verify_tables» "pi_1")) [.n (val% «verify_tables» "lo[0]@2")])),
    .atom (.add (.n (val% «verify_tables» "hi@2~0")) (.n (val% «verify_tables» "pi_1")) (.n (val% «verify_tables» "lo[0]@2"))),
    .atom (.const (.n (val% «verify_tables» "hi@2~1")) (word 2 1)),
    .atom (.mul (.n (val% «verify_tables» "hi@2")) (.n (val% «verify_tables» "hi@2~0")) (.n (val% «verify_tables» "hi@2~1"))),
    .atom (.assertInK (.n (val% «verify_tables» "lo[0]@2")) (.n (val% «verify_tables» "hi@2"))),
    .atom (.add (.n (val% «verify_tables» "s88#0")) (.n (val% «verify_tables» "lo[0]@1")) (.n (val% «verify_tables» "lo[0]@2"))),
    .atom (.mul (.n (val% «verify_tables» "s88#1")) (.n (val% «verify_tables» "nxt[0]@46")) (.n (val% «verify_tables» "s88#0"))),
    .atom (.add (.n (val% «verify_tables» "s88#2")) (.n (val% «verify_tables» "lo[0]@1")) (.n (val% «verify_tables» "s88#1"))),
    .atom (.load (.n (val% «verify_tables» "s88#2")) (.n (val% «verify_tables» "claim_pool")) 175),
    .atom (.add (.n (val% «verify_tables» "s90#0")) (.n (val% «verify_tables» "hi@1")) (.n (val% «verify_tables» "hi@2"))),
    .atom (.mul (.n (val% «verify_tables» "s90#1")) (.n (val% «verify_tables» "nxt[0]@46")) (.n (val% «verify_tables» "s90#0"))),
    .atom (.add (.n (val% «verify_tables» "s90#2")) (.n (val% «verify_tables» "hi@1")) (.n (val% «verify_tables» "s90#1"))),
    .atom (.load (.n (val% «verify_tables» "s90#2")) (.n (val% «verify_tables» "claim_pool")) 176),
    .atom (.copy (.n (val% «verify_tables» "s92#0")) (.n (val% «verify_tables» "nxt[8]@46"))),
    .atom (.copy (.n (val% «verify_tables» "s92#0[1]")) (.n (val% «verify_tables» "nxt[9]@46"))),
    .atom (.copy (.n (val% «verify_tables» "s92#0[2]")) (.n (val% «verify_tables» "nxt[10]@46"))),
    .atom (.copy (.n (val% «verify_tables» "s92#0[3]")) (.n (val% «verify_tables» "nxt[11]@46"))),
    .atom (.copy (.n (val% «verify_tables» "s92#0[4]")) (.n (val% «verify_tables» "nxt[12]@46"))),
    .atom (.const (.n (val% «verify_tables» "s92#1")) (word 2858730232217600 0)),
    .atom (.mul (.n (val% «verify_tables» "s92#2")) (.n (val% «verify_tables» "cursor@5")) (.n (val% «verify_tables» "s92#1"))),
    .atom (.copy (.n (val% «verify_tables» "s92#0[5]")) (.n (val% «verify_tables» "s92#2"))),
    .atom (.copy (.n (val% «verify_tables» "s92#0[6]")) (.n (val% «verify_tables» "g_zc_n"))),
    .atom (.copy (.n (val% «verify_tables» "s92#0[7]")) (.n (val% «verify_tables» "x@8"))),
    .atom (.copy (.n (val% «verify_tables» "s92#0[8]")) (.n (val% «verify_tables» "nxt[0]@46"))),
    .atom (.copy (.n (val% «verify_tables» "s92#0[9]")) (.n (val% «verify_tables» "cursor@5")))]

theorem zBlkA_at : stmtsEqb zBlkA ((vtPre.drop (pos% «verify_tables» "g_zc_n")).take zBlkA.length) = true := by
  simp only [vtPre_drop]; decide +kernel

theorem zGc_at : stmtsEqb zGc ((vtPre.drop (pos% «verify_tables» "wins[0]")).take zGc.length) = true := by
  simp only [vtPre_drop]; decide +kernel

theorem zBlkC_at : stmtsEqb zBlkC ((vtPre.drop (pos% «verify_tables» "zc_xi_pows[0]")).take zBlkC.length) =
    true := by
  simp only [vtPre_drop]; decide +kernel

theorem zBlk_at : stmtsEqb zBlk ((vtPre.drop (pos% «verify_tables» "g_zc_n")).take zBlk.length) = true := by
  simp only [vtPre_drop]; decide +kernel

theorem zTail_at : stmtsEqb zTail ((vtPre.drop (pos% «verify_tables» "rate[6]@45")).take zTail.length) = true := by
  simp only [vtPre_drop]; decide +kernel

/-! ## The honest rounds -/

/-- The capacity and the claim before round `j`. -/
def zcRec (cap0 : List E) (cl0 : E) (xs : List E) : ℕ → List E × E
  | 0 => (cap0, cl0)
  | j + 1 =>
    let r := zcRec cap0 cl0 xs j
    let c0 := xs.getD (3 * j) 0
    let c2 := xs.getD (3 * j + 1) 0
    let c3 := xs.getD (3 * j + 2) 0
    let s := ((⟨r.1, []⟩ : Fs).absorbAll [c0, c2, c3] dsObserve).squeeze
    (s.2.cap, polyEval [c0, r.2 + sumE [c2, c3], c2, c3] s.1)

/-- Round `j`'s challenge. -/
def zcCh (cap0 : List E) (cl0 : E) (xs : List E) (j : ℕ) : E :=
  ((⟨(zcRec cap0 cl0 xs j).1, []⟩ : Fs).absorbAll
    [xs.getD (3 * j) 0, xs.getD (3 * j + 1) 0, xs.getD (3 * j + 2) 0] dsObserve).squeeze.1

/-- Record `j`: the capacity, the cursor, the claim. -/
def zcRecW (cap0 : List E) (cl0 cur0 : E) (xs : List E) (j : ℕ) : List E :=
  (zcRec cap0 cl0 xs j).1 ++ [cur0 * gen ^ (3 * j), (zcRec cap0 cl0 xs j).2]

/-- The records `0 ..= n` (`zc_rounds`). -/
def zcRoundsW (cap0 : List E) (cl0 cur0 : E) (xs : List E) (n : ℕ) : List E :=
  (List.range (n + 1)).flatMap (zcRecW cap0 cl0 cur0 xs)

/-- The challenges' running products (`zc_cprod`). -/
def zcCprodW (cap0 : List E) (cl0 : E) (xs : List E) (n : ℕ) : List E :=
  (List.range (n + 1)).map fun j ↦ ((List.range j).map (zcCh cap0 cl0 xs)).prod

/-- The challenges, in round order (`zc_rk`). -/
def zcRkW (cap0 : List E) (cl0 : E) (xs : List E) (n : ℕ) : List E :=
  (List.range n).map (zcCh cap0 cl0 xs)

/-- The challenges, last first (`chi`). -/
def zcChis (cap0 : List E) (cl0 : E) (xs : List E) (n : ℕ) : List E :=
  (zcRkW cap0 cl0 xs n).reverse

theorem zcRec_len {cap0 : List E} {cl0 : E} {xs : List E} (h : cap0.length = 5) :
    ∀ j, (zcRec cap0 cl0 xs j).1.length = 5
  | 0 => h
  | _ + 1 => rfl

theorem zcRecW_len {cap0 : List E} {cl0 cur0 : E} {xs : List E} (h : cap0.length = 5) (j : ℕ) :
    (zcRecW cap0 cl0 cur0 xs j).length = 7 := by
  simp [zcRecW, zcRec_len h]

theorem zcRoundsW_len {cap0 : List E} {cl0 cur0 : E} {xs : List E} (h : cap0.length = 5) :
    ∀ n, (zcRoundsW cap0 cl0 cur0 xs n).length = 7 * (n + 1)
  | 0 => by simp [zcRoundsW, zcRecW_len h]
  | n + 1 => by
    rw [zcRoundsW, List.range_succ, List.flatMap_append, List.length_append, ← zcRoundsW,
      zcRoundsW_len h n]
    simp [zcRecW_len h]; ring

/-- **The records**, one by one. -/
theorem zcRoundsW_reads {rd : Reader} {R : E} {cap0 : List E} {cl0 cur0 : E} {xs : List E}
    (h : cap0.length = 5) {n : ℕ} (hR : ReadsAt rd R (zcRoundsW cap0 cl0 cur0 xs n)) :
    ∀ j ≤ n, ReadsAt rd (R * gen ^ (7 * j)) (zcRecW cap0 cl0 cur0 xs j) := by
  induction n with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    simpa [zcRoundsW] using hR
  | succ n ih =>
    rw [zcRoundsW, List.range_succ, List.flatMap_append, ← zcRoundsW, tbReadsAt_append,
      zcRoundsW_len h] at hR
    intro j hj
    rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
    · exact ih hR.1 j (by omega)
    · obtain rfl : j = n + 1 := by omega
      simpa using hR.2

/-- A record's parts. -/
theorem zc_rec_parts {rd : Reader} {p : E} {cap : List E} {a b : E} (h5 : cap.length = 5)
    (h : ReadsAt rd p (cap ++ [a, b])) :
    CapAt rd p 0 1 cap ∧ LoadHolds rd p 5 a ∧ LoadHolds rd p 6 b := by
  rw [tbReadsAt_append, h5, tbReadsAt_cons, tbReadsAt_singleton, loadHolds_mul_gen_pow,
    mul_assoc, ← pow_succ, loadHolds_mul_gen_pow] at h
  refine ⟨⟨h5, fun j hj => ?_⟩, h.2.1, h.2.2⟩
  simpa using h.1 j hj

/-- **Every iteration of `verify_tables_loop0` has its facts** on the honest buffers and words. -/
theorem zc_l10B {rd : Reader} {R tabs rkb C : E} {cap0 : List E} {cl0 cur0 : E} {xs : List E} {n : ℕ}
    (h5 : cap0.length = 5)
    (hR : ReadsAt rd R (zcRoundsW cap0 cl0 cur0 xs n))
    (hC : ReadsAt rd C (zcCprodW cap0 cl0 xs n)) (hrk : ReadsAt rd rkb (zcRkW cap0 cl0 xs n))
    (hxs : ReadsAt rd cur0 xs) (hxl : xs.length = 3 * n) :
    ∀ j < n, L10B rd R tabs rkb C (gen ^ j) := by
  intro j hj
  have e7 : R * (gen ^ j) ^ 7 = R * gen ^ (7 * j) := by rw [← pow_mul, mul_comm j 7]
  obtain ⟨hc0, hcur, hcl⟩ := zc_rec_parts (zcRec_len h5 j) (zcRoundsW_reads h5 hR j (by omega))
  obtain ⟨hc1, hcur1, hcl1⟩ := zc_rec_parts (zcRec_len h5 (j + 1))
    (zcRoundsW_reads h5 hR (j + 1) (by omega))
  have e71 : R * gen ^ (7 * (j + 1)) = R * gen ^ (7 * j) * gen ^ 7 := by ring
  rw [e71] at hc1 hcur1 hcl1
  rw [loadHolds_mul_gen_pow] at hcur1 hcl1
  have hrd : ReadsAt rd (cur0 * gen ^ (3 * j))
      [xs.getD (3 * j) 0, xs.getD (3 * j + 1) 0, xs.getD (3 * j + 2) 0] := by
    intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    rw [loadHolds_mul_gen_pow]
    have hk' := hxs (3 * j + k) (by omega)
    interval_cases k
    · show LoadHolds rd cur0 (3 * j + 0) (xs.getD (3 * j) 0)
      rw [List.getD_eq_getElem _ _ (by omega)]; exact hk'
    · show LoadHolds rd cur0 (3 * j + 1) (xs.getD (3 * j + 1) 0)
      rw [List.getD_eq_getElem _ _ (by omega)]; exact hk'
    · show LoadHolds rd cur0 (3 * j + 2) (xs.getD (3 * j + 2) 0)
      rw [List.getD_eq_getElem _ _ (by omega)]; exact hk'
  refine ⟨cur0 * gen ^ (3 * j), (zcRec cap0 cl0 xs j).2, cur0 * gen ^ (3 * j) * gen ^ 3,
    (zcRec cap0 cl0 xs (j + 1)).2, zcCh cap0 cl0 xs j, by rw [e7]; exact hcur, by rw [e7]; exact hcl,
    ?_, ?_, by rw [e7]; exact hcl1, ?_, ((List.range j).map (zcCh cap0 cl0 xs)).prod, ?_, ?_⟩
  · rw [e7]
    exact ⟨(zcRec cap0 cl0 xs j).1, _, _, _, hc0, hrd, hc1, rfl⟩
  · rw [e7, show cur0 * gen ^ (3 * j) * gen ^ 3 = cur0 * gen ^ (3 * (j + 1)) by ring]
    exact hcur1
  · rw [loadHolds_mul_gen_pow, Nat.add_zero]
    simpa [zcRkW] using hrk j (by simp [zcRkW]; omega)
  · rw [loadHolds_mul_gen_pow, Nat.add_zero]
    have := hC j (by simp [zcCprodW]; omega)
    simpa [zcCprodW] using this
  · rw [loadHolds_mul_gen_pow]
    have := hC (j + 1) (by simp [zcCprodW]; omega)
    simp only [zcCprodW, List.getElem_map, List.getElem_range] at this
    rwa [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton] at this

/-- **`chi` is `zc_rk` reversed** on the honest buffers. -/
theorem zc_chiRev {rd : Reader} {rkb chi : E} {cap0 : List E} {cl0 : E} {xs : List E} {n : ℕ}
    (hrk : ReadsAt rd rkb (zcRkW cap0 cl0 xs n)) (hchi : ReadsAt rd chi (zcChis cap0 cl0 xs n)) :
    ∀ x < n, ∃ v, LoadHolds rd rkb (n - 1 - x) v ∧ LoadHolds rd chi x v := by
  intro x hx
  refine ⟨zcCh cap0 cl0 xs (n - 1 - x), ?_, ?_⟩
  · simpa [zcRkW] using hrk (n - 1 - x) (by simp [zcRkW]; omega)
  · have := hchi x (by simp [zcChis, zcRkW]; omega)
    simpa [zcChis, zcRkW, List.getElem_reverse] using this

theorem zc_slice {xs : List E} {j k : ℕ} (h : 3 * (j + k + 1) ≤ xs.length) :
    (xs.drop (3 * j)).take (3 * (k + 1)) =
      [xs.getD (3 * j) 0, xs.getD (3 * j + 1) 0, xs.getD (3 * j + 2) 0] ++
        (xs.drop (3 * (j + 1))).take (3 * k) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop]
    rcases Nat.lt_or_ge i 3 with hi | hi
    · rw [List.getElem_append_left (by simpa using hi)]
      interval_cases i <;> simp <;> rw [List.getElem?_eq_getElem (by omega)] <;> rfl
    · rw [List.getElem_append_right (by simpa using hi)]
      simp only [List.length_cons, List.length_nil, List.getElem_take, List.getElem_drop]
      congr 1; omega

/-- **The honest rounds are the specification's sumcheck.** -/
theorem zc_run (cap0 : List E) (cl0 : E) {xs : List E} {n : ℕ} (hxl : xs.length = 3 * n) :
    RunsTo (sumcheck cl0 4 (List.replicate n none)) ⟨cap0, []⟩ xs
      ((List.range n).map (zcCh cap0 cl0 xs), (zcRec cap0 cl0 xs n).2)
      ⟨(zcRec cap0 cl0 xs n).1, []⟩ := by
  have key : ∀ k j, j + k = n → RunsTo (sumcheck (zcRec cap0 cl0 xs j).2 4 (List.replicate k none))
      ⟨(zcRec cap0 cl0 xs j).1, []⟩ ((xs.drop (3 * j)).take (3 * k))
      ((List.range k).map (fun i ↦ zcCh cap0 cl0 xs (j + i)), (zcRec cap0 cl0 xs n).2)
      ⟨(zcRec cap0 cl0 xs n).1, []⟩ := by
    intro k
    induction k with
    | zero =>
      intro j hj
      obtain rfl : j = n := by omega
      exact runsTo_sumcheck_nil _ _ _
    | succ k ih =>
      intro j hj
      have h1 := runsTo_roundPolyNone ⟨(zcRec cap0 cl0 xs j).1, []⟩ (zcRec cap0 cl0 xs j).2
        (xs.getD (3 * j) 0) [xs.getD (3 * j + 1) 0, xs.getD (3 * j + 2) 0] 4 rfl (by decide)
      have h2 := ih (j + 1) (by omega)
      have e : ((⟨(zcRec cap0 cl0 xs j).1, []⟩ : Fs).absorb (xs.getD (3 * j) 0) dsObserve).absorbAll
          [xs.getD (3 * j + 1) 0, xs.getD (3 * j + 2) 0] dsObserve =
          (⟨(zcRec cap0 cl0 xs j).1, []⟩ : Fs).absorbAll
            [xs.getD (3 * j) 0, xs.getD (3 * j + 1) 0, xs.getD (3 * j + 2) 0] dsObserve := rfl
      rw [e] at h1
      have h := runsTo_sumcheck_cons h1 h2
      rw [List.replicate_succ, zc_slice (by omega), List.range_succ_eq_map, List.map_cons,
        List.map_map]
      refine h.of_eq rfl rfl ?_ rfl
      rw [Nat.add_zero]
      refine Prod.ext (congrArg₂ List.cons rfl (List.map_congr_left fun i _ => ?_)) rfl
      simp only [Function.comp_apply]
      rw [show j + 1 + i = j + (i + 1) by omega]
  have := key n 0 (by omega)
  simp only [Nat.mul_zero, List.drop_zero, Nat.zero_add] at this
  rw [← hxl, List.take_length] at this
  exact this

end
end LeanVM.Guest.B1.Tables
