/-
  LeanVM.Guest.B1.Tables.VtC.ZBase

  The table sumcheck's honest rounds (from the transcript words, the sponge state and the target),
  the buffers they fill, and `verify_tables`' statements `g_zc_n ..< zc_peq`'s call and
  `nxt[0]@58 ..< ret`.
-/

module

public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.B1.Common.Find
public import LeanVM.Guest.B1.Tables.Vt.Loop10
public import LeanVM.Guest.B1.Tables.Vt.Base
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
`rounds·g^(3j)` with the tables `tabs`, the next record's token, cursor and claim, the challenge in
`rk`, the running product in `cprod`), `verify_tables_loop0` holds from `1` below `g^n`. An
iteration's body, its round inlined, holds at any depth reaching the next iteration (`l10_body`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-- **An iteration of `verify_tables_loop0`**, at a depth reaching the next iteration. -/
theorem l10_body {rd : Reader} {N rounds tabs rkb cprod x : E} (e : ℕ)
    (hB : L10B rd rounds tabs rkb cprod x) (hK : IsInK (x * gen + N)) (hnext : x * gen + N ≠ 0 →
      coreProgram.relN rd e fn_idx% «verify_tables_loop0» (x * gen :: [N, rounds, tabs, rkb, cprod]) []) :
    coreProgram.relN rd (e + 1) fn_idx% «verify_tables_loop0» (x :: [N, rounds, tabs, rkb, cprod]) [] := by
  obtain ⟨cur, claim, ncur, nclaim, rk, l1, l2, hm, l4, l5, lrk, cp, lc0, lc1⟩ := hB
  obtain ⟨t, c0, c2, c3, l0, hr, y, d, t2, hp, l3, he⟩ := hm
  rw [B1.relN_succ_iff_fnSem (coreProgram_find?_at (j := idx% «verify_tables_loop0») rfl)]
  vc [B1.word_gen, word_zero, word_one, word_eight]
  simp only [show x * x * x = x ^ 3 by ring]
  simp only [List.cons.injEq] at he
  obtain ⟨rfl, rfl, rfl, -⟩ := he
  have hp' : PermR rd t [c0, word 0 1, c2, word 0 1, c3, word 0 1, 0, 0, 0] rk d t2 := by
    rw [show [c0, word 0 1, c2, word 0 1, c3, word 0 1, 0, 0, 0] = obsMsgs [c0, c2, c3] Compile.dsObserve by
      simp [obsMsgs, word_dsObserve]]
    exact hp
  rw [← round4_eval] at l5
  exact ⟨cur, l1, claim, l2, t, l0, c0, hr 0 (by simp), c2, hr 1 (by simp), c3, hr 2 (by simp), le_rfl,
    rk, d, t2, (permV_iff (by rfl) _ _ _ _).mpr hp', l3, lrk, l4, l5, cp, lc0, lc1, hK, hnext, trivial⟩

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
      refine l10_body 0 (hB k (by omega)) (hK k) fun h0 => ?_
      exact absurd ((gen_pow_add_eq_zero_iff k).mpr (by rw [show k + 1 = n by omega])) h0
    | succ t ih =>
      intro k hk
      refine l10_body (t + 1) (hB k (by omega)) (hK k) fun _ => ?_
      rw [gen_pow_mul_gen]
      exact ih (k + 1) (by omega)
  have := key (n - 1) 0 (by omega)
  rw [pow_zero] at this
  exact ⟨_, this⟩

end
end LeanVM.Guest.B1.Tables

/-!
# The table sumcheck, honestly

`zcRec S0 cl0 xs j`: the sponge state and the claim before round `j` of the plain degree-4
sumcheck from the state `S0` and the claim `cl0`, round `j` reading the words
`xs[3j], xs[3j+1], xs[3j+2]` (`c0, c2, c3`); `zcCh`: round `j`'s challenge. The buffers:
`zcRoundsW` (record `j ≤ n`: the token `tr j`, any word, the cursor `cur0·g^(3j)`, the claim),
`zcCprodW` (the challenges' running products), `zcRkW` (the challenges, as `zc_rk` holds them),
`zcChis` (the challenges, last first, as `chi` holds them).

`zc_run`: the rounds are the specification's `sumcheck cl0 4 (replicate n none)`.
`zc_l10B`: on a free reader holding the buffers and the words, every iteration of
`verify_tables_loop0` has its facts; `zc_chiRev`: `chi` is `zc_rk` reversed, as
`eq_prefix_chain_rev` writes it.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The statements -/

/-- `verify_tables`' statements `g_zc_n ..< zc_peq`'s call, the call included. -/
noncomputable def zBlk : List Stmt := [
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
    .atom (.keccak [.n (val% «verify_tables» "rate[0]@3"), .n (val% «verify_tables» "rate[1]@3"), .n (val% «verify_tables» "rate[2]@3"), .n (val% «verify_tables» "rate[3]@3"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[2]"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]")] (.n (val% «verify_tables» "bfs0@3")) [.n (val% «verify_tables» "nxt[0]@3"), .n (val% «verify_tables» "nxt[1]@3"), .n (val% «verify_tables» "nxt[2]@3")] 0 (.ofBits { w0 := true, w1 := true, more := true, cont := true })),
    .atom (.hint (.windowsExp (.n (val% «verify_tables» "nxt[1]@3")) 1 11 5 (.stack [.n (val% «verify_tables» "wins[0]"), .n (val% «verify_tables» "wins[1]"), .n (val% «verify_tables» "wins[2]"), .n (val% «verify_tables» "wins[3]"), .n (val% «verify_tables» "wins[4]")]))),
    .atom (.hint (.windowsExp (.n (val% «verify_tables» "nxt[1]@3")) 56 8 1 (.stack [.n (val% «verify_tables» "wins[5]")]))),
    .atom (.const (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s6.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#0")) (word 9223372036854810629 0)),
    .atom (.rangeCheck (.n (val% «verify_tables» "wins[5]")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s6.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#1")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s6.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#2")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s6.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#3")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s6.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#0"))),
    .atom (.mul (.n (val% «verify_tables» "lane@1~0")) (.n (val% «verify_tables» "tabs")) (.n (val% «verify_tables» "wins[5]"))),
    .atom (.load (.n (val% «verify_tables» "lane@1")) (.n (val% «verify_tables» "lane@1~0")) 0),
    .atom (.const (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u1.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#0")) (word 55834575010 0)),
    .atom (.rangeCheck (.n (val% «verify_tables» "wins[4]")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u1.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#1")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u1.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#2")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u1.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#3")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u1.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#0"))),
    .atom (.const (.n (val% «verify_tables» "lane@2~0")) (word 2048 0)),
    .atom (.mul (.n (val% «verify_tables» "lane@2~1")) (.n (val% «verify_tables» "lane@1")) (.n (val% «verify_tables» "lane@2~0"))),
    .atom (.mul (.n (val% «verify_tables» "lane@2~2")) (.n (val% «verify_tables» "tabs")) (.n (val% «verify_tables» "wins[4]"))),
    .atom (.load (.n (val% «verify_tables» "lane@2~3")) (.n (val% «verify_tables» "lane@2~2")) 0),
    .atom (.add (.n (val% «verify_tables» "lane@2")) (.n (val% «verify_tables» "lane@2~1")) (.n (val% «verify_tables» "lane@2~3"))),
    .atom (.const (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u2.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#0")) (word 55834575010 0)),
    .atom (.rangeCheck (.n (val% «verify_tables» "wins[3]")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u2.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#1")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u2.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#2")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u2.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#3")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u2.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#0"))),
    .atom (.const (.n (val% «verify_tables» "lane@3~0")) (word 2048 0)),
    .atom (.mul (.n (val% «verify_tables» "lane@3~1")) (.n (val% «verify_tables» "lane@2")) (.n (val% «verify_tables» "lane@3~0"))),
    .atom (.mul (.n (val% «verify_tables» "lane@3~2")) (.n (val% «verify_tables» "tabs")) (.n (val% «verify_tables» "wins[3]"))),
    .atom (.load (.n (val% «verify_tables» "lane@3~3")) (.n (val% «verify_tables» "lane@3~2")) 0),
    .atom (.add (.n (val% «verify_tables» "lane@3")) (.n (val% «verify_tables» "lane@3~1")) (.n (val% «verify_tables» "lane@3~3"))),
    .atom (.const (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u3.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#0")) (word 55834575010 0)),
    .atom (.rangeCheck (.n (val% «verify_tables» "wins[2]")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u3.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#1")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u3.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#2")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u3.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#3")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u3.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#0"))),
    .atom (.const (.n (val% «verify_tables» "lane@4~0")) (word 2048 0)),
    .atom (.mul (.n (val% «verify_tables» "lane@4~1")) (.n (val% «verify_tables» "lane@3")) (.n (val% «verify_tables» "lane@4~0"))),
    .atom (.mul (.n (val% «verify_tables» "lane@4~2")) (.n (val% «verify_tables» "tabs")) (.n (val% «verify_tables» "wins[2]"))),
    .atom (.load (.n (val% «verify_tables» "lane@4~3")) (.n (val% «verify_tables» "lane@4~2")) 0),
    .atom (.add (.n (val% «verify_tables» "lane@4")) (.n (val% «verify_tables» "lane@4~1")) (.n (val% «verify_tables» "lane@4~3"))),
    .atom (.const (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u4.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#0")) (word 55834575010 0)),
    .atom (.rangeCheck (.n (val% «verify_tables» "wins[1]")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u4.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#1")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u4.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#2")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u4.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#3")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u4.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#0"))),
    .atom (.const (.n (val% «verify_tables» "lane@5~0")) (word 2048 0)),
    .atom (.mul (.n (val% «verify_tables» "lane@5~1")) (.n (val% «verify_tables» "lane@4")) (.n (val% «verify_tables» "lane@5~0"))),
    .atom (.mul (.n (val% «verify_tables» "lane@5~2")) (.n (val% «verify_tables» "tabs")) (.n (val% «verify_tables» "wins[1]"))),
    .atom (.load (.n (val% «verify_tables» "lane@5~3")) (.n (val% «verify_tables» "lane@5~2")) 0),
    .atom (.add (.n (val% «verify_tables» "lane@5")) (.n (val% «verify_tables» "lane@5~1")) (.n (val% «verify_tables» "lane@5~3"))),
    .atom (.const (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u5.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#0")) (word 55834575010 0)),
    .atom (.rangeCheck (.n (val% «verify_tables» "wins[0]")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u5.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#1")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u5.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#2")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u5.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#3")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s8.u5.s1.i0:assert_window.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.e.s0.t.s0#0"))),
    .atom (.const (.n (val% «verify_tables» "lane@6~0")) (word 2048 0)),
    .atom (.mul (.n (val% «verify_tables» "lane@6~1")) (.n (val% «verify_tables» "lane@5")) (.n (val% «verify_tables» "lane@6~0"))),
    .atom (.mul (.n (val% «verify_tables» "lane@6~2")) (.n (val% «verify_tables» "tabs")) (.n (val% «verify_tables» "wins[0]"))),
    .atom (.load (.n (val% «verify_tables» "lane@6~3")) (.n (val% «verify_tables» "lane@6~2")) 0),
    .atom (.add (.n (val% «verify_tables» "lane@6")) (.n (val% «verify_tables» "lane@6~1")) (.n (val% «verify_tables» "lane@6~3"))),
    .atom (.const (.n (val% «verify_tables» "high~0")) (word 2 0)),
    .atom (.mul (.n (val% «verify_tables» "high~1")) (.n (val% «verify_tables» "lane@6")) (.n (val% «verify_tables» "high~0"))),
    .atom (.add (.n (val% «verify_tables» "high~2")) (.n (val% «verify_tables» "nxt[1]@3")) (.n (val% «verify_tables» "high~1"))),
    .atom (.const (.n (val% «verify_tables» "high~3")) (word 2 1)),
    .atom (.mul (.n (val% «verify_tables» "high")) (.n (val% «verify_tables» "high~2")) (.n (val% «verify_tables» "high~3"))),
    .atom (.const (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s11#0")) (word 2 0)),
    .atom (.mul (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s11#1")) (.n (val% «verify_tables» "lane@6")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s11#0"))),
    .atom (.assertInK (.n (val% «verify_tables» "high")) (.n (val% «verify_tables» "s54.i0:fs_grind_squeeze.s0.e.s0.e.s1.i0:grind_check.s11#1"))),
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

/-- `verify_tables`' statements `nxt[0]@58 ..< ret`. -/
noncomputable def zTail : List Stmt := [
    .atom (.keccak [.n (val% «verify_tables» "rate[0]@58"), .n (val% «verify_tables» "rate[1]@58"), .n (val% «verify_tables» "rate[2]@58"), .n (val% «verify_tables» "rate[3]@58"), .n (val% «verify_tables» "rate[4]@57"), .n (val% «verify_tables» "rate[5]@57"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[2]"), .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]")] (.n (val% «verify_tables» "nxt[2]@57")) [.n (val% «verify_tables» "nxt[0]@58"), .n (val% «verify_tables» "nxt[1]@58"), .n (val% «verify_tables» "nxt[2]@58")] 0 (.ofBits { w0 := true, w1 := true, more := true, cont := true })),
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
    .atom (.add (.n (val% «verify_tables» "s82#0")) (.n (val% «verify_tables» "lo[0]@1")) (.n (val% «verify_tables» "lo[0]@2"))),
    .atom (.mul (.n (val% «verify_tables» "s82#1")) (.n (val% «verify_tables» "nxt[0]@58")) (.n (val% «verify_tables» "s82#0"))),
    .atom (.add (.n (val% «verify_tables» "s82#2")) (.n (val% «verify_tables» "lo[0]@1")) (.n (val% «verify_tables» "s82#1"))),
    .atom (.load (.n (val% «verify_tables» "s82#2")) (.n (val% «verify_tables» "claim_pool")) 223),
    .atom (.add (.n (val% «verify_tables» "s84#0")) (.n (val% «verify_tables» "hi@1")) (.n (val% «verify_tables» "hi@2"))),
    .atom (.mul (.n (val% «verify_tables» "s84#1")) (.n (val% «verify_tables» "nxt[0]@58")) (.n (val% «verify_tables» "s84#0"))),
    .atom (.add (.n (val% «verify_tables» "s84#2")) (.n (val% «verify_tables» "hi@1")) (.n (val% «verify_tables» "s84#1"))),
    .atom (.load (.n (val% «verify_tables» "s84#2")) (.n (val% «verify_tables» "claim_pool")) 224),
    .atom (.copy (.n (val% «verify_tables» "s86#0")) (.n (val% «verify_tables» "nxt[2]@58"))),
    .atom (.const (.n (val% «verify_tables» "s86#1")) (word 1020994256896 0)),
    .atom (.mul (.n (val% «verify_tables» "s86#2")) (.n (val% «verify_tables» "cursor@5")) (.n (val% «verify_tables» "s86#1"))),
    .atom (.copy (.n (val% «verify_tables» "s86#0[1]")) (.n (val% «verify_tables» "s86#2"))),
    .atom (.copy (.n (val% «verify_tables» "s86#0[2]")) (.n (val% «verify_tables» "g_zc_n"))),
    .atom (.copy (.n (val% «verify_tables» "s86#0[3]")) (.n (val% «verify_tables» "x@8"))),
    .atom (.copy (.n (val% «verify_tables» "s86#0[4]")) (.n (val% «verify_tables» "nxt[0]@58"))),
    .atom (.copy (.n (val% «verify_tables» "s86#0[5]")) (.n (val% «verify_tables» "cursor@5")))]

theorem zBlk_at : stmtsEqb zBlk ((vtPre.drop (pos% «verify_tables» "g_zc_n")).take zBlk.length) = true := by
  simp only [vtPre_drop]; decide +kernel

theorem zTail_at : stmtsEqb zTail ((vtPre.drop (pos% «verify_tables» "nxt[0]@58")).take zTail.length) = true := by
  simp only [vtPre_drop]; decide +kernel

/-! ## The honest rounds -/

/-- The sponge state and the claim before round `j`. -/
def zcRec (S0 : KeccakState) (cl0 : E) (xs : List E) : ℕ → KeccakState × E
  | 0 => (S0, cl0)
  | j + 1 =>
    let r := zcRec S0 cl0 xs j
    let c0 := xs.getD (3 * j) 0
    let c2 := xs.getD (3 * j + 1) 0
    let c3 := xs.getD (3 * j + 2) 0
    let s := ((⟨r.1, []⟩ : Fs).absorbAll [c0, c2, c3] dsObserve).squeeze
    (s.2.state, polyEval [c0, r.2 + sumE [c2, c3], c2, c3] s.1)

/-- Round `j`'s challenge. -/
def zcCh (S0 : KeccakState) (cl0 : E) (xs : List E) (j : ℕ) : E :=
  ((⟨(zcRec S0 cl0 xs j).1, []⟩ : Fs).absorbAll
    [xs.getD (3 * j) 0, xs.getD (3 * j + 1) 0, xs.getD (3 * j + 2) 0] dsObserve).squeeze.1

/-- Record `j`: the token, the cursor, the claim. -/
def zcRecW (tr : ℕ → E) (S0 : KeccakState) (cl0 cur0 : E) (xs : List E) (j : ℕ) : List E :=
  [tr j, cur0 * gen ^ (3 * j), (zcRec S0 cl0 xs j).2]

/-- The records `0 ..= n` (`zc_rounds`). -/
def zcRoundsW (tr : ℕ → E) (S0 : KeccakState) (cl0 cur0 : E) (xs : List E) (n : ℕ) : List E :=
  (List.range (n + 1)).flatMap (zcRecW tr S0 cl0 cur0 xs)

/-- The challenges' running products (`zc_cprod`). -/
def zcCprodW (S0 : KeccakState) (cl0 : E) (xs : List E) (n : ℕ) : List E :=
  (List.range (n + 1)).map fun j ↦ ((List.range j).map (zcCh S0 cl0 xs)).prod

/-- The challenges, in round order (`zc_rk`). -/
def zcRkW (S0 : KeccakState) (cl0 : E) (xs : List E) (n : ℕ) : List E :=
  (List.range n).map (zcCh S0 cl0 xs)

/-- The challenges, last first (`chi`). -/
def zcChis (S0 : KeccakState) (cl0 : E) (xs : List E) (n : ℕ) : List E :=
  (zcRkW S0 cl0 xs n).reverse

theorem zcRecW_len {tr : ℕ → E} {S0 : KeccakState} {cl0 cur0 : E} {xs : List E} (j : ℕ) :
    (zcRecW tr S0 cl0 cur0 xs j).length = 3 := rfl

theorem zcRoundsW_len {tr : ℕ → E} {S0 : KeccakState} {cl0 cur0 : E} {xs : List E} :
    ∀ n, (zcRoundsW tr S0 cl0 cur0 xs n).length = 3 * (n + 1)
  | 0 => rfl
  | n + 1 => by
    rw [zcRoundsW, List.range_succ, List.flatMap_append, List.length_append, ← zcRoundsW,
      zcRoundsW_len n]
    simp [zcRecW_len]; ring

/-- **The records**, one by one. -/
theorem zcRoundsW_reads {rd : Reader} {R : E} {tr : ℕ → E} {S0 : KeccakState} {cl0 cur0 : E}
    {xs : List E} {n : ℕ} (hR : ReadsAt rd R (zcRoundsW tr S0 cl0 cur0 xs n)) :
    ∀ j ≤ n, ReadsAt rd (R * gen ^ (3 * j)) (zcRecW tr S0 cl0 cur0 xs j) := by
  induction n with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    simpa [zcRoundsW] using hR
  | succ n ih =>
    rw [zcRoundsW, List.range_succ, List.flatMap_append, ← zcRoundsW, tbReadsAt_append,
      zcRoundsW_len] at hR
    intro j hj
    rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
    · exact ih hR.1 j (by omega)
    · obtain rfl : j = n + 1 := by omega
      simpa using hR.2

/-- A record's parts. -/
theorem zc_rec_parts {rd : Reader} {p t a b : E} (h : ReadsAt rd p [t, a, b]) :
    LoadHolds rd p 0 t ∧ LoadHolds rd p 1 a ∧ LoadHolds rd p 2 b :=
  ⟨h 0 (by simp), h 1 (by simp), h 2 (by simp)⟩

/-- **Every iteration of `verify_tables_loop0` has its facts** on a free reader holding the honest
buffers and words, whatever the records' tokens. -/
theorem zc_l10B {rd : Reader} (hf : rd.free = true) {R tabs rkb C : E} {tr : ℕ → E} {S0 : KeccakState}
    {cl0 cur0 : E} {xs : List E} {n : ℕ}
    (hR : ReadsAt rd R (zcRoundsW tr S0 cl0 cur0 xs n))
    (hC : ReadsAt rd C (zcCprodW S0 cl0 xs n)) (hrk : ReadsAt rd rkb (zcRkW S0 cl0 xs n))
    (hxs : ReadsAt rd cur0 xs) (hxl : xs.length = 3 * n) :
    ∀ j < n, L10B rd R tabs rkb C (gen ^ j) := by
  intro j hj
  have e3 : R * (gen ^ j) ^ 3 = R * gen ^ (3 * j) := by rw [← pow_mul, mul_comm j 3]
  obtain ⟨ht, hcur, hcl⟩ := zc_rec_parts (zcRoundsW_reads hR j (by omega))
  obtain ⟨ht1, hcur1, hcl1⟩ := zc_rec_parts (zcRoundsW_reads hR (j + 1) (by omega))
  have e31 : R * gen ^ (3 * (j + 1)) = R * gen ^ (3 * j) * gen ^ 3 := by ring
  rw [e31, loadHolds_mul_gen_pow] at ht1 hcur1 hcl1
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
  refine ⟨cur0 * gen ^ (3 * j), (zcRec S0 cl0 xs j).2, cur0 * gen ^ (3 * j) * gen ^ 3,
    (zcRec S0 cl0 xs (j + 1)).2, zcCh S0 cl0 xs j, by rw [e3]; exact hcur, by rw [e3]; exact hcl,
    ?_, ?_, by rw [e3]; exact hcl1, ?_, ((List.range j).map (zcCh S0 cl0 xs)).prod, ?_, ?_⟩
  · rw [e3]
    exact ⟨tr j, _, _, _, ht, hrd, _, 0, tr (j + 1), Or.inl hf, ht1, rfl⟩
  · rw [e3, show cur0 * gen ^ (3 * j) * gen ^ 3 = cur0 * gen ^ (3 * (j + 1)) by ring]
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
theorem zc_chiRev {rd : Reader} {rkb chi : E} {S0 : KeccakState} {cl0 : E} {xs : List E} {n : ℕ}
    (hrk : ReadsAt rd rkb (zcRkW S0 cl0 xs n)) (hchi : ReadsAt rd chi (zcChis S0 cl0 xs n)) :
    ∀ x < n, ∃ v, LoadHolds rd rkb (n - 1 - x) v ∧ LoadHolds rd chi x v := by
  intro x hx
  refine ⟨zcCh S0 cl0 xs (n - 1 - x), ?_, ?_⟩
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
theorem zc_run (S0 : KeccakState) (cl0 : E) {xs : List E} {n : ℕ} (hxl : xs.length = 3 * n) :
    RunsTo (sumcheck cl0 4 (List.replicate n none)) ⟨S0, []⟩ xs
      ((List.range n).map (zcCh S0 cl0 xs), (zcRec S0 cl0 xs n).2)
      ⟨(zcRec S0 cl0 xs n).1, []⟩ := by
  have key : ∀ k j, j + k = n → RunsTo (sumcheck (zcRec S0 cl0 xs j).2 4 (List.replicate k none))
      ⟨(zcRec S0 cl0 xs j).1, []⟩ ((xs.drop (3 * j)).take (3 * k))
      ((List.range k).map (fun i ↦ zcCh S0 cl0 xs (j + i)), (zcRec S0 cl0 xs n).2)
      ⟨(zcRec S0 cl0 xs n).1, []⟩ := by
    intro k
    induction k with
    | zero =>
      intro j hj
      obtain rfl : j = n := by omega
      exact runsTo_sumcheck_nil _ _ _
    | succ k ih =>
      intro j hj
      have h1 := runsTo_roundPolyNone ⟨(zcRec S0 cl0 xs j).1, []⟩ (zcRec S0 cl0 xs j).2
        (xs.getD (3 * j) 0) [xs.getD (3 * j + 1) 0, xs.getD (3 * j + 2) 0] 4 rfl (by decide)
      have h2 := ih (j + 1) (by omega)
      have e : ((⟨(zcRec S0 cl0 xs j).1, []⟩ : Fs).absorb (xs.getD (3 * j) 0) dsObserve).absorbAll
          [xs.getD (3 * j + 1) 0, xs.getD (3 * j + 2) 0] dsObserve =
          (⟨(zcRec S0 cl0 xs j).1, []⟩ : Fs).absorbAll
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
