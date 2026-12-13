/-
  Guest.CoreMode.Fn.verify_tables.ResVt

  `verify_tables`' body and its cursors at an instance, on any reader, and its cursor in the proof stream
  at its honest instances (`VtQAll`), which its caller `verify_sub` gives.
-/

module

public import Guest.CoreMode.Fam.RefDefs
public import Guest.Functions.Tables.VerifyTables.Base
public import Guest.Functions.Tables.InterfaceP
import Guest.Functions.Tables.VerifyTables.ZcRun
import Guest.Functions.FiatShamir.TailRound
import Guest.Functions.FiatShamir.TailRoundP
import Guest.Functions.Common.Basic
import Guest.Functions.Common.Find
import Guest.Value.FieldBits
import Guest.ValRef
import Guest.Data.ValNames.verify_tables
public import Guest.Data.NameStrings
import Mathlib.Tactic.Ring

/-!
# `verify_tables`' cursors

`vt_holds`: a node's body gives `Functions.Tables.VtH` and its returns. `vt_cur4`: the bytecode share's three tail rounds
leave the cursor `13` words on. `vt_cur5`: its table sumcheck's last record holds the cursor `14 + 3n` words past
its own, `g_zc_n = g^n` (the rounds loop's records `3` words apart, each round's cursor `3` words on).

`VtQ J`: at an instance of `verify_tables`, its cursor is `stream·g^p` with room for its words past it, and its
table sumcheck runs `n < 34` rounds. `VtQAll`, `VtQ` at every honest instance, is its caller `verify_sub`'s to give.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Guest.Functions LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
  LeanVM.Guest.Functions Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.Verifier Common.Parameters

@[expose] public section

/-- **`verify_tables`' cursor in its stream**: `cursor = stream·g^p` with room for its table sumcheck's `3n` words
and its `N_COL_EVALS` evaluations past its first `14`, and `g_zc_n = g^n`, `n < 34`. -/
def VtQ (J : Inst) : Prop :=
  ∀ σ bufs kids, J.t = .node fn_idx% «verify_tables» σ bufs kids →
    ∃ p n, σ (.n (val% «verify_tables» "cursor@1")) = σ (.n (val% «verify_tables» "stream")) * gen ^ p ∧
      σ (.n (val% «verify_tables» "g_zc_n")) = gen ^ n ∧ n < 34 ∧ p + 114 + Tables.nColEvals ≤ 8192

/-- **`VtQ` at every honest instance**, of every reference that holds. -/
def VtQAll : Prop :=
  ∀ r : Ref, r.Ok → ∀ J ∈ honestInsts coreProgram BytecodeLevel.fs BytecodeLevel.H r.hdr r.T, VtQ J

end

public section

/-! ## `verify_tables`' body -/

/-- **A node's body**: `VtH` and the returns `vtRets`. -/
theorem vt_holds {rd : Reader} {C : CallRel} (hC : CallRel.Le C (coreProgram.Rel rd)) {σ : Val}
    {rets : List E} {fn : Fn} (hf : coreProgram.find? fn_idx% «verify_tables» = some fn)
    (h : Stmt.HoldsList C rd σ fn.body False (· = rets)) :
    Tables.VtH rd σ ∧ Tables.vtRets.map σ = rets := by
  obtain ⟨fn', hf', -, hb⟩ := Tables.vtFound
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
  rw [hb, holdsList_append] at h
  obtain ⟨h1, h2⟩ := (holdsList_noRet _ Tables.vtPre_noRet _ _).mp h
  simp only [Stmt.HoldsList, Stmt.Holds] at h2
  exact ⟨⟨_, holdsList_mono hC _ id (fun _ h ↦ h) h1⟩, h2⟩

theorem vt_find : coreProgram.find? fn_idx% «verify_tables» = some fn% «verify_tables» :=
  coreProgram_find?_at (j := idx% «verify_tables») rfl

theorem vt_params : (fn% «verify_tables»).params = (List.range 18).map V.n := by decide +kernel

theorem vt_not_loop : (fn% «verify_tables»).loop = false := by decide +kernel

variable {rd : Reader} {σ : Val}

/-- **The bytecode share's cursor**: its three tail rounds leave the cursor `13` words on, on any reader. -/
theorem vt_cur4 (h : Tables.VtH rd σ) :
    σ (.n (val% «verify_tables» "cursor@4")) = σ (.n (val% «verify_tables» "cursor@1")) * gen ^ 13 := by
  have c7 := h.atomAt (pos% «verify_tables» "bfs0@1~5") (.const (.n (val% «verify_tables» "bfs0@1~5")) (word 128 0)) (by decide +kernel)
  have c8 := h.atomAt (pos% «verify_tables» "bfs0@1~6") (.mul (.n (val% «verify_tables» "bfs0@1~6")) (.n (val% «verify_tables» "cursor@1")) (.n (val% «verify_tables» "bfs0@1~5"))) (by decide +kernel)
  have k1 := h.callAt (pos% «verify_tables» "bfs0@1") fn_idx% «opening_tail_round» [.n (val% «verify_tables» "bfs0@1~4"), .n (val% «verify_tables» "bfs0@1~6"), .n (val% «verify_tables» "bc_claim@1"), .n (val% «verify_tables» "tabs")] [.n (val% «verify_tables» "bfs0@1"), .n (val% «verify_tables» "cursor@2"), .n (val% «verify_tables» "bc_claim@2"), .n (val% «verify_tables» "bc_r@1")] (by decide +kernel)
  have k2 := h.callAt (pos% «verify_tables» "bfs0@2") fn_idx% «opening_tail_round» [.n (val% «verify_tables» "bfs0@1"), .n (val% «verify_tables» "cursor@2"), .n (val% «verify_tables» "bc_claim@2"), .n (val% «verify_tables» "tabs")] [.n (val% «verify_tables» "bfs0@2"), .n (val% «verify_tables» "cursor@3"), .n (val% «verify_tables» "bc_claim@3"), .n (val% «verify_tables» "bc_r@2")] (by decide +kernel)
  have k3 := h.callAt (pos% «verify_tables» "bfs0@3") fn_idx% «opening_tail_round» [.n (val% «verify_tables» "bfs0@2"), .n (val% «verify_tables» "cursor@3"), .n (val% «verify_tables» "bc_claim@3"), .n (val% «verify_tables» "tabs")] [.n (val% «verify_tables» "bfs0@3"), .n (val% «verify_tables» "cursor@4"), .n (val% «verify_tables» "bc_claim@4"), .n (val% «verify_tables» "bc_r@3")] (by decide +kernel)
  simp only [Atom.Holds] at c7 c8
  simp only [List.map_cons, List.map_nil] at k1 k2 k3
  obtain ⟨_, _, -, _, _, _, -, e1⟩ := (opening_tail_round_holds rd _ _).mp k1
  obtain ⟨_, _, -, _, _, _, -, e2⟩ := (opening_tail_round_holds rd _ _).mp k2
  obtain ⟨_, _, -, _, _, _, -, e3⟩ := (opening_tail_round_holds rd _ _).mp k3
  simp only [List.cons.injEq, and_true] at e1 e2 e3
  rw [e3.2.1, e2.2.1, e1.2.1, c8, c7, show (128 : ℕ) = 2 ^ 7 by norm_num, word_two_pow (by norm_num)]
  ring

/-- **The table sumcheck's last cursor**, on any reader: `g_zc_n = g^n`, the last record holds the cursor
`14 + 3n` words past `verify_tables`' cursor (the loop's records `3` words apart, a round's cursor `3` words on). -/
theorem vt_cur5 (h : Tables.VtH rd σ) {n : ℕ} (hn : n < 34)
    (hgn : σ (.n (val% «verify_tables» "g_zc_n")) = gen ^ n) :
    σ (.n (val% «verify_tables» "cursor@5")) = σ (.n (val% «verify_tables» "cursor@1")) * gen ^ (14 + 3 * n) := by
  have a1933 := h.atomAt (pos% «verify_tables» "s62#0") (.const (.n (val% «verify_tables» "s62#0")) (word 2 0)) (by decide +kernel)
  have a1934 := h.atomAt (pos% «verify_tables» "s62#1") (.mul (.n (val% «verify_tables» "s62#1")) (.n (val% «verify_tables» "cursor@4")) (.n (val% «verify_tables» "s62#0"))) (by decide +kernel)
  have a1935 := h.atomAt (pos% «verify_tables» "s62#1+1") (.load (.n (val% «verify_tables» "s62#1")) (.n (val% «verify_tables» "zc_rounds")) 1) (by decide +kernel)
  have a1940 := h.atomAt (pos% «verify_tables» "s66#0") (.const (.n (val% «verify_tables» "s66#0")) (word 1 0)) (by decide +kernel)
  have a1941 := h.atomAt (pos% «verify_tables» "s66#1") (.add (.n (val% «verify_tables» "s66#1")) (.n (val% «verify_tables» "s66#0")) (.n (val% «verify_tables» "g_zc_n"))) (by decide +kernel)
  have a1942 := h.atomAt (pos% «verify_tables» "s66#2") (.const (.n (val% «verify_tables» "s66#2")) (word 1 0)) (by decide +kernel)
  have a1944 := h.atomAt (pos% «verify_tables» "zc_last~0") (.mul (.n (val% «verify_tables» "zc_last~0")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "g_zc_n"))) (by decide +kernel)
  have a1945 := h.atomAt (pos% «verify_tables» "zc_last~1") (.mul (.n (val% «verify_tables» "zc_last~1")) (.n (val% «verify_tables» "zc_last~0")) (.n (val% «verify_tables» "g_zc_n"))) (by decide +kernel)
  have a1946 := h.atomAt (pos% «verify_tables» "zc_last") (.mul (.n (val% «verify_tables» "zc_last")) (.n (val% «verify_tables» "zc_rounds")) (.n (val% «verify_tables» "zc_last~1"))) (by decide +kernel)
  have a1948 := h.atomAt (pos% «verify_tables» "cursor@5") (.load (.n (val% «verify_tables» "cursor@5")) (.n (val% «verify_tables» "zc_last")) 1) (by decide +kernel)
  have hloop := h.callIfAt (pos% «verify_tables» "s66#2+1") (.n (val% «verify_tables» "s66#1")) fn_idx% «verify_tables_loop0» [.n (val% «verify_tables» "s66#2"), .n (val% «verify_tables» "g_zc_n"), .n (val% «verify_tables» "zc_rounds"),
      .n (val% «verify_tables» "tabs"), .n (val% «verify_tables» "zc_rk"), .n (val% «verify_tables» "zc_cprod")] (by decide +kernel)
  simp only [Atom.Holds] at a1933 a1934 a1935 a1940 a1941 a1942 a1944 a1945 a1946 a1948
  simp only [List.map_cons, List.map_nil] at hloop
  have hB : ∀ j < n, Tables.L10B rd (σ (.n (val% «verify_tables» "zc_rounds"))) (σ (.n (val% «verify_tables» "tabs")))
      (σ (.n (val% «verify_tables» "zc_rk"))) (σ (.n (val% «verify_tables» "zc_cprod"))) (gen ^ j) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · intro j hj; omega
    · have hne : σ (.n (val% «verify_tables» "s66#1")) ≠ 0 := by
        rw [a1941, a1940, word_one, hgn]
        intro h0
        have := Value.gen_pow_inj (by omega) (by omega)
          ((Value.e_add_eq_zero_iff.mp h0).symm.trans (pow_zero gen).symm)
        omega
      have hr := hloop.2 hne
      rw [a1942, word_one, hgn] at hr
      exact Tables.l10_loop hn0 (by omega) hr
  -- record `j`'s cursor, `3j` words past the first's
  have hrec : ∀ j ≤ n, LoadHolds rd (σ (.n (val% «verify_tables» "zc_rounds")) * gen ^ (3 * j)) 1
      (σ (.n (val% «verify_tables» "cursor@4")) * gen * gen ^ (3 * j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.mul_zero, pow_zero, mul_one]
      rw [← word_gen, ← a1933, ← a1934]
      exact a1935
    | succ j ih =>
      intro hj
      obtain ⟨cur, _, ncur, _, _, hcur, -, hm, hnc, -⟩ := hB j (by omega)
      obtain ⟨_, _, _, _, -, -, _, _, _, -, -, e⟩ := hm
      have e3 : (gen ^ j) ^ 3 = gen ^ (3 * j) := by rw [← pow_mul, Nat.mul_comm]
      rw [e3] at hcur hnc
      obtain rfl := loadHolds_unique hcur (ih (by omega))
      simp only [List.cons.injEq, and_true] at e
      rw [e.1, loadHolds_mul_gen_pow] at hnc
      rw [loadHolds_mul_gen_pow, show 3 * (j + 1) + 1 = 3 * j + 4 by ring,
        show σ (.n (val% «verify_tables» "cursor@4")) * gen * gen ^ (3 * (j + 1)) =
          σ (.n (val% «verify_tables» "cursor@4")) * gen * gen ^ (3 * j) * gen ^ 3 by ring]
      exact hnc
  have elast : σ (.n (val% «verify_tables» "zc_last")) = σ (.n (val% «verify_tables» "zc_rounds")) * gen ^ (3 * n) := by
    rw [a1946, a1945, a1944, hgn]; ring
  rw [elast] at a1948
  rw [loadHolds_unique a1948 (hrec n le_rfl), vt_cur4 h]
  ring

end

end LeanVM.Guest.EndExec
