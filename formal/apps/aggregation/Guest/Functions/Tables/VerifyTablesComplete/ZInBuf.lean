/-
  Guest.Functions.Tables.VerifyTablesComplete.ZInBuf

  Where `verify_tables`' statements `2312 ..< 2386` and `5714 ..< 5742` load: the run `1606` names,
  the rounds' records, the running products, `claim_pool`.
-/

module

import Guest.Functions.Tables.VerifyTablesComplete.InBuf
public import Guest.Functions.Tables.VerifyTablesComplete.Hon
public import Guest.Functions.Tables.VerifyTablesComplete.ZSetup
public import Guest.Functions.Tables.VerifyTablesComplete.ZTail
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The loads, inside buffers

`vtZ_inBuf`: the loads of `2312 ..< 2386`, `n ≤ 34`, read the capacity cells of the run `1606`
names (`13` words), the records (`3(n + 1)` of the `105` words of `zc_rounds`, the last one `3n`
on) and the first running product (of the `35` of `zc_cprod`). `vtZt_inBuf`: those of
`5714 ..< 5742` read `claim_pool` at `193`, `194`.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common.Parameters
open LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions.ForwardEval

@[expose] public section

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "σv" => vtσ rd w args

/-- A load of a slice is one of the slice's statements evaluation does not settle. -/
theorem vt_load_rest {a len : ℕ} {rest : List Stmt}
    (hrest : stmtsEqb (((vtAt a).take len).filter (fun s ↦ !autoB s)) rest = true) {d p : V} {off : ℕ}
    (hm : Stmt.atom (.load d p off) ∈ (vtPre.drop a).take len) : Stmt.atom (.load d p off) ∈ rest := by
  rw [← stmtsEqb_sound hrest, ← vtPre_drop]
  exact List.mem_filter.mpr ⟨hm, rfl⟩

/-- **The loads of `2312 ..< 2386`** read the run `1606` names, the records and the running
products. -/
theorem vtZ_inBuf (hl : args.length = 18) {n : ℕ} (hn : σv (.n 2277) = gen ^ n) (hn34 : n ≤ 34)
    {bufs : List (E × ℕ)} (bR : (σv (.n 2353), 105) ∈ bufs) (bC : (σv (.n 2354), 35) ∈ bufs)
    (bS : (σv (.n 1606), 13) ∈ bufs) :
    LoadsInBuf σv bufs ((vtPre.drop 2312).take 74) := by
  have vL : σv (.n 2365) = σv (.n 2353) * gen ^ (3 * n) := by
    rw [zM hl 2380 2365 2353 2364 (by omega) (by omega) (by decide +kernel),
      zM hl 2379 2364 2363 2277 (by omega) (by omega) (by decide +kernel),
      zM hl 2378 2363 2277 2277 (by omega) (by omega) (by decide +kernel), hn]
    ring
  intro d p off hm
  have hr := vt_load_rest zRest_eq hm
  simp only [zRest, List.mem_cons, Stmt.atom.injEq, Atom.load.injEq, reduceCtorEq, false_or,
    or_false, List.not_mem_nil] at hr
  rcases hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
    ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
    ⟨-, rfl, rfl⟩
  · exact vt_inBuf_direct bS (by norm_num)
  · exact vt_inBuf_direct bS (by norm_num)
  · exact vt_inBuf_direct bS (by norm_num)
  · exact vt_inBuf_direct bS (by norm_num)
  · exact vt_inBuf_direct bS (by norm_num)
  · exact vt_inBuf_direct bR (by norm_num)
  · exact vt_inBuf_direct bR (by norm_num)
  · exact vt_inBuf_direct bR (by norm_num)
  · exact vt_inBuf_direct bC (by norm_num)
  · exact ⟨(σv (.n 2353), 105), bR, 3 * n, by simpa using vL, by simp; omega⟩
  · exact ⟨(σv (.n 2353), 105), bR, 3 * n, by simpa using vL, by simp; omega⟩
  · exact ⟨(σv (.n 2353), 105), bR, 3 * n, by simpa using vL, by simp; omega⟩

/-- **The loads of `5714 ..< 5742`** read `claim_pool`. -/
theorem vtZt_inBuf {bufs : List (E × ℕ)} {N : ℕ} (b11 : (σv (.n 11), N) ∈ bufs) (hN : 195 ≤ N) :
    LoadsInBuf σv bufs ((vtPre.drop 5714).take 28) := by
  intro d p off hm
  have hr := vt_load_rest zTail_rest hm
  simp only [zTRest, List.mem_cons, Stmt.atom.injEq, Atom.load.injEq, reduceCtorEq, false_or,
    or_false, List.not_mem_nil] at hr
  rcases hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> exact vt_inBuf_direct b11 (by omega)

end

end
end LeanVM.Guest.Functions.Tables
