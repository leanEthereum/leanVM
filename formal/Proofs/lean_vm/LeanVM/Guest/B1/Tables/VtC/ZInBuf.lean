/-
  LeanVM.Guest.B1.Tables.VtC.ZInBuf

  Where `verify_tables`' statements `vtZLo ..< vtZHi` and `vtZtLo ..< vtZtHi` load: the run `bfs0@3`
  names, the rounds' records, the running products, `claim_pool`.
-/

module

import LeanVM.Guest.B1.Tables.VtC.InBuf
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
public import LeanVM.Guest.B1.Tables.VtC.Hon
public import LeanVM.Guest.B1.Tables.VtC.ZSetup
public import LeanVM.Guest.B1.Tables.VtC.ZTail
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The loads, inside buffers

`vtZ_inBuf`: the loads of `vtZLo ..< vtZHi`, `n ≤ 34`, read the capacity cells of the run
`bfs0@3` names (`13` words), the records (`3(n + 1)` of the `105` words of `zc_rounds`, the last
one `3n` on) and the first running product (of the `35` of `zc_cprod`). `vtZt_inBuf`: those of
`vtZtLo ..< vtZtHi` read `claim_pool` at `nPooled ..< nPooled + 3`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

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

/-- **The loads of `vtZLo ..< vtZHi`** read the run `bfs0@3` names, the records and the running
products. -/
theorem vtZ_inBuf (hl : args.length = 17) {n : ℕ} (hn : σv (.n
    (val% «verify_tables» "g_zc_n")) = gen ^ n) (hn34 : n ≤ 34)
    {bufs : List (E × ℕ)} (bR : (σv (.n (val% «verify_tables» "zc_rounds")),
    105) ∈ bufs) (bC : (σv (.n (val% «verify_tables» "zc_cprod")), 35) ∈ bufs)
    (bS : (σv (.n (val% «verify_tables» "bfs0@3")), 13) ∈ bufs) :
    LoadsInBuf σv bufs ((vtPre.drop vtZLo).take (vtZHi - vtZLo)) := by
  have vL : σv (.n (val% «verify_tables» "zc_last")) = σv (.n (val% «verify_tables» "zc_rounds")) * gen ^ (3 * n) := by
    rw [zM hl (pos% «verify_tables» "zc_last") (val% «verify_tables» "zc_last") (val% «verify_tables» "zc_rounds") (val% «verify_tables» "zc_last~1") (by omega) (by omega) (by decide +kernel),
      zM hl (pos% «verify_tables» "zc_last~1") (val% «verify_tables» "zc_last~1") (val% «verify_tables» "zc_last~0") (val% «verify_tables» "g_zc_n") (by omega) (by omega) (by decide +kernel),
      zM hl (pos% «verify_tables» "zc_last~0") (val% «verify_tables» "zc_last~0") (val% «verify_tables» "g_zc_n") (val% «verify_tables» "g_zc_n") (by omega) (by omega) (by decide +kernel), hn]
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
  · exact ⟨(σv (.n (val% «verify_tables» "zc_rounds")), 105), bR, 3 * n, by simpa using vL, by simp; omega⟩
  · exact ⟨(σv (.n (val% «verify_tables» "zc_rounds")), 105), bR, 3 * n, by simpa using vL, by simp; omega⟩
  · exact ⟨(σv (.n (val% «verify_tables» "zc_rounds")), 105), bR, 3 * n, by simpa using vL, by simp; omega⟩

/-- **The loads of `vtZtLo ..< vtZtHi`** read `claim_pool`. -/
theorem vtZt_inBuf {bufs : List (E × ℕ)} {N : ℕ} (b11 : (σv (.n (val% «verify_tables» "claim_pool")),
    N) ∈ bufs) (hN : nPooled + 3 ≤ N) :
    LoadsInBuf σv bufs ((vtPre.drop vtZtLo).take (vtZtHi - vtZtLo)) := by
  intro d p off hm
  have hr := vt_load_rest zTail_rest hm
  simp only [zTRest, List.mem_cons, Stmt.atom.injEq, Atom.load.injEq, reduceCtorEq, false_or,
    or_false, List.not_mem_nil] at hr
  rcases hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> exact vt_inBuf_direct b11 (by omega)

end

end
end LeanVM.Guest.B1.Tables
