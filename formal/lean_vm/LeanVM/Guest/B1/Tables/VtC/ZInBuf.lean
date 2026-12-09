/-
  LeanVM.Guest.B1.Tables.VtC.ZInBuf

  Where `verify_tables`' statements `g_zc_n ..< x@9` and `rate[6]@45 ..< ret` load: the nonce, the
  grind's window tables, the rounds' records, the running products, `claim_pool`.
-/

module

import LeanVM.Guest.B1.Tables.VtC.InBuf
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
public import LeanVM.Guest.B1.Tables.VtC.Hon
public import LeanVM.Guest.B1.Tables.VtC.ZBase
public import LeanVM.Guest.B1.Bits.GrindFwd
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The loads, inside buffers

`vtZ_inBuf`: the loads of `g_zc_n ..< x@9`, `n ≤ 34`, read the nonce, the grind's tables (through
`gcPtrs`), the records (`7(n + 1)` of the `245` words at `zc_rounds`, the last one `7n` on) and the
running products (of the `35` at `zc_cprod`).
`vtZt_inBuf`: those of `rate[6]@45 ..< ret` read `claim_pool` (`177` words).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

/-- The inlined grind's loads: through `gcPtrs`, at offset `0`. -/
theorem zGc_loads : zGc.all (fun s ↦ match s with
    | .atom (.load _ p off) => decide (off = 0 ∧ p ∈ gcPtrs 2 (val% «verify_tables» "wins[0]"))
    | _ => true) = true := by
  decide +kernel

/-- **The loads of `g_zc_n ..< x@9`** read the nonce, the grind's tables, the records and the
running products. -/
theorem vtZ_inBuf {rd : Reader} {w : ℕ → E} {args : List E} (hl : args.length = 21) {n : ℕ}
    (hwn : w (val% «verify_tables» "g_zc_n") = gen ^ n) (hn34 : n ≤ 34) {bufs : List (E × ℕ)}
    (bN : InBuf (vtσ rd w args) bufs (.n (val% «verify_tables» "cursor@4")) 1)
    (bG : ∀ p ∈ gcPtrs 2 (val% «verify_tables» "wins[0]"), InBuf (vtσ rd w args) bufs p 0)
    (bR : (w (val% «verify_tables» "zc_rounds"), 245) ∈ bufs) (bC : (w (val% «verify_tables» "zc_cprod"), 35) ∈ bufs) :
    LoadsInBuf (vtσ rd w args) bufs ((vtPre.drop (pos% «verify_tables» "g_zc_n")).take (span% «verify_tables» "g_zc_n" "x@9")) := by
  have g0 := vt_goodL (rd := rd) (w := w) hl (pos% «verify_tables» "g_zc_n")
    [.atom (.hint (.witness "zc_tau_max" (.stack [.n (val% «verify_tables» "g_zc_n")])))] (by decide +kernel)
  have g1 := vt_goodL (rd := rd) (w := w) hl (pos% «verify_tables» "zc_rounds") [.atom (.hint (.alloc (.n (val% «verify_tables» "zc_rounds")) 245))]
    (by decide +kernel)
  have g2 := vt_goodL (rd := rd) (w := w) hl (pos% «verify_tables» "zc_cprod") [.atom (.hint (.alloc (.n (val% «verify_tables» "zc_cprod")) 35))]
    (by decide +kernel)
  have g3 := vt_goodL (rd := rd) (w := w) hl (pos% «verify_tables» "zc_last~0") [.atom (.mul (.n (val% «verify_tables» "zc_last~0")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "g_zc_n"))),
    .atom (.mul (.n (val% «verify_tables» "zc_last~1")) (.n (val% «verify_tables» "zc_last~0")) (.n (val% «verify_tables» "g_zc_n"))), .atom (.mul (.n (val% «verify_tables» "zc_last~2")) (.n (val% «verify_tables» "zc_last~1")) (.n (val% «verify_tables» "zc_last~1"))),
    .atom (.mul (.n (val% «verify_tables» "zc_last~3")) (.n (val% «verify_tables» "zc_last~2")) (.n (val% «verify_tables» "g_zc_n"))), .atom (.mul (.n (val% «verify_tables» "zc_last")) (.n (val% «verify_tables» "zc_rounds")) (.n (val% «verify_tables» "zc_last~3")))]
    (by decide +kernel)
  have e := stmtsEqb_sound zBlk_at
  have hlen : zBlk.length = span% «verify_tables» "g_zc_n" "x@9" := by decide +kernel
  rw [← hlen, ← e]
  generalize vtσ rd w args = σ at *
  simp only [GoodL, GoodS, Good, fixNe, List.forall_mem_cons, Nat.reduceLT, and_true,
    ↓reduceIte] at g0 g1 g2 g3
  obtain ⟨m22, m23, m24, m25, m26⟩ := g3
  have v2589 : σ (.n (val% «verify_tables» "zc_rounds")) = w (val% «verify_tables» "zc_rounds") := g1
  have v2603 : σ (.n (val% «verify_tables» "zc_last")) = w (val% «verify_tables» "zc_rounds") * gen ^ (7 * n) := by
    rw [m26, m25, m24, m23, m22, g0.1, hwn, v2589]; ring
  have hR : ∀ k < 7, InBuf σ bufs (.n (val% «verify_tables» "zc_rounds")) k := fun k hk => ⟨_, bR, 0, by rw [v2589]; simp,
    by omega⟩
  have hN : ∀ k < 7, InBuf σ bufs (.n (val% «verify_tables» "zc_last")) k := fun k hk => ⟨_, bR, 7 * n, v2603, by omega⟩
  intro d p off hm
  simp only [zBlk, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · simp only [zBlkA, List.mem_cons, Stmt.atom.injEq, Atom.load.injEq, reduceCtorEq, false_or,
      or_false, List.not_mem_nil] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    exact bN
  · have := List.all_eq_true.mp zGc_loads _ hm
    simp only [decide_eq_true_eq] at this
    obtain ⟨rfl, hp⟩ := this
    exact bG p hp
  · simp only [zBlkC, List.mem_cons, Stmt.atom.injEq, Atom.load.injEq, reduceCtorEq, false_or,
      or_false, List.not_mem_nil] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩
    all_goals first
      | exact hR _ (by norm_num)
      | exact hN _ (by norm_num)
      | exact ⟨_, bC, 0, by rw [g2]; simp, by omega⟩

/-- **The loads of `rate[6]@45 ..< ret`** read `claim_pool`. -/
theorem vtZt_inBuf {rd : Reader} {w : ℕ → E} {args : List E} {bufs : List (E × ℕ)}
    (b15 : (vtσ rd w args (.n (val% «verify_tables» "claim_pool")), 177) ∈ bufs) :
    LoadsInBuf (vtσ rd w args) bufs ((vtPre.drop (pos% «verify_tables» "rate[6]@45")).take (span% «verify_tables» "rate[6]@45" "ret")) := by
  have e := stmtsEqb_sound zTail_at
  have hlen : zTail.length = span% «verify_tables» "rate[6]@45" "ret" := by decide +kernel
  rw [← hlen, ← e]
  intro d p off hm
  simp only [zTail, List.mem_cons, Stmt.atom.injEq, Atom.load.injEq, reduceCtorEq, false_or,
    or_false, List.not_mem_nil] at hm
  rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    exact vt_inBuf_direct b15 (by norm_num)

end
end LeanVM.Guest.B1.Tables
