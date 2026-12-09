/-
  LeanVM.Guest.B1.Tables.VtC.ZInBuf

  Where `verify_tables`' statements `g_zc_n ..< zc_peq`'s call and `nxt[0]@51 ..< ret` load: the
  nonce in the stream, the window tables, the rounds' records, the running products, `claim_pool`.
-/

module

import LeanVM.Guest.B1.Tables.VtC.InBuf
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
public import LeanVM.Guest.B1.Tables.VtC.Hon
public import LeanVM.Guest.B1.Tables.VtC.ZSetup
import LeanVM.Guest.B1.Tables.VtC.ZBase
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The loads, inside buffers

`vtZ_inBufX`, `vtZ_inBuf`: the loads of `g_zc_n ..< zc_peq`'s call, `n ≤ 34`, read the nonce (a stream word),
the window tables (`2^11` words at `tabs`, `ξ`'s grind check), the records (`3(n + 1)` of the
`105` words of `zc_rounds`, the last one `3n` on) and the running products (of the `35` of
`zc_cprod`). `vtZt_inBuf`: those of `nxt[0]@51 ..< ret` read `claim_pool` (`198` words).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

/-- Every load of `ξ`'s grind check reads at offset `0` through one of its table pointers. -/
theorem zG_loads : zG.all (fun s ↦ match s with
    | .atom (.load _ p off) => off == 0 && (gcPtrs vtXiBits (val% «verify_tables» "wins[0]")).contains p
    | _ => true) = true := by
  decide +kernel

/-- A block's loads, as a property of its statements. -/
theorem loadsInBuf_of_forall {σ : Val} {bufs : List (E × ℕ)} {blk : List Stmt}
    (h : ∀ s ∈ blk, ∀ d p off, s = .atom (.load d p off) → InBuf σ bufs p off) :
    LoadsInBuf σ bufs blk := fun d p off hm ↦ h _ hm d p off rfl

/-- **The loads of `g_zc_n ..< zc_peq`'s call** read the nonce, the window tables and the running products, or
the records' first three words through the records' pointer `zc_rounds` or the last record's `zc_last`. -/
theorem vtZ_inBufX {rd : Reader} {w : ℕ → E} {args : List E} (hl : args.length = 18) {n : ℕ}
    (hwn : w (val% «verify_tables» "g_zc_n") = gen ^ n) {bufs : List (E × ℕ)}
    (bC : (w (val% «verify_tables» "zc_cprod"), 35) ∈ bufs)
    (bS : InBuf (vtσ rd w args) bufs (.n (val% «verify_tables» "cursor@4")) 1)
    (bT : ∃ q ∈ bufs, ∃ j : ℕ, vtσ rd w args (.n (val% «verify_tables» "tabs")) = q.1 * gen ^ j ∧ j + 2 ^ 11 ≤ q.2)
    (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2)
    (ht : WinTabs rd (vtσ rd w args (.n (val% «verify_tables» "tabs"))))
    (hwin : ∀ j ≤ gcW vtXiBits, w ((val% «verify_tables» "wins[0]") + j) = gcWin vtXiBits (w (val% «verify_tables» "nxt[1]@3")) j) :
    vtσ rd w args (.n (val% «verify_tables» "zc_rounds")) = w (val% «verify_tables» "zc_rounds") ∧
      vtσ rd w args (.n (val% «verify_tables» "zc_last")) =
        w (val% «verify_tables» "zc_rounds") * gen ^ (3 * n) ∧
      ∀ s ∈ (vtPre.drop (pos% «verify_tables» "g_zc_n")).take 129, ∀ d p off, s = .atom (.load d p off) →
        InBuf (vtσ rd w args) bufs p off ∨
          ((p = .n (val% «verify_tables» "zc_rounds") ∨ p = .n (val% «verify_tables» "zc_last")) ∧
            off ≤ 2) := by
  have gA : GoodL rd w (vtσ rd w args) zA := vt_goodL hl _ zA zA_at
  have gC : GoodL rd w (vtσ rd w args) zC := vt_goodL hl _ zC zC_at
  have hgi : ∀ s ∈ zG, GoodS rd vtSL w (vtσ rd w args) s := fun s hs ↦ by
    have := vt_goodS (rd := rd) (w := w) hl (vt_mem_slice zG_at hs)
    rwa [zG_fixNe hs] at this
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
  have hP := gcPtrs_of_good (by decide) (by decide) (by decide) hgi zG_stores hrc ht
    (by rw [h1]; exact hwin)
  have hG : ∀ s ∈ (vtPre.drop (pos% «verify_tables» "wins[0]")).take 49,
      ∀ d p off, s = .atom (.load d p off) → InBuf (vtσ rd w args) bufs p off := by
    rw [← stmtsEqb_sound zG_at]
    intro s hs d p off hsd
    subst hsd
    have hb := List.all_eq_true.mp zG_loads _ hs
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hb
    obtain ⟨rfl, hp⟩ := hb
    obtain ⟨e, he, hpe⟩ := hP p hp
    obtain ⟨q, hq, j, hj, hjq⟩ := bT
    exact ⟨q, hq, j + e, by rw [hpe, hj, mul_assoc, ← pow_add], by omega⟩
  set σ := vtσ rd w args with hσ
  have vn : σ (.n (val% «verify_tables» "g_zc_n")) = gen ^ n := gA0.1.trans hwn
  have vR : σ (.n (val% «verify_tables» "zc_rounds")) = w (val% «verify_tables» "zc_rounds") := gC19
  have vCp : σ (.n (val% «verify_tables» "zc_cprod")) = w (val% «verify_tables» "zc_cprod") := gC20
  have vL : σ (.n (val% «verify_tables» "zc_last")) = w (val% «verify_tables» "zc_rounds") * gen ^ (3 * n) := by
    rw [gC35, gC34, gC33, vn, vR]; ring
  -- the slices
  have hA : ∀ s ∈ (vtPre.drop (pos% «verify_tables» "g_zc_n")).take 39,
      ∀ d p off, s = .atom (.load d p off) → InBuf σ bufs p off ∨
        ((p = .n (val% «verify_tables» "zc_rounds") ∨ p = .n (val% «verify_tables» "zc_last")) ∧
          off ≤ 2) := by
    rw [← stmtsEqb_sound zA_at]
    intro s hs d p off hsd
    subst hsd
    simp only [zA, List.mem_cons, Stmt.atom.injEq, Atom.load.injEq, reduceCtorEq, false_or,
      or_false, List.not_mem_nil] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    exact Or.inl bS
  have hC : ∀ s ∈ (vtPre.drop (pos% «verify_tables» "zc_xi_pows[0]")).take 41,
      ∀ d p off, s = .atom (.load d p off) → InBuf σ bufs p off ∨
        ((p = .n (val% «verify_tables» "zc_rounds") ∨ p = .n (val% «verify_tables» "zc_last")) ∧
          off ≤ 2) := by
    rw [← stmtsEqb_sound zC_at]
    intro s hs d p off hsd
    subst hsd
    simp only [zC, List.mem_cons, Stmt.atom.injEq, Atom.load.injEq, reduceCtorEq, false_or,
      or_false, List.not_mem_nil] at hs
    rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    all_goals first
      | exact Or.inr ⟨Or.inl rfl, by norm_num⟩
      | exact Or.inl ⟨_, bC, 0, by rw [vCp]; simp, by omega⟩
      | exact Or.inr ⟨Or.inr rfl, by norm_num⟩
  exact ⟨vR, vL, forall_slice_join (l1 := 88) (l2 := 41)
    (forall_slice_join (l1 := 39) (l2 := 49) hA fun s hs d p off e ↦ Or.inl (hG s hs d p off e)) hC⟩

/-- **The loads of `g_zc_n ..< zc_peq`'s call** read the nonce, the window tables, the records and
the running products. -/
theorem vtZ_inBuf {rd : Reader} {w : ℕ → E} {args : List E} (hl : args.length = 18) {n : ℕ}
    (hwn : w (val% «verify_tables» "g_zc_n") = gen ^ n) (hn34 : n ≤ 34) {bufs : List (E × ℕ)}
    (bR : (w (val% «verify_tables» "zc_rounds"), 105) ∈ bufs) (bC : (w (val% «verify_tables» "zc_cprod"), 35) ∈ bufs)
    (bS : InBuf (vtσ rd w args) bufs (.n (val% «verify_tables» "cursor@4")) 1)
    (bT : ∃ q ∈ bufs, ∃ j : ℕ, vtσ rd w args (.n (val% «verify_tables» "tabs")) = q.1 * gen ^ j ∧ j + 2 ^ 11 ≤ q.2)
    (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2)
    (ht : WinTabs rd (vtσ rd w args (.n (val% «verify_tables» "tabs"))))
    (hwin : ∀ j ≤ gcW vtXiBits, w ((val% «verify_tables» "wins[0]") + j) = gcWin vtXiBits (w (val% «verify_tables» "nxt[1]@3")) j) :
    LoadsInBuf (vtσ rd w args) bufs ((vtPre.drop (pos% «verify_tables» "g_zc_n")).take 129) := by
  obtain ⟨vR, vL, h⟩ := vtZ_inBufX hl hwn bC bS bT hrc ht hwin
  refine loadsInBuf_of_forall fun s hs d p off e ↦ (h s hs d p off e).elim id fun ⟨hp, hoff⟩ ↦ ?_
  rcases hp with rfl | rfl
  · exact ⟨_, bR, 0, by rw [vR]; simp, by omega⟩
  · exact ⟨_, bR, 3 * n, vL, by omega⟩

/-- **The loads of `nxt[0]@51 ..< ret`** read `claim_pool`. -/
theorem vtZt_inBuf {rd : Reader} {w : ℕ → E} {args : List E} {bufs : List (E × ℕ)}
    (b15 : ((vtσ rd w args (.n (val% «verify_tables» "claim_pool"))), 225) ∈ bufs) :
    LoadsInBuf (vtσ rd w args) bufs ((vtPre.drop (pos% «verify_tables» "nxt[0]@58")).take 27) := by
  have e := stmtsEqb_sound zTail_at
  have hlen : zTail.length = 27 := rfl
  rw [← hlen, ← e]
  intro d p off hm
  simp only [zTail, List.mem_cons, Stmt.atom.injEq, Atom.load.injEq, reduceCtorEq, false_or,
    or_false, List.not_mem_nil] at hm
  rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    exact vt_inBuf_direct b15 (by norm_num)

end
end LeanVM.Guest.B1.Tables
