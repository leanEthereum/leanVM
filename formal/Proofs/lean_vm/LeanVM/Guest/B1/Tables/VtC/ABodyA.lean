/-
  LeanVM.Guest.B1.Tables.VtC.ABodyA

  `verify_tables`' honest valuation up to its first tail round: the bytecode share's permutations
  evaluated, their output run the honest state, the tail rounds' data the slot sumcheck's.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.AIdent
public import LeanVM.Guest.B1.Tables.VtC.AObl
import LeanVM.Guest.B1.Tables.VtC.BGlue
import LeanVM.Guest.B1.Tables.VtC.BGlueGen
import LeanVM.Guest.B1.Fs.PlainRoundP
import LeanVM.Guest.B1.Tables.Vt.EvalsT
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables

/-!
# Up to the first tail round

`vtB_share0`: statements `selector_sums[2] ..< vtFreshEnd` (the share's three words, the second permutation and its
challenge) hold by evaluation on a memory holding the cursor's eight words.
`vt_tail_bcR`: the tail rounds' data (`VtHonest.kidsIn`) are the slot sumcheck's rounds `1 ..< 4`
(`VtHonest.bcR`). `vt_share_run`: on the stream words, the share's second permutation's run is the state
before round `1`, its challenge round `0`'s.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "σv" => vtσ rd w args

/-- **Statements `selector_sums[2] ..< vtFreshEnd`**: the share's three words read at the cursor, the second
permutation and its challenge, the first permutation's state cells `KECCAK` cells. -/
theorem vtB_share0 (hl : args.length = 17) {C : ℕ → E} (hcur : ∀ i < 8,
    LoadHolds rd (σv (.n (val% «verify_tables» "cursor@1"))) i (C i))
    (hst : ∀ k < 5, (σv (.n ((val% «verify_tables» "nxt[8]@1") + k))).limb 2 = 0) :
    ∀ s ∈ (vtPre.drop (pos% «verify_tables» "selector_sums[2]")).take (vtFreshEnd - pos% «verify_tables» "selector_sums[2]"),
    VSH (coreProgram.Rel rd) rd σv s := by
  have f6 := vtc_fsNext (rd := rd) (wo := w) hl (cur := .n
      (val% «verify_tables» "cursor@1")) (off := 5) (b := (val% «verify_tables» "x@6")) (pos := (pos% «verify_tables» "x@6"))
    (by decide +kernel) (by decide +kernel) (hcur 5 (by norm_num))
  have f7 := vtc_fsNext (rd := rd) (wo := w) hl (cur := .n
      (val% «verify_tables» "cursor@1")) (off := 6) (b := (val% «verify_tables» "x@7")) (pos := (pos% «verify_tables» "x@7"))
    (by decide +kernel) (by decide +kernel) (hcur 6 (by norm_num))
  have f8 := vtc_fsNext (rd := rd) (wo := w) hl (cur := .n
      (val% «verify_tables» "cursor@1")) (off := 7) (b := (val% «verify_tables» "x@8")) (pos := (pos% «verify_tables» "x@8"))
    (by decide +kernel) (by decide +kernel) (hcur 7 (by norm_num))
  have hpk : ∀ b ∈ [(val% «verify_tables» "x@5"), (val% «verify_tables» "x@6"), (val% «verify_tables» "x@7"), (val% «verify_tables» "x@8")], (σv (.n (b + 6))).limb 2 = 0 ∧ (σv (.n (b + 8))).limb 2 = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl | rfl | rfl)
    · exact vtc_packTop hl (x := .n (val% «verify_tables» "x@5")) (b := (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s1.i0:fs_next.s1.i0:fs_pack.s0.i0:top_limb.s1#0")) (t := dsObserve) (pos := (pos% «verify_tables» "x@5") + 1) (by simp) (by decide +kernel)
    · exact vtc_packTop hl (x := .n (val% «verify_tables» "x@6")) (b := (val% «verify_tables» "s29.u0.s1.i0:fs_next.s1.i0:fs_pack.s0.i0:top_limb.s1#0")) (t := dsObserve) (pos := (pos% «verify_tables» "x@6") + 1) (by simp) (by decide +kernel)
    · exact vtc_packTop hl (x := .n (val% «verify_tables» "x@7")) (b := (val% «verify_tables» "s29.u1.s1.i0:fs_next.s1.i0:fs_pack.s0.i0:top_limb.s1#0")) (t := dsObserve) (pos := (pos% «verify_tables» "x@7") + 1) (by simp) (by decide +kernel)
    · exact vtc_packTop hl (x := .n (val% «verify_tables» "x@8")) (b := (val% «verify_tables» "s29.u2.s1.i0:fs_next.s1.i0:fs_pack.s0.i0:top_limb.s1#0")) (t := dsObserve) (pos := (pos% «verify_tables» "x@8") + 1) (by simp) (by decide +kernel)
  have hk : ∀ v ∈ [.n (val% «verify_tables» "rate[0]@2"), .n (val% «verify_tables» "rate[1]@2"),
      .n (val% «verify_tables» "rate[2]@2"), .n (val% «verify_tables» "rate[3]@2"),
      .n (val% «verify_tables» "rate[4]@2"), .n (val% «verify_tables» "rate[5]@2"),
      .n (val% «verify_tables» "rate[6]@2"), .n (val% «verify_tables» "rate[7]@2"),
      .n (val% «verify_tables» "nxt[8]@1"), .n (val% «verify_tables» "nxt[9]@1"),
      .n (val% «verify_tables» "nxt[10]@1"), .n (val% «verify_tables» "nxt[11]@1"),
          .n (val% «verify_tables» "nxt[12]@1")], (σv v).limb 2 = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact (hpk (val% «verify_tables» "x@5") (by simp)).1
    · exact (hpk (val% «verify_tables» "x@5") (by simp)).2
    · exact (hpk (val% «verify_tables» "x@6") (by simp)).1
    · exact (hpk (val% «verify_tables» "x@6") (by simp)).2
    · exact (hpk (val% «verify_tables» "x@7") (by simp)).1
    · exact (hpk (val% «verify_tables» "x@7") (by simp)).2
    · exact (hpk (val% «verify_tables» "x@8") (by simp)).1
    · exact (hpk (val% «verify_tables» "x@8") (by simp)).2
    · exact hst 0 (by norm_num)
    · exact hst 1 (by norm_num)
    · exact hst 2 (by norm_num)
    · exact hst 3 (by norm_num)
    · exact hst 4 (by norm_num)
  have hz : σv (.n vtZ) = 0 ∧ σv (.n (vtZ + 1)) = 0 :=
    ⟨(vt_constAt hl (pos% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#1[1]") (by decide +kernel)).trans word_zero, (vt_constAt hl (pos% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#1[2]") (by decide +kernel)).trans word_zero⟩
  refine forall_slice_join (a := pos% «verify_tables» "selector_sums[2]") (l1 := 34) (l2 := 5)
    (vtB_glue_1660 hl hcur (f6.1 _ (by simp [fsNextT, fsPackT])) (f7.1 _ (by simp [fsNextT, fsPackT]))
      (f8.1 _ (by simp [fsNextT, fsPackT])))
    (vt_blockR hl ((pos% «verify_tables» "selector_sums[2]") + 34) 5 [.atom (.keccak ([.n (val% «verify_tables» "rate[0]@2"), .n (val% «verify_tables» "rate[1]@2"),
    .n (val% «verify_tables» "rate[2]@2"), .n (val% «verify_tables» "rate[3]@2"), .n (val% «verify_tables» "rate[4]@2"),
    .n (val% «verify_tables» "rate[5]@2"), .n (val% «verify_tables» "rate[6]@2"), .n (val% «verify_tables» "rate[7]@2"),
      .n (val% «verify_tables» "nxt[8]@1"), .n (val% «verify_tables» "nxt[9]@1"), .n (val% «verify_tables» "nxt[10]@1"),
          .n (val% «verify_tables» "nxt[11]@1"),
          .n (val% «verify_tables» "nxt[12]@1")] ++ zeroSlots vtZ) (vRun (val% «verify_tables» "nxt[0]@2") 13) fsFlags)] (by decide +kernel)
      fun s hs _ ↦ ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst hs
  exact vtB_keccakAt hl ((pos% «verify_tables» "selector_sums[2]") + 35) (by decide +kernel) rfl rfl hz hk

end

/-! ## The slot sumcheck's tail -/

section
variable (H : VtHonest) (B : VtBases) (fs : FnId → ℕ)

theorem bcR_fst (j : ℕ) : (H.bcR (j + 1)).1 = ⟨(H.bcR (j + 1)).1.state, []⟩ := rfl

/-- **The tail rounds' data are the slot sumcheck's rounds `1 ..< 4`.** -/
theorem vt_tail_bcR (k : ℕ) :
    (H.kidsIn0 B fs).tailSC k = ((H.bcR (k + 1)).1.state, (H.bcR (k + 1)).2) ∧
      (H.kidsIn0 B fs).tailSq k = ((H.bcR (k + 1)).1.absorbAll
        [(bcWs H.bcW).getD (2 * (k + 1)) 0, (bcWs H.bcW).getD (2 * (k + 1) + 1) 0] dsObserve).squeeze := by
  have hc : ∀ j, (H.kidsIn0 B fs).c0 j = (bcWs H.bcW).getD (2 * (j + 1)) 0 ∧
      (H.kidsIn0 B fs).c2 j = (bcWs H.bcW).getD (2 * (j + 1) + 1) 0 := fun j ↦ by
    simp only [VtKidsIn.c0, VtKidsIn.c2, VtHonest.kidsIn0, VtHonest.kidsIn, List.getD_eq_getElem?_getD,
      List.getElem?_drop]
    constructor <;> congr 2 <;> omega
  induction k with
  | zero =>
    refine ⟨rfl, ?_⟩
    simp only [VtKidsIn.tailSq, (hc 0).1, (hc 0).2]
    rfl
  | succ k ih =>
    have e1 : (H.kidsIn0 B fs).tailSC (k + 1) =
        (((H.kidsIn0 B fs).tailSq k).2.state, (H.kidsIn0 B fs).c0 k + ((H.kidsIn0 B fs).tailSq k).1 *
          (((H.kidsIn0 B fs).tailSC k).2 + (1 + ((H.kidsIn0 B fs).tailSq k).1) * (H.kidsIn0 B fs).c2 k)) := rfl
    have e2 : (H.kidsIn0 B fs).tailSC (k + 1) = ((H.bcR (k + 1 + 1)).1.state, (H.bcR (k + 1 + 1)).2) := by
      rw [e1, ih.2, ih.1, (hc k).1, (hc k).2, plain_eval]
      rfl
    refine ⟨e2, ?_⟩
    simp only [VtKidsIn.tailSq, e2, (hc (k + 1)).1, (hc (k + 1)).2]
    rfl

/-- Tail round `k`'s challenge is round `k + 1`'s. -/
theorem vt_tail_ch (k : ℕ) :
    ((H.kidsIn0 B fs).tailSq k).1 = bcCh (bcS0 H.s1 H.bcW) H.share (bcWs H.bcW) (k + 1) := by
  rw [(vt_tail_bcR H B fs k).2]
  rfl

end

/-! ## The share's run -/

/-- **The share's second permutation's run is the state before the slot sumcheck's round `1`**, and its
challenge round `0`'s, on the stream's words from a state with `H.S`'s capacity. -/
theorem vt_share_run {H : VtHonest} (h : H.OkR) {rd : Reader} {σ : Val} (hs : VtHS 0 vtFreshEnd rd σ)
    {S₀ : KeccakState} (hS₀ : capOf S₀ = capOf H.S) (ht : PtrOf rd (σ (.n 0)) S₀)
    (hcur : ReadsAt rd (σ (.n 1)) (H.xs5 ++ H.bcW)) :
    σ (.n (val% «verify_tables» "challenge@1")) = bcCh (bcS0 H.s1 H.bcW) H.share (bcWs H.bcW) 0 ∧
      RunOf σ (vRun (val% «verify_tables» "nxt[0]@2") 13) (H.bcR 1).1.state ∧
      vtFreshWords σ = H.xs5 ++ H.bcW.take 3 := by
  obtain ⟨hr, hc, hrun⟩ := vt_freshR hs ht
  have hw : vtFreshWords σ = H.xs5 ++ H.bcW.take 3 := by
    have hl8 : (H.xs5 ++ H.bcW.take 3).length = 8 := by simp [h.hx5, h.hbcW]
    apply List.ext_getElem (by simp [vtFreshWords, hl8])
    intro i h1 h2
    have a := (hr i h1).2
    have b := (hcur i (by simp [h.hx5, h.hbcW] at h2 ⊢; omega)).2
    rw [b] at a
    have e : (H.xs5 ++ H.bcW)[i]'(by simp [h.hx5, h.hbcW] at h2 ⊢; omega) = (H.xs5 ++ H.bcW.take 3)[i] := by
      simp only [List.getElem_append, List.getElem_take]
    rw [← e]
    exact (Option.some.inj a).symm
  have hsim : (vtFreshFs S₀ σ).Sim (H.s0.absorbAll (H.xs5 ++ H.bcW.take 3) dsObserve) := by
    rw [vtFreshFs, hw]
    exact Fs.Sim.absorbAll (s := ⟨S₀, []⟩) (t := H.s0) ⟨hS₀, rfl⟩ _ _
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, hb⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9, H.bcW = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] := by
    match H.bcW, h.hbcW with
    | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, rfl⟩
  have hsq : (vtFreshFs S₀ σ).squeeze = ((bcS0 H.s1 H.bcW).absorbAll
      [(bcWs H.bcW).getD 0 0, (bcWs H.bcW).getD 1 0] dsObserve).squeeze := by
    rw [hsim.squeeze]
    congr 1
    simp only [bcS0, bcWs, VtHonest.s1, Fs.absorbAll, List.foldl_append, hb]
    rfl
  refine ⟨hc.trans (by rw [hsq]; rfl), ?_, hw⟩
  rw [hsq] at hrun
  exact hrun

end
end LeanVM.Guest.B1.Tables
