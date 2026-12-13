/-
  Guest.Functions.Tables.VerifyTablesComplete.ABodyA

  `verify_tables`' honest valuation up to its first tail round: the bytecode share's permutations
  evaluated, their output run the honest state, the tail rounds' data the slot sumcheck's.
-/

module

public import Guest.Functions.Tables.VerifyTablesComplete.AIdent
public import Guest.Functions.Tables.VerifyTablesComplete.AObl
import Guest.Functions.Tables.VerifyTablesComplete.BGlue
import Guest.Functions.FiatShamir.TailRoundP
import Guest.ValRef
import Guest.Data.ValNames.verify_tables

/-!
# Up to the first tail round

`vtShareRest`, `vtB_share0`: statements `1598 ..< 1628` (the share's two permutations and the reads they
absorb) hold by evaluation on a memory holding `fs0`'s capacity cells and the cursor's words `4 ..< 7`.
`vt_tail_bcR`: the tail rounds' data (`VtHonest.kidsIn`) are the slot sumcheck's rounds `1 ..< 4`
(`VtHonest.bcR`). `vt_share_run`: on the stream words, the share's second permutation's run is the state
before round `1`, its challenge round `0`'s.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions.ForwardEval
open Common.Transcript
open Common Common.Parameters

@[expose] public section

/-- The statements of `1598 ..< 1628` evaluation does not settle. -/
noncomputable def vtShareRest : List Stmt := [
    .atom (.load (.n 1537) (.n 0) 8), .atom (.load (.n 1538) (.n 0) 9), .atom (.load (.n 1539) (.n 0) 10),
    .atom (.load (.n 1540) (.n 0) 11), .atom (.load (.n 1541) (.n 0) 12),
    .atom (.keccak ([.n 823, .n 824, .n 827, .n 828, .n 1149, .n 1150, .n 1163, .n 1164, .n 1537, .n 1538,
      .n 1539, .n 1540, .n 1541] ++ zeroSlots 1543) (vRun 1547 13) fsFlags),
    .atom (.load (.n 1560) (.n 1) 4), .atom (.load (.n 1564) (.n 1) 5), .atom (.load (.n 1568) (.n 1) 6),
    .atom (.keccak ([.n 1561, .n 1562, .n 1565, .n 1566, .n 1572, .n 1573, .n 1574, .n 1575, .n 1555, .n 1556,
      .n 1557, .n 1558, .n 1559] ++ zeroSlots 1543) (vRun 1576 13) fsFlags)]

theorem vtShareRest_eq : stmtsEqb (((vtAt 1598).take 30).filter (fun s ↦ !autoB s)) vtShareRest = true := by
  decide +kernel

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "σv" => vtσ rd w args

/-- **Statements `1598 ..< 1628`**: `fs0`'s capacity cells and the cursor's words `4 ..< 7` read. -/
theorem vtB_share0 (hl : args.length = 18) (hcap : ∀ i < 5, ∃ v, LoadHolds rd (σv (.n 0)) (8 + i) v)
    (hc : ∀ i < 3, ∃ v, LoadHolds rd (σv (.n 1)) (4 + i) v) :
    ∀ s ∈ (vtPre.drop 1598).take 30, VSH (coreProgram.Rel rd) rd σv s := by
  have hz : σv (.n 1543) = 0 ∧ σv (.n (1543 + 1)) = 0 :=
    ⟨(vt_constAt hl 1606 (by decide +kernel)).trans word_zero, (vt_constAt hl 1607 (by decide +kernel)).trans word_zero⟩
  refine vt_blockR hl 1598 30 vtShareRest vtShareRest_eq fun s hs _ ↦ ?_
  simp only [vtShareRest, List.mem_cons, List.not_mem_nil, or_false] at hs
  obtain ⟨v0, h0⟩ := hcap 0 (by norm_num)
  obtain ⟨v1, h1⟩ := hcap 1 (by norm_num)
  obtain ⟨v2, h2⟩ := hcap 2 (by norm_num)
  obtain ⟨v3, h3⟩ := hcap 3 (by norm_num)
  obtain ⟨v4, h4⟩ := hcap 4 (by norm_num)
  obtain ⟨u0, c0⟩ := hc 0 (by norm_num)
  obtain ⟨u1, c1⟩ := hc 1 (by norm_num)
  obtain ⟨u2, c2⟩ := hc 2 (by norm_num)
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (vt_readAt hl 1600 (by decide +kernel) (by decide +kernel) h0).2
  · exact (vt_readAt hl 1601 (by decide +kernel) (by decide +kernel) h1).2
  · exact (vt_readAt hl 1602 (by decide +kernel) (by decide +kernel) h2).2
  · exact (vt_readAt hl 1603 (by decide +kernel) (by decide +kernel) h3).2
  · exact (vt_readAt hl 1604 (by decide +kernel) (by decide +kernel) h4).2
  · exact vtB_keccakAt hl 1610 (by decide +kernel) rfl rfl hz
  · exact (vt_readAt hl 1611 (by decide +kernel) (by decide +kernel) c0).2
  · exact (vt_readAt hl 1615 (by decide +kernel) (by decide +kernel) c1).2
  · exact (vt_readAt hl 1619 (by decide +kernel) (by decide +kernel) c2).2
  · exact vtB_keccakAt hl 1627 (by decide +kernel) rfl rfl hz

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
      rw [e1, ih.2, ih.1, (hc k).1, (hc k).2, tail_eval]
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
theorem vt_share_run {H : VtHonest} (h : H.OkR) {rd : Reader} {σ : Val} (hs : VtHS 0 1628 rd σ)
    {S₀ : KeccakState} (hS₀ : capOf S₀ = capOf H.S) (ht : PtrOf rd (σ (.n 0)) S₀)
    (hcur : ReadsAt rd (σ (.n 1)) (H.xs4 ++ H.bcW)) :
    σ (.n 1576) = bcCh (bcS0 H.s1 H.bcW) H.share (bcWs H.bcW) 0 ∧ RunOf σ (vRun 1576 13) (H.bcR 1).1.state ∧
      vtFreshWords σ = H.xs4 ++ H.bcW.take 3 := by
  obtain ⟨hr, hc, hrun⟩ := vt_freshR hs ht
  have hw : vtFreshWords σ = H.xs4 ++ H.bcW.take 3 := by
    have hl7 : (H.xs4 ++ H.bcW.take 3).length = 7 := by simp [h.hx4, h.hbcW]
    apply List.ext_getElem (by simp [vtFreshWords, hl7])
    intro i h1 h2
    have a := (hr i h1).2
    have b := (hcur i (by simp [h.hx4, h.hbcW] at h2 ⊢; omega)).2
    rw [b] at a
    have e : (H.xs4 ++ H.bcW)[i]'(by simp [h.hx4, h.hbcW] at h2 ⊢; omega) = (H.xs4 ++ H.bcW.take 3)[i] := by
      simp only [List.getElem_append, List.getElem_take]
    rw [← e]
    exact (Option.some.inj a).symm
  have hsim : (vtFreshFs S₀ σ).Sim (H.s0.absorbAll (H.xs4 ++ H.bcW.take 3) dsObserve) := by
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
end LeanVM.Guest.Functions.Tables
