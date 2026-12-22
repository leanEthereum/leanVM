/-
  LeanVM.Guest.B1.Tables.VtC.AIdent

  `verify_tables`' permutations' outputs from the statements before them: the batching
  challenge's and the public input's challenge's.
-/

module

public import LeanVM.Guest.B1.Tables.Vt.Fresh
public import LeanVM.Guest.B1.Tables.Vt.ZcRun
public import LeanVM.Guest.B1.Tables.Vt.Pi
public import LeanVM.Guest.B1.Tables.VtC.Hon
import LeanVM.Guest.B1.Fs.Templates
import LeanVM.Guest.B1.Common.Run
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import Mathlib.Tactic.IntervalCases

/-!
# The permutations' outputs, forward

`VtHS lo hi rd σ`: every block of `verify_tables`' statements within `lo ..< hi` holds (`VtH` restricted);
`VtHS.of_vsh`: from the statements' `VSH`. The soundness lemmas read a permutation's output run from
its `frameAddr`; here it is read from its `KECCAK` alone (`RunOf`), so that the memory holding the run is
a consequence: `vt_freshR` (the stream's first words and the batching challenge's permutation and
challenge, statements before `vtXiHi`), `vt_piR` (the public input's challenge's, from the window and the
last permutation).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

/-- Every block of statements within `lo ..< hi` holds. -/
def VtHS (lo hi : ℕ) (rd : Reader) (σ : Val) : Prop :=
  ∀ (n : ℕ) (blk : List Stmt), stmtsEqb blk ((vtPre.drop n).take blk.length) = true → lo ≤ n →
    n + blk.length ≤ hi → ∃ kret : List E → Prop, Stmt.HoldsList (coreProgram.Rel rd) rd σ blk True kret

section
variable {rd : Reader} {σ : Val} {lo hi : ℕ}

theorem VtHS.sliceAt (h : VtHS lo hi rd σ) (n : ℕ) (blk : List Stmt)
    (heq : stmtsEqb blk ((vtAt n).take blk.length) = true) (hr : lo ≤ n ∧ n + blk.length ≤ hi := by native_decide) :
    ∃ kret : List E → Prop, Stmt.HoldsList (coreProgram.Rel rd) rd σ blk True kret :=
  h n blk (vtPre_drop n ▸ heq) hr.1 hr.2

theorem VtHS.atomAt (h : VtHS lo hi rd σ) (n : ℕ) (a : Atom)
    (heq : stmtsEqb [.atom a] ((vtAt n).take 1) = true) (hr : lo ≤ n ∧ n + 1 ≤ hi := by native_decide) :
    a.Holds rd σ := by
  obtain ⟨_, hs⟩ := h.sliceAt n [.atom a] heq hr
  exact hs.1

/-- **The blocks within a range hold** when each of its statements does. -/
theorem VtHS.of_vsh (h : ∀ s ∈ (vtPre.drop lo).take (hi - lo), VSH (coreProgram.Rel rd) rd σ s) :
    VtHS lo hi rd σ := by
  intro n blk heq hlo hhi
  have e := stmtsEqb_sound heq
  have hsub : ∀ s ∈ blk, s ∈ (vtPre.drop lo).take (hi - lo) ∧ s ∈ vtPre := fun s hs ↦ by
    rw [e] at hs
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hs
    simp only [List.length_take, List.length_drop] at hi'
    simp only [List.getElem_take, List.getElem_drop]
    refine ⟨List.mem_iff_getElem.mpr ⟨n + i - lo, by simp; omega, by simp [show lo + (n + i - lo) = n + i by omega]⟩,
      List.getElem_mem _⟩
  refine ⟨fun _ ↦ True, holdsList_of_vsh blk (List.all_eq_true.mpr fun s hs ↦
    List.all_eq_true.mp vt_iteOk s (hsub s hs).2) (fun s hs ↦ h s (hsub s hs).1) trivial⟩

theorem vt_padRunS (h : VtHS lo hi rd σ)
    (hr : lo ≤ (pos% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#1") ∧ (pos% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#1") + (padRunT (vtZ - 1)).length ≤ hi) :
    PadRunOk σ (vtZ - 1) := by
  obtain ⟨_, hp⟩ := h.sliceAt (pos% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#1") (padRunT (vtZ - 1)) (by native_decide) hr
  exact ((holds_padRunT _ _ _).mp hp).1

end

/-! ## The batching challenge -/

/-- The batching challenge's statements: its permutation to its challenge. -/
abbrev vtXiLo : ℕ := pos% «verify_tables» "nxt[0]@2"
abbrev vtXiHi : ℕ := (pos% «verify_tables» "challenge@1~0") + 3

/-- **The bus's first stream words and the batching challenge**, from the pointer `fs0` naming `S0`:
the challenge is the squeeze after the six words, its permutation's run a run of the state after it. -/
theorem vt_freshR {rd : Reader} {σ : Val} (h : VtHS 0 (pos% «verify_tables» "g_zc_n") rd σ)
    (h2 : VtHS vtXiLo vtXiHi rd σ) {S0 : KeccakState}
    (ht : PtrOf rd (σ (.n (val% «verify_tables» "sp@1"))) S0) :
    ReadsAt rd (σ (.n (val% «verify_tables» "cursor@1"))) (vtFreshWords σ) ∧
      σ (.n (val% «verify_tables» "challenge@1")) = (vtFreshFs S0 σ).squeeze.1 ∧
      RunOf σ (vRun (val% «verify_tables» "nxt[0]@2") 13) (vtFreshFs S0 σ).squeeze.2.state := by
  obtain ⟨_, f0⟩ := h.sliceAt (pos% «verify_tables» "x@1") (fsNextT (.n (val% «verify_tables» "cursor@1")) 0 (val% «verify_tables» "x@1"))
    (by native_decide)
  obtain ⟨_, f1⟩ := h.sliceAt (pos% «verify_tables» "x@2") (fsNextT (.n (val% «verify_tables» "cursor@1")) 1 (val% «verify_tables» "x@2"))
    (by native_decide)
  obtain ⟨_, f2⟩ := h.sliceAt (pos% «verify_tables» "x@3") (fsNextT (.n (val% «verify_tables» "cursor@1")) 2 (val% «verify_tables» "x@3"))
    (by native_decide)
  obtain ⟨_, f3⟩ := h.sliceAt (pos% «verify_tables» "x@4") (fsNextT (.n (val% «verify_tables» "cursor@1")) 3 (val% «verify_tables» "x@4"))
    (by native_decide)
  obtain ⟨_, f4⟩ := h.sliceAt (pos% «verify_tables» "x@5") (fsNextT (.n (val% «verify_tables» "cursor@1")) 4 (val% «verify_tables» "x@5"))
    (by native_decide)
  obtain ⟨_, f5⟩ := h.sliceAt (pos% «verify_tables» "x@6") (fsNextT (.n (val% «verify_tables» "cursor@1")) 5 (val% «verify_tables» "x@6"))
    (by native_decide)
  rw [holds_fsNextT] at f0 f1 f2 f3 f4 f5
  obtain ⟨⟨l0, p0⟩, -⟩ := f0
  obtain ⟨⟨l1, p1⟩, -⟩ := f1
  obtain ⟨⟨l2, p2⟩, -⟩ := f2
  obtain ⟨⟨l3, p3⟩, -⟩ := f3
  obtain ⟨⟨l4, p4⟩, -⟩ := f4
  obtain ⟨⟨l5, p5⟩, -⟩ := f5
  have hz := vt_padRunS h (by native_decide)
  -- the first permutation, from the pointer's five loads
  obtain ⟨_, hl⟩ := h.sliceAt (pos% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0")
    (stLoadT (.n (val% «verify_tables» "sp@1")) (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0")) (by native_decide)
  rw [holds_stLoadT] at hl
  have r1 := vt_rate_words (bs := [(val% «verify_tables» "x@1"), (val% «verify_tables» "x@2"), (val% «verify_tables» "x@3"), (val% «verify_tables» "x@4")])
    (by simp) (by simp) hz (by native_decide) fun b hb ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> assumption
  have r2 := vt_rate_words (bs := [(val% «verify_tables» "x@5"), (val% «verify_tables» "x@6")])
    (by simp) (by simp) hz (by native_decide) fun b hb ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> assumption
  have k1 := perm_ptr (o := (val% «verify_tables» "nxt[0]@1")) (z := vtZ) (length_rateIns (by simp)
    (by simp [length_vtCells]) _) r1 ht hl.1 (h.sliceAt (pos% «verify_tables» "nxt[0]@1") _ (by native_decide))
  have k2 := perm_next (o := (val% «verify_tables» "nxt[0]@2")) (z := vtZ) (length_rateIns (by simp)
    (by simp [length_vtCells]) _) r2 k1 (h2.sliceAt (pos% «verify_tables» "nxt[0]@2") _ (by native_decide))
  obtain ⟨_, hc⟩ := h2.sliceAt (pos% «verify_tables» "challenge@1~0")
    (challengeT (.n (val% «verify_tables» "nxt[0]@2")) (.n ((val% «verify_tables» "nxt[0]@2") + 1)) (val% «verify_tables» "challenge@1~0")) (by native_decide)
  rw [holds_challengeT] at hc
  have hF : vtFreshFs S0 σ = ⟨(⟨S0, [(val% «verify_tables» "x@1"), (val% «verify_tables» "x@2"), (val% «verify_tables» "x@3"), (val% «verify_tables» "x@4")].map fun b ↦ (σ (.n b), dsObserve)⟩ : Fs).perm,
      [(val% «verify_tables» "x@5"), (val% «verify_tables» "x@6")].map fun b ↦ (σ (.n b), dsObserve)⟩ := by
    rw [vtFreshFs, show vtFreshWords σ = [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")), σ (.n (val% «verify_tables» "x@3")),
        σ (.n (val% «verify_tables» "x@4"))] ++ [σ (.n (val% «verify_tables» "x@5")), σ (.n (val% «verify_tables» "x@6"))] from rfl,
      fs_absorbAll_append, absorbAll_short ⟨S0, []⟩ _ _ (by simp), vt_absorbAll_full (by simp),
      absorbAll_short _ _ _ (by simp)]
    rfl
  refine ⟨fun k hk => ?_, ?_⟩
  · simp only [vtFreshWords, List.length_cons, List.length_nil] at hk
    interval_cases k
    · exact l0
    · exact l1
    · exact l2
    · exact l3
    · exact l4
    · exact l5
  · rw [hF]
    simp only [Fs.squeeze]
    exact ⟨runOf_challenge k2 hc.1, k2⟩


/-! ## The public input's challenge -/

/-- The public input's challenge's statements: the last permutation to its challenge. -/
abbrev vtPiHi : ℕ := (pos% «verify_tables» "challenge@2~0") + 3

/-- **The public input's challenge's permutation's run**, from the state `S` the evaluations' first
permutation reads. -/
theorem vt_piR {rd : Reader} {σ : Val} (hF : VtF rd σ) (hz : PadRunOk σ (vtZ - 1))
    (h : VtHS vtLastAt vtPiHi rd σ) {S : KeccakState} (hc : (vtStateIn 0).map σ = capOf S) :
    σ (.n (val% «verify_tables» "challenge@2")) = (vtEvalFs S σ).squeeze.1 ∧
      RunOf σ (vRun vtLastOut 13) (vtEvalFs S σ).squeeze.2.state := by
  obtain ⟨S', hc', he⟩ := vt_evalFs hF hz hc
  obtain ⟨_, hk⟩ := h.sliceAt vtLastAt [vtLastT] vtLast_check
  rw [vtLastT] at hk
  have hl := permLimbs_of (length_vtIns (by native_decide) _) hk
  have hr : RunOf σ (vRun vtLastOut 13) (⟨S', (vtLastEvs σ).map (·, dsObserve)⟩ : Fs).perm :=
    permA_carried (by simp) (by rw [List.map_append, vt_lastRate hF hz
      (fun v hv ↦ hl v (List.mem_append_left _ hv)), hc'])
      (permHolds_of (length_vtIns (by native_decide) _) hk).1
  rw [← he] at hr
  obtain ⟨_, hch⟩ := h.sliceAt (pos% «verify_tables» "challenge@2~0")
    (challengeT (.n vtLastOut) (.n (vtLastOut + 1)) (val% «verify_tables» "challenge@2~0")) (by native_decide)
  rw [holds_challengeT] at hch
  exact ⟨runOf_challenge hr hch.1, hr⟩

end
end LeanVM.Guest.B1.Tables
