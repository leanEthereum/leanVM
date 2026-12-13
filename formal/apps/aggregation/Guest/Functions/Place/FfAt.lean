/-
  Guest.Functions.Place.FfAt

  `final_folds` complete placed by a tree of exactly its frames' words, popping nothing.
-/

module

public import Guest.Functions.Whir.FfComplete
import Guest.Functions.Place.LoopAtE
import Guest.Functions.Da.LoopsComplete
public import Guest.Functions.Digest.LoopAtP
public import Guest.Functions.Place.HelperAtP
public import Guest.Functions.Whir.DataSpec
import Guest.Functions.Da.LevelsComplete

/-!
# `final_folds`, placed exactly

At a final level of `n` queries at `queries = g^eq`, the lane's coefficients at `hs = g^ehs`, their
cells among the caller's words (`FfReg`), on memories holding every query's position and the lane's
value there in its fold cell:

* `ffPre_chk`: the loop's block is a pure block in order (`ffDefs_ssa`), an assertion and the step,
  so it has a loop helper's shape, places and pops nothing, and loads the query's position and
  fold and the coefficients;
* `ffLoop_completeAtEP`: the loop from the counter `1`, one frame per query and the tail of its
  last call;
* `final_folds_completeAtEP`: the function, its frame then the loop's words (`ffN`), popping
  nothing.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open Common.Parameters (gen)
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open LeanVM.Guest.Functions.Digest LeanVM.Guest.Functions.Whir
open Common.Parameters

@[expose] public section

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ)

/-! ## The loop's block -/

/-- The loop's block but its tail: the query's pointer and `ffDefs`, in order, then the
assertion. -/
theorem ffLoopA_eq (mu nhs hbits : ℕ) :
    ffLoopA mu nhs hbits = ([osMul 4 2 0] ++ ffDefs mu nhs hbits) ++
      [.atom (.assertEq (.n (ffC mu).2.2) (.n (ffNe mu nhs hbits).2.1))] := by
  simp [ffLoopA, ffDefs]

/-- **What the placement reads of `final_folds`' loop's block**: the next counter `x·g` and the
test `x·g + N` at its end, flat atoms placing and popping nothing, and the loads of the query's
position and fold and of the lane's coefficients. -/
theorem ffPre_chk {mu nhs hbits : ℕ} (hnhs : 0 < nhs) :
    genMulOk (atomsIn (ffLoopA mu nhs hbits ++ osLoopTailA (ffNe mu nhs hbits).2.2))
        (.n ((ffNe mu nhs hbits).2.2 + 4)) (.n 0) = true ∧
      addOf (atomsIn (ffLoopA mu nhs hbits ++ osLoopTailA (ffNe mu nhs hbits).2.2))
        (.n ((ffNe mu nhs hbits).2.2 + 2)) = some (.n ((ffNe mu nhs hbits).2.2 + 1), .n 1) ∧
      genMulOk (atomsIn (ffLoopA mu nhs hbits ++ osLoopTailA (ffNe mu nhs hbits).2.2))
        (.n ((ffNe mu nhs hbits).2.2 + 1)) (.n 0) = true ∧
      (ffLoopA mu nhs hbits ++ osLoopTailA (ffNe mu nhs hbits).2.2).all Digest.Stmt.flat = true ∧
      (ffLoopA mu nhs hbits ++ osLoopTailA (ffNe mu nhs hbits).2.2).all isAtomS = true ∧
      (atomsIn (ffLoopA mu nhs hbits ++ osLoopTailA (ffNe mu nhs hbits).2.2)).all atomUnplaced =
        true ∧
      (ffLoopA mu nhs hbits ++ osLoopTailA (ffNe mu nhs hbits).2.2).filterMap Main.Stmt.popS = [] ∧
      ∀ q ∈ (ffLoopA mu nhs hbits ++ osLoopTailA (ffNe mu nhs hbits).2.2).filterMap Stmt.loadS,
        (q.1 = .n 4 ∧ (q.2 = 0 ∨ q.2 = qFold)) ∨ (q.1 = .n 3 ∧ ∃ c < nhs, q.2 = 0 + c) := by
  obtain ⟨hD, hL⟩ := ffDefs_ssa mu nhs hbits hnhs
  have hS : SsaP 4 ([osMul 4 2 0] ++ ffDefs mu nhs hbits) (ffNe mu nhs hbits).2.2 :=
    (SsaP.mul le_rfl (by omega) (by omega) .nil).append hD
  obtain ⟨p1, p2, p3, p4⟩ := hS.plain
  rw [ffLoopA_eq]
  have hadd : ∀ x, (ffNe mu nhs hbits).2.2 ≤ x → addOf (atomsIn (([osMul 4 2 0] ++
      ffDefs mu nhs hbits) ++ [.atom (.assertEq (.n (ffC mu).2.2) (.n (ffNe mu nhs hbits).2.1))]))
      (.n x) = none := fun x hx ↦ by
    rw [atomsIn_append, addOf_append, hS.addOf_none hx]
    rfl
  have hmul : ∀ x, (ffNe mu nhs hbits).2.2 ≤ x → mulOf (atomsIn (([osMul 4 2 0] ++
      ffDefs mu nhs hbits) ++ [.atom (.assertEq (.n (ffC mu).2.2) (.n (ffNe mu nhs hbits).2.1))]))
      (.n x) = none := fun x hx ↦ by
    rw [atomsIn_append, mulOf_append, hS.mulOf_none hx]
    rfl
  obtain ⟨s1, s2, s3⟩ := loopStep_chk hadd hmul
  refine ⟨s1, s2, s3, ?_, ?_, ?_, ?_, fun q hq ↦ ?_⟩
  · rw [List.all_append, List.all_append, p2]
    rfl
  · rw [List.all_append, List.all_append, p1]
    rfl
  · rw [atomsIn_append, atomsIn_append, List.all_append, List.all_append, p3]
    rfl
  · rw [List.filterMap_append, List.filterMap_append, p4]
    rfl
  · rw [List.filterMap_append, List.filterMap_append,
      show ([Stmt.atom (.assertEq (.n (ffC mu).2.2) (.n (ffNe mu nhs hbits).2.1))]).filterMap
        Stmt.loadS = [] from rfl,
      show (osLoopTailA (ffNe mu nhs hbits).2.2).filterMap Stmt.loadS = [] from rfl,
      List.append_nil, List.append_nil] at hq
    obtain ⟨hq1, hq2⟩ := hS.loads q hq
    rcases hL q.1.idx q.2 hq2 with ⟨h4, h⟩ | ⟨h3, h⟩
    · exact Or.inl ⟨by rw [hq1, h4], h⟩
    · exact Or.inr ⟨by rw [hq1, h3], h⟩

/-- **The cells `final_folds` reads lie in `Rg`**: every query's position and fold, in the queries'
buffer at word `eq`, and the lane's `nhs` coefficients at word `ehs`. -/
def FfReg (Rg : ℕ → Prop) (eq ehs n nhs : ℕ) : Prop :=
  (∀ s < n, Rg (eq + s) ∧ Rg (eq + s + qFold)) ∧ ∀ c < nhs, Rg (ehs + c)

/-- **The loop's block at the counter `g^j`**, popping nothing. -/
theorem ff_blocks {mu nhs hbits : ℕ} {fn : Fn} (hps : fn.params = osParams 4)
    (hpre : loopPre fn = ffLoopA mu nhs hbits ++ osLoopTailA (ffNe mu nhs hbits).2.2)
    (hnhs : 1 ≤ nhs) (hb : hbits ≤ mu + 1) {hsv : List E} (hlen : hsv.length = nhs) {κ : ℕ}
    {Lin : Layout} {eq ehs n : ℕ} {Pos : ℕ → E}
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin → (∀ s < n, LoadHolds rd (ofK (addressOfIndex eq)) s (Pos s)) ∧
      (∀ s < n, LoadHolds rd (ofK (addressOfIndex eq)) (qFold + s)
        (ffVal mu nhs hbits hsv (Pos s))) ∧
      ∀ c < nhs, LoadHolds rd (ofK (addressOfIndex ehs)) c (hsv.getD c 0))
    (hreg : FfReg (RegionL Lin) eq ehs n nhs) :
    ∀ j < n, LoopBlockInP κ fn Lin j (gen ^ n)
      [ofK (addressOfIndex eq), ofK (addressOfIndex ehs)] [] := by
  intro j hj rd hlow hLin
  obtain ⟨hpos, hfold, hH⟩ := hmem rd hlow hLin
  obtain ⟨σ, e1, e2, -, -⟩ := ffLoop_iter hnhs hb hlen (N := gen ^ n) hj hpos hfold hH
  obtain ⟨-, -, -, -, -, -, cP, cL⟩ := ffPre_chk (mu := mu) (nhs := nhs) (hbits := hbits) hnhs
  -- the query's pointer and the lane's
  have h0 : σ (.n 0) = gen ^ j := by simpa [osParams] using congrArg (fun l ↦ l.getD 0 0) e1
  have h2 : σ (.n 2) = ofK (addressOfIndex eq) := by
    simpa [osParams] using congrArg (fun l ↦ l.getD 2 0) e1
  have h3 : σ (.n 3) = ofK (addressOfIndex ehs) := by
    simpa [osParams] using congrArg (fun l ↦ l.getD 3 0) e1
  have h4 : σ (.n 4) = ofK (addressOfIndex eq) * gen ^ j := by
    have hm : (Atom.mul (.n 4) (.n 2) (.n 0)).Holds rd σ :=
      allOk_atoms e2 _ (Da.mem_atomsIn (by simp [ffLoopA]))
    rw [holds_mul] at hm
    rw [hm, h2, h0]
  refine ⟨σ, by rw [hps]; exact e1, by rw [hpre]; exact allOk_atoms e2, ?_, ?_⟩
  · rw [hpre]
    rintro ⟨v, o⟩ hq
    rcases cL _ hq with ⟨hv, ho | ho⟩ | ⟨hv, c, hc, ho⟩
    · obtain rfl : v = .n 4 := hv
      obtain rfl : o = 0 := ho
      exact ⟨eq + j + 0, by rw [h4, ofK_addr_mul_gen_pow, Main.addr_ofK], (hreg.1 j hj).1⟩
    · obtain rfl : v = .n 4 := hv
      obtain rfl : o = qFold := ho
      exact ⟨eq + j + qFold, by rw [h4, ofK_addr_mul_gen_pow, Main.addr_ofK], (hreg.1 j hj).2⟩
    · obtain rfl : v = .n 3 := hv
      obtain rfl : o = 0 + c := ho
      exact ⟨ehs + (0 + c), by rw [h3, Main.addr_ofK], by rw [Nat.zero_add]; exact hreg.2 c hc⟩
  · rw [hpre]
    unfold blockPops
    rw [cP]
    rfl

/-! ## The loop and the function -/

/-- **`final_folds`' loop is complete, placed, popping nothing**: from the counter `1`, by a tree
of exactly one frame per query and the tail of its last call. -/
theorem ffLoop_completeAtEP {mu nhs hbits : ℕ} {loop : FnId}
    (hl : FnIs loop (osParams 4) (ffLoopBody mu nhs hbits loop)) (hnhs : 1 ≤ nhs)
    (hb : hbits ≤ mu + 1) {hsv : List E} (hlen : hsv.length = nhs) {κ : ℕ} {Lin : Layout}
    {eq ehs n : ℕ} (hn : n < 2 ^ 34) (hn0 : 0 < n) {Pos : ℕ → E}
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin → (∀ s < n, LoadHolds rd (ofK (addressOfIndex eq)) s (Pos s)) ∧
      (∀ s < n, LoadHolds rd (ofK (addressOfIndex eq)) (qFold + s)
        (ffVal mu nhs hbits hsv (Pos s))) ∧
      ∀ c < nhs, LoadHolds rd (ofK (addressOfIndex ehs)) c (hsv.getD c 0))
    (hreg : FfReg (RegionL Lin) eq ehs n nhs) :
    CompleteAtEP fs cert κ loop Lin [1, gen ^ n, ofK (addressOfIndex eq), ofK (addressOfIndex ehs)]
      (Returns []) (n * fs loop + fs (tailKey loop)) (fun _ ↦ []) := by
  obtain ⟨fn, hf, hps, hb'⟩ := hl
  rw [ffLoopBody_split] at hb'
  obtain ⟨c1, c2, c3, cF, cA, cU, -, -⟩ := ffPre_chk (mu := mu) (nhs := nhs) (hbits := hbits) hnhs
  have hshape := loopShapeF_of_body hb' cF (by rw [hps]; decide) (by rw [hps]; rfl)
    (by rw [hps]; rfl) (by rw [hps]; rfl) c1 c2 c3
  have hpre := Da.loopPre_of_body hb' cF
  have h := loopA_completeAtEP fs cert hf hshape (by rw [hpre]; exact cA) (by rw [hpre]; exact cU)
    (Lin := Lin) (κ := κ) (N := gen ^ n) (rest := [ofK (addressOfIndex eq), ofK (addressOfIndex ehs)])
    (m := n) rfl hn (bp := fun _ ↦ []) (ff_blocks hps hpre hnhs hb hlen hmem hreg) 0 hn0
  rw [pow_zero, Nat.sub_zero, List.flatMap_eq_nil_iff.mpr fun _ _ ↦ rfl] at h
  exact h

/-- `final_folds`' words at `n` queries: its frame, the loop's `n` frames and the tail of its last
call (of the call not entered, at `n = 0`). -/
def ffN (name loop : FnId) (n : ℕ) : ℕ := fs name + (n * fs loop + fs (tailKey loop))

/-- **`final_folds` is complete, placed, popping nothing**: at `queries = g^eq`, `hs = g^ehs` and
`n` queries, by a tree of exactly `ffN` words. -/
theorem final_folds_completeAtEP {κ mu nhs hbits : ℕ} {name loop : FnId}
    (hf : FnIs name (osParams 3) (ffBody loop))
    (hl : FnIs loop (osParams 4) (ffLoopBody mu nhs hbits loop)) (hnhs : 1 ≤ nhs)
    (hb : hbits ≤ mu + 1) {n : ℕ} (hn : n < 2 ^ 34) {Lin : Layout} {eq ehs : ℕ} {hsv : List E}
    {Pos : ℕ → E} (hlen : hsv.length = nhs)
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin → (∀ s < n, LoadHolds rd (ofK (addressOfIndex eq)) s (Pos s)) ∧
      (∀ s < n, LoadHolds rd (ofK (addressOfIndex eq)) (qFold + s)
        (ffVal mu nhs hbits hsv (Pos s))) ∧
      ∀ c < nhs, LoadHolds rd (ofK (addressOfIndex ehs)) c (hsv.getD c 0))
    (hreg : FfReg (RegionL Lin) eq ehs n nhs) :
    CompleteAtEP fs cert κ name Lin [ofK (addressOfIndex eq), ofK (addressOfIndex ehs), gen ^ n]
      (Returns []) (ffN fs name loop n) (fun _ ↦ []) := by
  -- the two functions differ: their parameters do
  have hne : loop ≠ name := by
    rintro rfl
    obtain ⟨fn, h1, p1, -⟩ := hf
    obtain ⟨fl, h2, p2, -⟩ := hl
    rw [h1] at h2
    cases h2
    exact absurd (p1.symm.trans p2) (by decide)
  obtain ⟨fn, hfind, hps, hbody⟩ := hf
  have hg0 : gw 0 = 1 := by rw [Whir.gw_eq (by decide), pow_zero]
  refine guardedCall_completeAtEP fs cert hfind hne
    (pre := [osCst 3 (gw 0), osAdd 4 3 2, osCst 5 (gw 0)]) (c := .n 4)
    (cargs := [.n 5, .n 2, .n 0, .n 1]) (by rw [hbody]; rfl) rfl rfl rfl rfl rfl rfl
    (σ := Val.ofArgs [ofK (addressOfIndex eq), ofK (addressOfIndex ehs), gen ^ n, 1, 1 + gen ^ n, 1])
    (congrArg _ hps) (fun rd a ha ↦ ?_) ?_
    (fun h0 ↦ ffLoop_completeAtEP fs cert hl hnhs hb hlen hn
      (Nat.pos_of_ne_zero fun h ↦ h0 ((one_add_gen_pow_eq_zero hn).mpr h)) hmem hreg)
    (fun h0 ↦ ?_)
  · have ha' : a ∈ [Atom.const (.n 3) (gw 0), .add (.n 4) (.n 3) (.n 2), .const (.n 5) (gw 0)] := ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl | rfl
    · rw [holds_const, hg0]
      rfl
    · rw [holds_add]
      rfl
    · rw [holds_const, hg0]
      rfl
  · have := isInK_add (gen_pow_isInK 0) (gen_pow_isInK n)
    rwa [pow_zero] at this
  · obtain rfl := (one_add_gen_pow_eq_zero hn).mp h0
    exact ⟨by simp, rfl⟩

end
end LeanVM.Guest.Functions
