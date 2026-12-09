/-
  LeanVM.Guest.B1.Whir.CRecHosK

  `verify_sub`'s `open_stacked` slot complete on an honest child by trees popping the child's Merkle hints, exact at
  every node, decorated from the third chain's end.
-/

module

public import LeanVM.Guest.B1.Whir.CRecHosOs
public import LeanVM.Guest.B1.VerifySub.H.Slots
public import LeanVM.Guest.B1.VerifySub.BoundsB
import LeanVM.Guest.B1.VerifySub.H.KidsB
import LeanVM.Guest.B1.VerifySub.H.Lin
import LeanVM.Guest.B1.VerifySub.Sizes
import LeanVM.Guest.B1.Bits.Tables
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Memory.LowDef

/-!
# `verify_sub`'s `open_stacked` slot

`vsPos`: an `open_stacked` tree pops the child's Merkle hints. `vs_hos_ofE`: from
`open_stacked_completeAtBPE_Spec` (`Whir/CRecHosOs`), on segments whose query steps are the child's,
`open_stacked`'s slot `(S.honQ bs sqE tk).os` (its token `tk 5`) complete by such trees, within its callees' bounds,
exact at every node; `vs_hos_ofEK`: the same, each tree, the bound below the order of `g`, decorated from the
third chain's end `S.s7.perm` (`Whir.OsKSpecT`), reading in the slot's words or off its token cells, its results `1`
and `2` pointing at `pointCap` words off them.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- `open_stacked`'s entries: the child's Merkle hints, stream by stream, its stack of `lanes`
committed lanes. -/
def vsPos (bytecode : List K) (iv : Digest256) (c : Child) (lanes : ℕ) (rd : Reader) (t : Tree) :
    Prop :=
  SameStreams (t.pops coreProgram rd) (Hints.merkleHints true (2 ^ Whir.initialFold - lanes)
    (Coverage.childOpenings bytecode iv c))

/-- **The exponent tables hold the split tables.** -/
theorem splitTabs_vsExp {rd : Reader} {sqE : ℕ} (h : Main.MemL rd (vsExpLin sqE)) :
    SplitTabs rd (ptr sqE * gen ^ winTabAt) := by
  have hr : ∀ o < 3052, LoadHolds rd (ptr sqE) o (expTabWord o) := by
    intro o ho
    have := h _ List.mem_cons_self o (by rw [length_expTabAllWords]; exact ho)
    simpa [expTabAllWords] using this
  exact splitTabs_of_expSplitTab ((expTabAll_iff rd _).2 hr).2.2

/-- The placed words fill more than half the stack, and no more than it. -/
private theorem placed_bounds {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (hbl : bytecode.length = 2 ^ 23) :
    2 ^ (S.μs - 1) < Tables.stackTotal S.kappas ∧ Tables.stackTotal S.kappas ≤ 2 ^ S.μs := by
  have hμ : S.μs = max 16 (log2Ceil (Tables.stackTotal S.kappas)) := by
    show S.layout.stackLog = _
    rw [S.hlayout, stackLog_eq hbl]
    rfl
  have h20 : 20 ≤ S.μs := S.hmu20
  have hlog : log2Ceil (Tables.stackTotal S.kappas) = S.μs := by
    rcases le_total 16 (log2Ceil (Tables.stackTotal S.kappas)) with h | h
    · rw [hμ, max_eq_right h]
    · rw [max_eq_left h] at hμ; omega
  refine ⟨?_, log2Ceil_le_iff.mp hlog.le⟩
  by_contra hn
  have := log2Ceil_le_iff.mpr (not_lt.mp hn)
  omega

/-- The stack's committed lanes: those its placed words fill. -/
private theorem stackLanes_placed {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (hbl : bytecode.length = 2 ^ 23) :
    S.layout.stackLanes = committedLanes (Tables.stackTotal S.kappas) S.μs := by
  show _ = committedLanes _ S.layout.stackLog
  rw [S.hlayout]
  exact stackLanes_eq hbl _ _

/-- **`open_stacked`'s slot on an honest child**, from `open_stacked_completeAtBPE_Spec`: complete by trees popping
the child's Merkle hints, within its callees' bounds, exact at every node, and, the bound below the order of `g`,
decorated from the third chain's end, reading in the slot's words or off its token cells, its point buffers off
them. -/
theorem vs_hos_ofEK (hP : open_stacked_completeAtBPE_Spec) {bytecode : List K}
    (hbl : bytecode.length = 2 ^ 23) {iv : Digest256} {c : Child}
    (S : ChildSegs bytecode iv c) (hS : SegSteps S)
    (hvd : verifyDeferred bytecode iv (Node.statementDigest iv c.statement)
      c.freshClaim c.proof = true)
    {κ : ℕ} (hκ : 11 ≤ κ) (hrf : Lift.RunsFit fs cert) (hcons : RunsConsec cert) (hinj : RunsInj cert)
    (W : VsWordsOs fs) (bs : List ℕ) (sqE : ℕ) (tk : ℕ → E) (pv : List (List E × Main.Layout)) :
    CompleteAtDTBR fs cert κ (Whir.openName S.μs) ((S.honQ bs sqE tk).os pv).Lin
      ((S.honQ bs sqE tk).os pv).args ((S.honQ bs sqE tk).os pv).Out
      (fun rd t => ((vsPos bytecode iv c S.layout.stackLanes rd t ∧
        OsWithin fs W.Bnd (S.μs - Whir.minOpenLog) t) ∧ t.Every (ExactAt coreProgram rd)) ∧
        (osBosAt fs W.Bnd S.μs ≤ 2 ^ 64 - 1 → Whir.OsKSpecT S.s7.perm t ∧
          t.PlainIn coreProgram EndExec.guestTk (Main.RegionL ((S.honQ bs sqE tk).os pv).Lin) ∧
          ∀ args rets, t.Valid coreProgram rd args rets → ∀ j ∈ [1, 2], ∀ b,
            rets.getD j 0 = ofK (addressOfIndex b) → ∀ k < Whir.pointCap,
              (true, addressOfIndex (b + k)) ∉ t.accs coreProgram EndExec.guestTk))
      (osBosAt fs W.Bnd S.μs) := by
  have hlanes := stackLanes_placed S hbl
  have hpl := placed_bounds S hbl
  have hexp : ∀ q ∈ vsExpLin sqE, q ∈ [(S.cW bs, S.xsW), (sqE, expTabAllWords)] := fun q hq ↦ by
    simp only [vsExpLin, List.mem_singleton] at hq
    simp [hq]
  have h := hP S.μs S.rate (Tables.stackTotal S.kappas) S.hmu20 S.hmu30 S.hr1 S.hr4 hpl.1 hpl.2 fs cert κ W.Bnd
    hrf hcons hinj hκ W.hleaf W.hlq W.hfs W.htl S.s7.perm S.root (tk 5) S.target (ptr (S.cW bs))
    (ptr sqE * gen ^ winTabAt) sqE S.xsW (Coverage.childOpenings bytecode iv c) S.w S.s' S.roots'
    (hlanes ▸ S.runW) (hlanes ▸ S.agreeW) _
    (fun _ _ hL ↦ ⟨hL (S.cW bs, _) List.mem_cons_self, winTabs_vsExp fun q hq ↦ hL q (hexp q hq)⟩)
    (sqE + winTabAt)
    ⟨ofK_addr_mul_gen_pow sqE winTabAt, fun _ _ hL ↦ splitTabs_vsExp fun q hq ↦ hL q (hexp q hq),
      fun e he ↦ ⟨(sqE, expTabAllWords), by simp, by simp only; omega, by
        simp only [length_expTabAllWords, winTabAt, splitTab, splitTabLen] at he ⊢; omega⟩⟩
    (fun rd hL q hq ↦ by
      simp only [log2Lin, List.mem_singleton] at hq
      subst hq
      exact subOf_memL hL (subOf_expTableWords hexp))
    (fun i ⟨q, hq, h1, h2⟩ ↦ by
      simp only [log2Lin, List.mem_singleton] at hq
      subst hq
      exact subOf_region (subOf_expTableWords hexp) h1 h2)
  refine h.mono le_rfl fun rd t ⟨⟨⟨⟨cfg, Ls, hR, hst, hss⟩, hW⟩, hE⟩, _, hK⟩ ↦ ⟨⟨⟨?_, hW⟩, hE⟩, hK⟩
  rw [← hlanes] at hR hst hss
  exact hss.trans (child_merkle_sameStreams S hS hvd hR rfl hst)

/-- **`open_stacked`'s slot on an honest child**, from `open_stacked_completeAtBPE_Spec`: complete by trees popping
the child's Merkle hints, within its callees' bounds, exact at every node. -/
theorem vs_hos_ofE (hP : open_stacked_completeAtBPE_Spec) {bytecode : List K}
    (hbl : bytecode.length = 2 ^ 23) {iv : Digest256} {c : Child}
    (S : ChildSegs bytecode iv c) (hS : SegSteps S)
    (hvd : verifyDeferred bytecode iv (Node.statementDigest iv c.statement)
      c.freshClaim c.proof = true)
    {κ : ℕ} (hκ : 11 ≤ κ) (hrf : Lift.RunsFit fs cert) (hcons : RunsConsec cert) (hinj : RunsInj cert)
    (W : VsWordsOs fs) (bs : List ℕ) (sqE : ℕ) (tk : ℕ → E) (pv : List (List E × Main.Layout)) :
    CompleteAtDTBR fs cert κ (Whir.openName S.μs) ((S.honQ bs sqE tk).os pv).Lin
      ((S.honQ bs sqE tk).os pv).args ((S.honQ bs sqE tk).os pv).Out
      (fun rd t => (vsPos bytecode iv c S.layout.stackLanes rd t ∧
        OsWithin fs W.Bnd (S.μs - Whir.minOpenLog) t) ∧ t.Every (ExactAt coreProgram rd))
      (osBosAt fs W.Bnd S.μs) :=
  (vs_hos_ofEK hP hbl S hS hvd hκ hrf hcons hinj W bs sqE tk pv).mono le_rfl fun _ _ h => h.1

end
end LeanVM.Guest.B1.VerifySub
