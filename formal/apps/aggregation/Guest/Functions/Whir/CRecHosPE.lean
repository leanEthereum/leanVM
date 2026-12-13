/-
  Guest.Functions.Whir.CRecHosPE

  `verify_sub`'s `open_stacked` slot complete on an honest child by trees popping the child's Merkle hints, within
  their callees' bounds, exact at every node.
-/

module

public import Guest.Functions.Whir.CRecHosOs
public import Guest.Functions.VerifySub.Honest.Slots
public import Guest.Functions.VerifySub.BoundsB
public import Guest.Functions.VerifySub.KidsA
import Guest.Functions.VerifySub.Honest.KidsB
import Guest.Functions.VerifySub.Honest.Lin
import Guest.Functions.VerifySub.Honest.SubOf
import Guest.Functions.VerifySub.Sizes
import Guest.Functions.Bits.Tables
import Guest.Functions.FiatShamir.LeafPlaced
import Guest.Value.Bits
import Guest.Memory.LowDef

/-!
# `verify_sub`'s `open_stacked` slot

`vsPos`: an `open_stacked` tree pops the child's Merkle hints. `ChildSegs.os_kidOk`: on segments whose query steps
are the child's, the slot `(S.honQ bs sqE a).os` (the sponge entering at the run `a.2.2` of the batching squeeze's
permutation) is `KidOk` within `osBosAt` by such trees, within their callees' bounds, exact at every node
(`open_stacked_completeAtBPE`, `child_merkle_sameStreams`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common Common.KeccakHash Common.Parameters Common.Transcript
open LeanVM.Node LeanVM.Guest.Memory
open Pcs.Parameters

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

/-- **`open_stacked`'s slot on an honest child**: within `osBosAt`, by trees popping the child's Merkle hints, within
their callees' bounds, exact at every node, on segments whose query steps are the child's. -/
theorem ChildSegs.os_kidOk {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256} {c : Child}
    (S : ChildSegs bytecode iv c) (hS : SegSteps S)
    (hvd : verifyDeferred bytecode iv (Node.statementDigest iv c.statement) c.freshClaim c.proof = true)
    {κ : ℕ} (hκ : 11 ≤ κ) (hrf : Lift.RunsFit fs cert) (hcons : RunsConsec cert) (hinj : RunsInj cert)
    (W : VsWordsOs fs) (bs : List ℕ) (sqE : ℕ) (a : ℕ × ℕ × ℕ) :
    KidOk fs cert κ (S.honQ bs sqE a).os (osBosAt fs W.Bnd S.μs)
      (fun rd t ↦ (vsPos bytecode iv c S.layout.stackLanes rd t ∧
        OsWithin fs W.Bnd (S.μs - Whir.minOpenLog) t) ∧ t.Every (ExactAt coreProgram rd)) := by
  intro pv
  refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by simp [ChildSegs.honQ])⟩
  have hlanes := stackLanes_placed S hbl
  have hpl := placed_bounds S hbl
  have hexp : ∀ q ∈ vsExpLin sqE, q ∈ [(a.2.2, cellsList S.s7.perm), (S.cW bs, S.xsW), (sqE, expTabAllWords)] :=
    fun q hq ↦ by
      simp only [vsExpLin, List.mem_singleton] at hq
      simp [hq]
  have h := open_stacked_completeAtBPE S.μs S.rate (Tables.stackTotal S.kappas) S.hmu20 S.hmu30 S.hr1 S.hr4 hpl.1
    hpl.2 fs cert κ W.Bnd hrf hcons hinj hκ W.hleaf W.hlq W.hfs W.htl S.s7.perm S.root (ptr a.2.2) S.target
    (ptr (S.cW bs)) (ptr sqE * gen ^ winTabAt) sqE S.xsW (Coverage.childOpenings bytecode iv c) S.w S.s' S.roots'
    (hlanes ▸ S.runW) (hlanes ▸ S.agreeW) _
    (fun _ _ hL ↦ ⟨hL (S.cW bs, _) (by simp), winTabs_vsExp fun q hq ↦ hL q (hexp q hq),
      ptrAt_of_readsCells (hL (a.2.2, _) List.mem_cons_self)⟩)
    (fun o _ ho ↦ ⟨a.2.2 + o, by simpa [ptr] using Main.addr_ofK a.2.2 o,
      (a.2.2, cellsList S.s7.perm), List.mem_cons_self, by simp only; omega, by simp [cellsList]; omega⟩)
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
  refine h.mono le_rfl fun rd t ⟨⟨⟨cfg, Ls, hR, hst, hss⟩, hW⟩, hE⟩ ↦ ⟨⟨?_, hW⟩, hE⟩
  rw [← hlanes] at hR hst hss
  exact hss.trans (child_merkle_sameStreams S hS hvd hR rfl hst)

end
end LeanVM.Guest.Functions.VerifySub
