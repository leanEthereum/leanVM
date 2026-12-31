/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.EndExecCoreMono

  The core route's gap walk families at the honest instances: the frame loops (`cm`) and
  `child_claim_list_mono_last__L{k}` (`ml`), their ghost words their caller's entries table and bound, their reads
  in that table.
-/

module

public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.ResMR
public import LeanVM.Guest.CoreMode.CoreRes
public import LeanVM.Guest.CoreMode.Fam.SlotRun
import LeanVM.Core.Value.Bits
import LeanVM.Guest.ValRef
public import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Data.ValNames.child_claim_list_mono_last__L
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.ResM
import LeanVM.Guest.CoreMode.Fam.ResA
import LeanVM.Guest.EndExecW
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.B1.Digest.Range
import Clean.Circuit.Explicit
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The gap walk's families, sound

`cm_inst`: at an honest instance of a frame loop, its header names its caller's frame `a` (`MonoQ`), whose
parameters `0` and `2` (the cells `argBase + 0`, `argBase + 2`) hold the entries table and `limit = g^N`; with those two its ghost words, each read of the family
(`cmSub`) is a cell of the run `entries · g^(SLOT_CELLS j + d)`, `j < N` (`cm_reads`, `cm_holds`).
`ml_inst`: the same for the last claims (`mlK`), their one ghost word the entries table, `N` their parameter `limit_g`
(`ml_read`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.CoreMode (CRes mlK mlSub setG setG_eq vw capE rep_of idxC valW_baseC slotStride)
open LeanVM.Guest.CoreMode.Own.child_claim_list_mono (cmSlot cmGap cmStride cmLoops)
open LeanVM.Guest.CoreMode.Own.child_claim_list_mono_last (mlSlot0 mlGap mlStride mlShape)
open LeanVM.Core.Value (gen_pow_eq_ofK gen_pow_inj)
open LeanVM.Guest.B1.Digest
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Prover.Exec
open LeanVM.Compiler (argBase)

public section

theorem mlK_spec {fn : Fn} {p : ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)} (h : mlK fn = some p) :
    ∃ k, p = (k, mlShape) ∧ 1 ≤ k ∧ k < 17 ∧ mlNames.getD k 0 = fn.id := by
  have hm := CoreMode.lookup_memL h
  rw [← CoreMode.FnReg.mlLoops_eq] at hm
  simp only [CoreMode.Own.child_claim_list_mono_last.mlLoops, List.append_nil,
    List.mem_map, List.mem_range, Prod.mk.injEq] at hm
  obtain ⟨j, hj, he, rfl⟩ := hm
  exact ⟨j + 1, rfl, by omega, by omega, he⟩

/-- **A frame loop's family at an honest instance.** -/
theorem cm_inst {r : PRef} (hr : r.Ok) (hO : MonoOk) {I : Inst}
    (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T) {f : FnId} {σ : Val} {bufs : List ℕ}
    {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn} (hf : coreProgram.find? f = some fn)
    {p : CoreMode.CmReads × List ℕ} (hm : (f, p) ∈ cmLoops) (hk : CoreMode.cmK fn = some p) :
    p.2 = [0, 2] ∧ ∃ a, I.hdr.2 = ofK (addressOfIndex a) ∧ a + (argBase + 2) < maxCells ∧
      ∀ x, CoreMode.cmSub fn x = true →
        x.Holds (setG σ [refMem r.img (a + (argBase + 0)), refMem r.img (a + (argBase + 2))]) := by
  obtain ⟨G, rfl, hG⟩ : ∃ G, p = (.walk G cmSlot cmGap cmStride, [0, 2]) ∧
      ((f, G) = (fn_idx% «child_claim_list_mono_loop0», guest_const% CLAIM_BIG) ∨
        (f, G) = (fn_idx% «child_claim_list_mono_loop1», guest_const% CLAIM_GROUP)) := by
    simp only [cmLoops, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact ⟨_, rfl, Or.inl (by rw [h])⟩
    · exact ⟨_, rfl, Or.inr (by rw [h])⟩
  have hGb : G ≤ 136 := by rcases hG with h | h <;> simp only [Prod.mk.injEq] at h <;> omega
  obtain ⟨aP, N, hh2, haLt, haLim, hN, hG0, hrd⟩ := cm_reads hr hO hI ht hf hG
  refine ⟨rfl, aP, hh2, haLt, ?_⟩
  rw [haLim]
  refine cm_holds hk hN (by obtain ⟨o, ho, -⟩ := hrd 0 hG0; omega) fun c hc ↦ ?_
  refine walkCell_val (σ := σ) (fun k hk ↦ setG_eq (show (V.n k).idx < CoreMode.GB from hk)) (by decide) ?_ hrd hc
  have : cmGap + cmStride * 136 < CoreMode.GB := by decide
  have := Nat.mul_le_mul_left cmStride hGb
  omega

/-- **The last claims' family at an honest instance.** -/
theorem ml_inst {r : PRef} (hr : r.Ok) (hO : MonoOk) {I : Inst}
    (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T) {f : FnId} {σ : Val} {bufs : List ℕ}
    {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn} (hf : coreProgram.find? f = some fn)
    {p : ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)} (hk : mlK fn = some p) :
    (fn.params.length = 4 ∧ fn.params[3]? = some (.n (valf% «child_claim_list_mono_last» "limit_g"))) ∧
      ∃ a, I.hdr.2 = ofK (addressOfIndex a) ∧ a + (argBase + 2) < maxCells ∧
        refMem r.img (a + (argBase + 2)) = σ (V.n (valf% «child_claim_list_mono_last» "limit_g")) ∧
        ∀ x, mlSub fn x = true → x.Holds (setG σ [refMem r.img (a + (argBase + 0))]) := by
  obtain ⟨k, rfl, hk1, hk17, hkn⟩ := mlK_spec hk
  have hfn : f = mlNames.getD k 0 := by rw [hkn, Program.id_of_find? hf]
  subst hfn
  obtain ⟨m, fn', hf', -, -, -, hlen, hp3⟩ := ml_link k hk1 hk17
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
  obtain ⟨aP, N, hh2, haLt, haLim, hlim3, hN, hrd⟩ := ml_read hr hO hI hk1 hk17 ht
  refine ⟨⟨hlen, hp3⟩, aP, hh2, haLt, by rw [haLim, hlim3], fun x hx ↦ ?_⟩
  have hσ' : ∀ k < CoreMode.GB, vw (setG σ [refMem r.img (aP + (argBase + 0))]) k = σ (V.n k) := fun k hk ↦
    setG_eq (show (V.n k).idx < CoreMode.GB from hk)
  have hlim : CoreMode.rep ((idxC (.val (valf% «child_claim_list_mono_last» "limit_g"))).valW
      (vw (setG σ [refMem r.img (aP + (argBase + 0))]))) = some N := by
    simp only [idxC, valW_baseC]
    rw [hσ' _ (by decide), hlim3, gen_pow_eq_ofK]
    exact rep_of (by unfold capE; omega)
  match x, hx with
  | .sub c q, hx =>
    simp only [mlSub, hk, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨hc, rfl⟩ := hx
    obtain ⟨o, ho, he⟩ := walkCell_val hσ' (by decide) (by
      have : mlGap + mlStride * 17 < CoreMode.GB := by decide
      have := Nat.mul_le_mul_left mlStride (show k ≤ 17 by omega)
      omega) hrd hc
    exact slotSub (setG_ghost σ [refMem r.img (aP + (argBase + 0))] 0 (by simp)) hlim ho he
  | .lt _ _, hx | .nz _, hx | .subR _ _, hx | .under _ _, hx | .subP _ _, hx => simp [mlSub] at hx

end

end LeanVM.Guest.EndExec
