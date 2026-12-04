/-
  Rv64mcFaithful.ProofF.Whir.ReadOod.Lemmas

  **What `read_ood`'s parts share**: the epilogue (labels 21 to 31), shared by every return, from the frame `Fr`
  and the contract's heap post on the final memory to `Rets`; the stash wrapper and the buffer's elements kept.

  ## Main definitions

  * `StashR`

  ## Main results

  * `epi`: the epilogue, from label 21 to the return
  * `elist_keep`: a list of `E` limbs kept by a memory that keeps its words
-/

import Rv64mcFaithful.ProofF.Whir.ReadOod.Parts
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptStep
import Rv64mcFaithful.ProofF.Layout.FormLemmas
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Whir.ReadOod

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.Contracts (EListAtH)
open Rv64mc.GenF.Verifier.ReadOod (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat} {X : Ctx}
  {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}

/-- Facts a run does not read, kept out of the executor's closers. -/
@[irreducible] def StashR (q : Prop) : Prop := q

theorem StashR.mk {q : Prop} (h : q) : StashR q := by unfold StashR; exact h

theorem StashR.out {q : Prop} (h : StashR q) : q := by unfold StashR at h; exact h

/-- A list of `E` limbs read back where nothing in its bytes changed. -/
theorem elist_keep {M M' : MachineState} {a : Word} {xs : List (Word × Word)} (h : EListAtH M a xs)
    (hk : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 16 * xs.length → M'.getMem b = M.getMem b) :
    EListAtH M' a xs := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  refine ⟨h.1, fun k hk' => ?_⟩
  obtain ⟨e0, e1⟩ := h.2 k hk'
  have h1 := h.1
  simp only [EAtH, GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1, h64] at h1 e0 e1 ⊢
  refine ⟨(hk _ ?_ ?_).trans e0, (hk _ ?_ ?_).trans e1⟩ <;>
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h64] <;> omega

/-- **The epilogue** (labels 21 to 31): from the frame, the saved registers reloaded, the return with `ReadOodC`'s
post on the final memory. -/
theorem epi (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) (hk : Rets X p Q ret top rest)
    {r : Reg → Word} {M : MachineState} (hFr : Fr X r M)
    (hH : HeapPost X.env.alloc X.live [] X.τ (readOodP X.vars)
      (fun live' => ReadOodPost X.env X.t X.bs X.live X.regs X.m M live') M) :
    AtV p i Q ret top rest 42 r M := by
  have hp := F.hp
  have hL := F.hL
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hcM : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hroom := F.room
  have hW := F.win
  have htl := hW.top_le
  have hsl := hW.stackLimit_ge
  have hal := F.al
  have hspn : X.sp.toNat = top.toNat - 96 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 96) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcM
  obtain ⟨h2, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, hFM, hstM, -⟩ := hFr
  have hR := h2
  unfold AtV
  rv_introT hR
  rv_symT hp stop [] with [hL]
  · exact s1.trans hE.1.1.1
  · simp only [Ctx.sp, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, hx2]
  refine hk _ _ ⟨⟨?_, hFM, hstM, hH⟩, hcM⟩
  simp only [AbiRegs, Tactic.rf]
  exact ⟨by simp only [Ctx.sp, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, hx2], s8, s9, s18, s19, s20,
    s21, s22, s23, s24, s25, s26, s27⟩

end Rv64mc.ProofF.Whir.ReadOod
