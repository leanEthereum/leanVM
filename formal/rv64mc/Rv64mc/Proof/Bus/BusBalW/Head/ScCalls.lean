/-
  Rv64mc.Proof.Bus.BusBalW.Head.ScCalls

  The transcript calls of `verify_bus_balance`'s head from the GKR's return to the claims' closure (instructions 100
  to 164) with values: `next_scalars` (`nss_sealedF`, its total contract `BusBalT.nss_sealed` and its partial
  `NextScalars.spec` combined, at a transcript state given as a parameter), and the two `next_scalar` calls (`Mid`'s
  `ns_sealedF`) at states chosen by the return address (`selN`, `nsSel`). The mirror's states between them (`gS`,
  `nS2`, `nS1`).

  ## Main definitions

  * `NssPreF`, `NssPostF`, `selN`, `gS`, `nS2`, `nS1`, `SE`

  ## Main results

  * `nss_sealedF`, `nsSel`, `nss_someF`, `nss_noneF`, `selN_1`, `selN_2`, `nS2_some`, `nS1_some`
-/

import Rv64mc.Proof.Bus.BusBalW.Head.Gk
import Rv64mc.Proof.Bus.BusBalW.Mid.Calls

namespace Rv64mc.Proof.Bus.BusBalW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (BaseM Ctx FSlot SlPre SlPost NssPost nss_sealed)
open Rv64mc.Proof.Bus.BusBalW.Mid (LiveE NsPreF NsPostF ns_sealedF slotArgs_of)

variable {env : Env} {a : Arg} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **`n` `E`s at `q`** with the length word `l`: the elements, the buffer none or allocated. -/
def SE (env : Env) (M : MachineState) (q l : Word) (xs : List E) : Prop :=
  SliceArgs EListAt M q l (xs.map Model.limbs) ∧ LiveE env M q (16 * xs.length)

/-- `next_scalars`' arguments at `t`, sealed: `SlPre` and the transcript at `t`. -/
@[irreducible] def NssPreF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  SlPre env ret top regs m r M' ∧ TranscriptAt env M' (regs .x12) t

/-- After `next_scalars` from `t`, sealed: `NssPost` and the spec's `Post`. -/
@[irreducible] def NssPostF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  NssPost env ret top regs m r M' r' m' ∧ NextScalars.Post env t r M' r' m'

/-- **`next_scalars`' functional contract at its call**, from `NssPreF` to `NssPostF`. -/
theorem nss_sealedF {p : Lprog (Op Reg) Reg} {j needS : Nat} (hns : Transcript.NextScalarsT.specT env p j needS)
    (hnsP : NextScalars.spec env p j needS) (hA : PreA env a regs m) (hC : Ctx env top regs m) (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (t : Model.TState) :
    HoldsT env p j needS (NssPreF env ret top regs m t) (NssPostF env ret top regs m t)
      (NextScalar.Out Layouts.ResultVecE.byteSize) (Stop := AbortStop) := by
  refine Isa.TContract.mono ((nss_sealed (ret := ret) hns hC.tO hlim htop).of_holds (hnsP t))
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' _ ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, by unfold NssPostF; exact hP⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)
  unfold NssPreF at hcp
  obtain ⟨hs, hT⟩ := hcp
  refine ⟨hs, ?_⟩
  have hs1 := hs
  unfold SlPre at hs1
  obtain ⟨e2, hS, e11, hB⟩ := hs1
  exact ⟨by rw [e11]; exact hT, slotArgs_of hA hC h2 hlim htop hB e2 hS e11⟩

/-- **`next_scalars` returned `Ok`**: the values a fresh vector at the slot `S`, the transcript at the next state. -/
theorem nss_someF {t t' : Model.TState} {xs : List E} {r r' : Reg → Word} {M' m' : MachineState} {S : Word}
    (hQ : NssPostF env ret top regs m t r M' r' m') (e10 : r .x10 = S) (e11 : r .x11 = regs .x12)
    (e12 : r .x12 = 2#64) (h : (Model.TM.nextScalars 2).run t = some (xs, t')) :
    Spec.Multilinear.FreshVecE env M' m' S xs ∧ TranscriptAt env m' (regs .x12) t' := by
  unfold NssPostF at hQ
  have hQ := hQ.2
  unfold NextScalars.Post at hQ
  rw [e12] at hQ
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hQ
  rw [h] at hQ
  rw [e10, e11] at hQ
  exact hQ

/-- **`next_scalars` returned `Err`**: the slot's tag the niche. -/
theorem nss_noneF {t : Model.TState} {r r' : Reg → Word} {M' m' : MachineState} {S : Word}
    (hQ : NssPostF env ret top regs m t r M' r' m') (e10 : r .x10 = S) (e12 : r .x12 = 2#64)
    (h : (Model.TM.nextScalars 2).run t = none) : m'.getMem S = 18446744073709551615#64 := by
  unfold NssPostF at hQ
  have hQ := hQ.2
  unfold NextScalars.Post at hQ
  rw [e12] at hQ
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hQ
  rw [h] at hQ
  rw [e10] at hQ
  simpa only [Layouts.ResultVecE.tagOffset, Layouts.ResultVecE.Err.tag, BitVec.add_zero] using hQ

/-- `next_scalar`'s state by its return address: `memory_final`'s call (`base + 0x21c`) or `bytecode_final`'s. -/
def selN (base x1 : Word) (t1 t2 : Model.TState) : Model.TState := if x1 = base + 0x21c#64 then t1 else t2

theorem selN_1 (base : Word) (t1 t2 : Model.TState) : selN base (base + 0x21c#64) t1 t2 = t1 := by simp [selN]

theorem selN_2 (base : Word) (t1 t2 : Model.TState) : selN base (base + 0x244#64) t1 t2 = t2 := by simp [selN]

/-- **`next_scalar`'s functional contract at both calls**, at the state its return address selects. -/
theorem nsSel {p : Lprog (Op Reg) Reg} {j needS : Nat} (hns : Transcript.NextScalarT.specT env p j needS)
    (hnsP : NextScalar.spec env p j needS) (hA : PreA env a regs m) (hC : Ctx env top regs m) (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (base : Word)
    (t1 t2 : Model.TState) :
    HoldsT env p j needS (fun r M => NsPreF env ret top regs m (selN base (r .x1) t1 t2) r M)
      (fun r M r' m' => NsPostF env ret top regs m (selN base (r .x1) t1 t2) r M r' m')
      (NextScalar.Out Layouts.ResultE.byteSize) (Stop := AbortStop) :=
  holdsT_sel (fun t => ns_sealedF (ret := ret) hns hnsP hA hC h2 hlim htop t) fun r _ => selN base (r .x1) t1 t2

/-- The transcript after the GKR (the GKR's state when it fails). -/
def gS (l : Model.LayoutRust) (t : Model.TState) : Model.TState :=
  match (Model.verifyGkrRust (pl l).depth).run t with
  | some (_, t') => t'
  | none => t

/-- The transcript after `memory`'s `next_scalars(2)` (the state before it when it fails). -/
def nS2 (t : Model.TState) : Model.TState :=
  match (Model.TM.nextScalars 2).run t with
  | some (_, t') => t'
  | none => t

/-- The transcript after a `next_scalar` (the state before it when it fails). -/
def nS1 (t : Model.TState) : Model.TState :=
  match Model.TM.nextScalar.run t with
  | some (_, t') => t'
  | none => t

theorem nS2_some {t t' : Model.TState} {xs : List E} (h : (Model.TM.nextScalars 2).run t = some (xs, t')) :
    nS2 t = t' := by rw [nS2, h]

theorem nS1_some {t t' : Model.TState} {x : E} (h : Model.TM.nextScalar.run t = some (x, t')) : nS1 t = t' := by
  rw [nS1, h]

end Rv64mc.Proof.Bus.BusBalW.Head

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Head.nss_sealedF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Head.nss_sealedF
