/-
  Rv64mc.Proof.Bus.BusBalW.Head.BlCall

  `bus_layout`'s functional contract (`BusLayoutW.SpecF`) at `verify_bus_balance`'s three calls, sealed as
  `BusBalT.bl_sealed` seals the total one: each call's framework sizes and blocks chosen by its return address
  (`selB`), the precondition `BlPre` with `BusLayoutW.Ent`, the postcondition `BlPost` with the depth's word at the
  result's `+ 48` and `TrK`. `ent_mk` and `blk_of` build `Ent` from the frame's sizes and the `Layout`'s blocks; the
  transcript is carried by `tr_step`.

  ## Main definitions

  * `selB`, `BlkOk`, `BlPreF`, `BlPostF`

  ## Main results

  * `depth_le`, `bl_sealedF`, `ent_mk`, `blk_of`, `tr_step`
-/

import Rv64mc.Proof.Bus.BusBalW.Head.Keep
import Rv64mc.Proof.Bus.BusLayoutW

namespace Rv64mc.Proof.Bus.BusBalW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime Rv64mc.Spec.Bus
open Rv64mc.Proof.Bus.BusBalT (BaseM BlPre BlPost Ctx frs slot_post bl_sealed)
open Rv64mc.Proof.Transcript.TranscriptReprT (OwnedT)
open Rv64mc.Proof.Bus.BusLayoutW (Ent fwW)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- A bus layout's depth is at most `64`. -/
theorem depth_le (f : List ℕ) (bs : List BusBlock) : (Model.busLayoutRust f bs).depth ≤ 64 := by
  show (Model.stackOffsetsRust _).2 ≤ 64
  dsimp only [Model.stackOffsetsRust, Model.log2CeilRust]
  omega

/-- **`bus_layout`'s arguments by its return address**: `push`'s and `pull`'s with the framework's log-rows,
    `count`'s with none. -/
def selB (l : Model.LayoutRust) (base x1 : Word) : List ℕ × List BusBlock :=
  if x1 = base + 0x7c#64 then (fwLog l, l.push) else if x1 = base + 0xa0#64 then (fwLog l, l.pull) else ([], l.count)

theorem selB_0 (l : Model.LayoutRust) (base : Word) : selB l base (base + 0x7c#64) = (fwLog l, l.push) := by
  simp [selB]

theorem selB_1 (l : Model.LayoutRust) (base : Word) : selB l base (base + 0xa0#64) = (fwLog l, l.pull) := by
  simp [selB]

theorem selB_2 (l : Model.LayoutRust) (base : Word) : selB l base (base + 0xc4#64) = ([], l.count) := by
  simp [selB]

/-- `bus_layout`'s arguments with values, sealed: `BlPre`, `Ent` of the call's choice. -/
@[irreducible] def BlPreF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (l : Model.LayoutRust) (base : Word) (r : Reg → Word) (M' : MachineState) : Prop :=
  BlPre env ret top regs m r M' ∧ Ent env M' r (selB l base (r .x1)).1 (selB l base (r .x1)).2

/-- After `bus_layout`, sealed: `BlPost`, the depth's word at the result's `+ 48`, `TrK`. -/
@[irreducible] def BlPostF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (l : Model.LayoutRust) (base : Word) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  BlPost env ret top regs m r M' r' m' ∧
    m'.getMem (r .x10 + 48#64) =
      BitVec.ofNat 64 (Model.busLayoutRust (selB l base (r .x1)).1 (selB l base (r .x1)).2).depth ∧
    TrK env top M' m'

/-- **`bus_layout`'s functional contract at its calls**, from `BlPreF` to `BlPostF`. -/
theorem bl_sealedF {p : Lprog (Op Reg) Reg} {j needB : Nat} (hbl : BusLayoutW.SpecF env p j needB)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (l : Model.LayoutRust) (base : Word) :
    HoldsT env p j needB (BlPreF env ret top regs m l base) (BlPostF env ret top regs m l base)
      (Spec.Whir.SretOut 56) (Stop := AbortStop) := by
  have hS := holdsT_sel (fun x : List ℕ × List BusBlock => hbl x.1 x.2) fun r _ => selB l base (r .x1)
  refine Isa.TContract.mono hS (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ?_)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold BlPreF at hcp
    obtain ⟨hb, hE⟩ := hcp
    refine ⟨⟨he, h2', h3', h4', ⟨?_, hE⟩, h6'⟩, hW'⟩
    unfold BlPre at hb
    obtain ⟨e2, l1, l2, al, hw, hbuf, hB⟩ := hb
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 56) l1 (by omega)
    unfold Rv64mc.Proof.Bus.BusLayoutT.PreT
    rw [← e2] at hoS
    exact ⟨hoS, hwS, al, hw, hbuf⟩
  · have hcp := hpre.1.2.2.2.2.1
    unfold BlPreF at hcp
    obtain ⟨hb, -⟩ := hcp
    unfold BlPre at hb
    obtain ⟨e2, l1, l2, -, -, -, hB⟩ := hb
    have e2' : top' = top + 18446744073709550464#64 := hpre.1.1.2.symm.trans e2
    subst e2'
    have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    obtain ⟨hPT, -, -, hdep⟩ := hP
    unfold BlPostF BlPost
    unfold Rv64mc.Proof.Bus.BusLayoutT.PostT at hPT
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 56) hO hB hlim
      hf hc hst (by omega) (by omega) fun a h => by unfold Spec.Whir.SretOut at h; exact h
    refine ⟨⟨b, k1, k2, hPT.1, hPT.2.1, hPT.2.2.2.1, hPT.2.2.2.2.1⟩, hdep, ?_⟩
    have hnM := hB.1.1.2.1
    refine trK_frame hf (by omega) (by omega) hnM fun b hb => .inl ?_
    unfold Spec.Whir.SretOut InRange at hb
    omega

end Rv64mc.Proof.Bus.BusBalW.Head
