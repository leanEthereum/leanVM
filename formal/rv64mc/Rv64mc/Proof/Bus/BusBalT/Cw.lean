/-
  Rv64mc.Proof.Bus.BusBalT.Cw

  The sealed contracts of the calls in `verify_bus_balance`'s second claims part (instructions 182 to 266): the
  claim closure (`cc_sealed`, `verify_bus_balance::{closure#0}`), `RawVec<ColumnClaim>::grow_one` (`go_sealed`)
  and `index_mle`'s safety (`indexMleSafe`, from its second contract at the elements memory holds, as
  `EqAboveSafeT.eqAboveSafe`).

  ## Main definitions

  * `CcPre`, `CcPost`, `GoPre`, `GoPost`

  ## Main results

  * `cc_sealed`, `go_sealed`, `indexMleSafe`
-/

import Rv64mc.Proof.Bus.BusBalT.Cl1
import Rv64mc.Proof.Bus.ColumnClaimT
import Rv64mc.Proof.Runtime.GrowOneT
import Rv64mc.Proof.Multilinear.IndexMleOwnT
import Rv64mc.Proof.Multilinear.EqAboveSafeT

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Multilinear.DotSafeT (elemsAt elemsAt_length sliceArgs_elemsAt)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **`index_mle`'s safety**: from the point `OwnSlice` it returns, writing nothing outside its stack. -/
theorem indexMleSafe {p : Lprog (Op Reg) Reg} {i need : Nat} (h : Multilinear.IndexMleOwnT.specT env p i need) :
    HoldsT env p i need (fun regs m => OwnSlice env m (regs .x2) (regs .x10) (regs .x11).toNat)
      (fun _ _ _ _ => True) :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ hstop hk =>
    h (elemsAt m (regs .x10) (regs .x11).toNat) Q ret top rest regs m
      ⟨⟨he, hs, hst, hn, ⟨sliceArgs_elemsAt (Multilinear.EqEvalSafeT.lt_of_ownSlice hP),
        by rw [elemsAt_length]; exact hP⟩, hal⟩, hW⟩ hstop
      fun r' m' ⟨⟨ha', hf, hs', _⟩, hc⟩ => hk r' m' ⟨⟨ha', hf, hs', trivial⟩, hc⟩

/-- The claim closure's arguments, sealed: the stack pointer, the claim's slot (`a0`) 48 bytes of the frame, the
    point (`a2`, `a3`) a buffer, `BaseM`. -/
@[irreducible] def CcPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709550464#64 ∧ FSlot top (r .x10) 48 ∧ BufT env M' (r .x13) (r .x12) 16 ∧
    BaseM env ret top regs m M'

/-- After the claim closure, sealed: `BaseM`, the frame but the slot and the function's heap kept, the claim's
    point a vector. -/
@[irreducible] def CcPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top (r .x10).toNat ((r .x10).toNat + 48) M' m' ∧ HKeep env m M' m' ∧
    VecT env m' (r .x10) 16

/-- **The claim closure's contract at its calls**, from `CcPre` to `CcPost`. -/
theorem cc_sealed {p : Lprog (Op Reg) Reg} {j needC : Nat} (hcc : ColumnClaimT.ClaimSpecT env p j needC)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needC (CcPre env ret top regs m) (CcPost env ret top regs m)
      (fun regs _ => InRange (regs .x10) Layouts.ColumnClaim.byteSize) (Stop := AbortStop) := by
  refine Isa.TContract.mono hcc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CcPre at hcp
    obtain ⟨e2, ⟨l1, l2, al⟩, hb, hB⟩ := hcp
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 48) l1 (by omega)
    unfold ColumnClaimT.ClaimPreT
    rw [e2]
    exact ⟨hoS, hwS, al, hb⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold CcPre at hcp
    obtain ⟨e2, hS, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold CcPost
    unfold ColumnClaimT.ClaimPostT at hP
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 48) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => h
    exact ⟨b, k1, k2, hP.1⟩

/-- `grow_one`'s arguments, sealed: the stack pointer, the vector's header (`a0`) 24 bytes of the frame, a vector
    of 48-byte claims, `BaseM`. -/
@[irreducible] def GoPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709550464#64 ∧ FSlot top (r .x10) 24 ∧ VecT env M' (r .x10) 48 ∧
    BaseM env ret top regs m M'

/-- After `grow_one`, sealed: `BaseM`, the frame but the header's capacity and pointer and the function's heap kept,
    the buffer grown (`Grown`: a fresh block of more elements holding the old one's bytes), the header `RawVecT`. -/
@[irreducible] def GoPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top (r .x10).toNat ((r .x10).toNat + 16) M' m' ∧ HKeep env m M' m' ∧
    Grown env M' m' (r .x10) ((M'.getMem (rvCapAt (r .x10))).toNat + 1) 48 ∧ RawVecT env m' (r .x10) 48

/-- **`grow_one`'s contract at its calls**, from `GoPre` to `GoPost`. -/
theorem go_sealed {p : Lprog (Op Reg) Reg} {j needG : Nat}
    (hgo : Runtime.GrowOneT.GrowOneSpecT env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize p j needG)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needG (GoPre env ret top regs m) (GoPost env ret top regs m) GrowOut (Stop := AbortStop) := by
  refine Isa.TContract.mono hgo (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GoPre at hcp
    obtain ⟨e2, ⟨l1, l2, al⟩, hV, hB⟩ := hcp
    obtain ⟨-, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 16) l1 (by omega)
    obtain ⟨-, hR, -⟩ := hV
    unfold Runtime.GrowAmortizedT.GrowPreT GrowPre
    rw [e2]
    exact ⟨⟨hoS, by decide, by decide, by decide, hR.2.2.1.live, hR.2.2.2⟩, hR⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold GoPre at hcp
    obtain ⟨e2, hS, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold GoPost
    have hl := hS.2.1
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 16) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by omega) fun a h => by
        unfold GrowOut at h
        unfold InRange
        rcases h with h | h <;> rw [h]
        · simp only [rvCapAt, Layouts.RawVecInner.cap, BitVec.add_zero]; omega
        · simp only [rvPtrAt, Layouts.RawVecInner.ptr]; rw [toNat_add_ofNat (by omega)]; omega
    exact ⟨b, k1, k2, hP⟩

end Rv64mc.Proof.Bus.BusBalT
