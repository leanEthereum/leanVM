/-
  Rv64mc.Proof.Bus.BusBalB.PBSeal

  The bytecode's share's callees (instructions 266 to 364) sealed at their calls with no abort: `BusBalT`'s sealed
  pre- and postconditions with what the no-abort contracts add. A transcript call (`next_scalar`, `sumcheck`) asks
  no ground challenge waiting and the stream `Placed`, and leaves none waiting (`sumcheck` unless `Err`); every other
  call keeps the sponge's tag word (`tag_of`, the transcript at or above `top`). Each asks the room for its charge,
  a constant at the call's arguments (`kSc` for `sumcheck`'s four rounds of count three, `kCat` for `concat` of at
  most `34` elements, `kEk` for `eq_kernel` of four coordinates, none for `next_scalar`, `dot` and `E::mul`), and
  bounds `NEXT` by it.

  ## Main definitions

  * `NsW`, `ScW`, `CsW`, `EkW`, `DtW`, `MuW`: the callees' no-abort contracts with their heap use (the `Table`
    theorems' forms)
  * `kSc`, `kCat`, `kEk`, `NsPreB`, `NsPostB`, `ScPreB`, `ScPostB`, `CatPreB`, `CatPostB`, `EkPreB`, `EkPostB`,
    `DtPostB`, `MuPost`

  ## Main results

  * `tag_of`, `nsB_sealed`, `scB_sealed`, `catB_sealed`, `ekB_sealed`, `dtB_sealed`, `muB_sealed`
-/

import Rv64mc.Proof.Bus.BusBalB.PBBase
import Rv64mc.Proof.Transcript.NextScalarB
import Rv64mc.Proof.Transcript.SumcheckB
import Rv64mc.Proof.Runtime.ConcatSliceEB
import Rv64mc.Proof.Multilinear.EqKernelB

namespace Rv64mc.Proof.Bus.BusBalB.PB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Proof.Bus.BusBalT

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-! ## The callees' no-abort contracts with their heap use -/

/-- `next_scalar` with no abort (`BoolB1c.nextScalarW`). -/
abbrev NsW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Transcript.NextScalarB.PreBP env)
    (fun r m r' m' => Transcript.NextScalarB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
    (NextScalar.Out Layouts.ResultE.byteSize)

/-- `sumcheck` with no abort (`BoolB1c4.sumcheckW`). -/
abbrev ScW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Transcript.SumcheckB.PreB env)
    (fun r m r' m' => Transcript.SumcheckB.PostB env r m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Transcript.SumcheckB.scBudget r m)
    Transcript.SumcheckT.Out

/-- `concat` of `E` slices with no abort (`BoolB1b3.concatSliceEW`). -/
abbrev CsW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Runtime.ConcatSliceEB.PreB env)
    (fun regs m r' m' => Runtime.ConcatSliceET.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.ConcatSliceEB.csBudget regs m)
    SretVecOut

/-- `eq_kernel` with no abort (`BoolB1bI.eqKernelW`). -/
abbrev EkW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Multilinear.EqKernelB.PreB env)
    (fun regs m r' m' => Multilinear.EqKernelT.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Multilinear.EqKernelB.eqBudget regs m)
    (Spec.Whir.SretOut Layouts.Vec.byteSize)

/-- `dot` of slices of one length with no abort (`BoolB1b.dotSafeW`). -/
abbrev DtW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Multilinear.DotSafeT.PreS env)
    (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

/-- `E::mul` with its heap use `0` (`BoolB1c4.eMulW`). -/
abbrev MuW := Transcript.SumcheckRoundPolyB.MulW

/-! ## The charges -/

/-- `sumcheck`'s charge: four rounds of count three. -/
def kSc : Nat := 7955
/-- `concat`'s charge: two slices of at most `34` elements in all. -/
def kCat : Nat := 11317
/-- `eq_kernel`'s charge: four coordinates. -/
def kEk : Nat := 362272

/-! ## The calls, sealed -/

/-- **The sponge's tag word kept** by a call whose writes miss it: the transcript lies at or above `top`. -/
theorem tag_of {out' : Word → Prop} {M X : MachineState} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709550464#64) out' M X) (hout : ¬ out' (regs .x12)) :
    X.getMem (regs .x12) = M.getMem (regs .x12) := by
  have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  have := hC.hT
  exact hf.getMem_above (by omega) (by omega) hout

/-- A frame slot misses the transcript. -/
theorem slot_ne (hC : Ctx env top regs m) {a : Word} {n : Nat} (hS : FSlot top a n) : ¬ InRange a n (regs .x12) :=
  fun h => by have := hC.hT; unfold InRange at h; unfold FSlot at hS; omega

/-- `next_scalar`'s arguments with no abort, sealed: `SlPre`, no ground challenge waiting, the stream `Placed`. -/
@[irreducible] def NsPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  SlPre env ret top regs m r M' ∧ Ground M' (regs .x12) false ∧ StreamPlaced env M' (regs .x12)

/-- After `next_scalar` with no abort, sealed: `SlPost`, no ground challenge waiting, `NEXT` kept. -/
@[irreducible] def NsPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  SlPost env ret top regs m r M' r' m' ∧ Ground m' (regs .x12) false ∧ (env.next m').toNat ≤ (env.next M').toNat

/-- **`next_scalar`'s no-abort contract at its calls**, from `NsPreB` to `NsPostB`. -/
theorem nsB_sealed {p : Lprog (Op Reg) Reg} {j needS : Nat} (hns : NsW env p j needS)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needS (NsPreB env ret top regs m) (NsPostB env ret top regs m)
      (NextScalar.Out Layouts.ResultE.byteSize) := by
  refine Isa.TContract.mono hns (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold NsPreB at hcp
    obtain ⟨hsl, hg, hsp⟩ := hcp
    unfold SlPre at hsl
    obtain ⟨e2, ⟨l1, l2, al⟩, e11, hB⟩ := hsl
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    unfold Transcript.NextScalarB.PreBP Transcript.NextScalarB.PreB Transcript.NextScalarT.PreT
      Transcript.NextSafeT.PreT
    rw [e2, e11]
    exact ⟨⟨⟨⟨hB.2.1, hB.2.2.1.mono (by tn), hw, al, hap1, hap2⟩, ho⟩, hg⟩, hsp⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold NsPreB at hcp
    obtain ⟨hsl, -, -⟩ := hcp
    unfold SlPre at hsl
    obtain ⟨e2, hS, e11, hB⟩ := hsl
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold NsPostB SlPost
    obtain ⟨⟨hPT, hG⟩, hN⟩ := hP
    unfold Transcript.NextScalarT.PostT Transcript.NextSafeT.PostT at hPT
    rw [e11] at hPT hG
    exact ⟨tr_slot_post hO hB hlim hf hc hst hS hPT.1.1 fun a h => ns_out' e11 h, hG, by omega⟩

/-- `sumcheck`'s charge at four rounds of count three. -/
theorem scBudget_eq {r : Reg → Word} {M : MachineState} (h14 : r .x14 = 3#64) (h16 : r .x16 = 4#64) :
    Transcript.SumcheckB.scBudget r M = kSc := by
  simp only [Transcript.SumcheckB.scBudget, Transcript.SumcheckB.srpS, Transcript.SumcheckRoundPolyB.ns, h14, h16,
    kSc]
  rfl

/-- `sumcheck`'s arguments with no abort, sealed: `ScbPre`, four rounds of count three, no ground challenge
    waiting, the stream `Placed`, the room for `kSc`. -/
@[irreducible] def ScPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  ScbPre env ret top regs m r M' ∧ r .x14 = 3#64 ∧ r .x16 = 4#64 ∧ Ground M' (regs .x12) false ∧
    StreamPlaced env M' (regs .x12) ∧ (env.next M').toNat + kSc ≤ env.heapEnd.toNat

/-- After `sumcheck` with no abort, sealed: `ScbPost`, unless `Err` no ground challenge waiting, `NEXT` within
    `kSc`. -/
@[irreducible] def ScPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  ScbPost env ret top regs m r M' r' m' ∧
    (m'.getMem (r .x10) ≠ 18446744073709551615#64 → Ground m' (regs .x12) false) ∧
    (env.next m').toNat ≤ (env.next M').toNat + kSc

/-- **`sumcheck`'s no-abort contract at its call**, from `ScPreB` to `ScPostB`. -/
theorem scB_sealed {p : Lprog (Op Reg) Reg} {j needS : Nat} (hsc : ScW env p j needS)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needS (ScPreB env ret top regs m) (ScPostB env ret top regs m) Transcript.SumcheckT.Out := by
  refine Isa.TContract.mono hsc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold ScPreB at hcp
    obtain ⟨hsb, h14, h16, hg, hsp, hfit⟩ := hcp
    unfold ScbPre at hsb
    obtain ⟨e2, ⟨l1, l2, al⟩, e11, heq, hB⟩ := hsb
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := r .x10) (n := 40) l1 (by omega)
    refine ⟨?_, by rw [e11]; exact hg, by rw [e11]; exact hsp, by rw [h14]; decide, ?_⟩
    · rw [Transcript.SumcheckT.PreT, e2, e11]
      exact ⟨hB.2.1, hB.2.2.1.mono (by tn), hw, al, ho, hap1, hap2, heq⟩
    · unfold Fits; rw [scBudget_eq h14 h16]; exact hfit
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold ScPreB at hcp
    obtain ⟨hsb, h14, h16, -, -, -⟩ := hcp
    unfold ScbPre at hsb
    obtain ⟨e2, hS, e11, -, hB⟩ := hsb
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold ScPostB ScbPost
    obtain ⟨⟨hPT, hG⟩, hN⟩ := hP
    rw [Transcript.SumcheckT.PostT, e11] at hPT
    rw [e11] at hG
    rw [scBudget_eq h14 h16] at hN
    obtain ⟨b, k1, k2⟩ := tr_slot_post hO hB hlim hf hc hst hS hPT.1.1 fun a h => ns_out' e11 h
    exact ⟨⟨b, k1, k2, hPT.2.2.2⟩, hG, hN⟩

/-- Two slices' lengths' sum. -/
theorem lenSum_two (M : MachineState) (a : Word) :
    Runtime.ConcatSliceET.lenSum M a 2 = (M.getMem (a + 8#64)).toNat + (M.getMem (a + 24#64)).toNat := by
  simp only [Runtime.ConcatSliceET.lenSum, Runtime.ConcatSliceET.slen, Nat.zero_add]

/-- `concat`'s charge at two slices of `S` elements in all. -/
theorem csBudget_le {r : Reg → Word} {M : MachineState} (h12 : r .x12 = 2#64)
    (hS : (M.getMem (r .x11 + 8#64)).toNat + (M.getMem (r .x11 + 24#64)).toNat ≤ 34) :
    Runtime.ConcatSliceEB.csBudget r M ≤ kCat := by
  have e := lenSum_two M (r .x11)
  unfold Runtime.ConcatSliceEB.csBudget Runtime.ConcatSliceEB.csQ
  rw [h12, show (2#64).toNat = 2 from rfl, e]
  unfold kCat
  generalize (M.getMem (r .x11 + 8#64)).toNat + (M.getMem (r .x11 + 24#64)).toNat = S at hS ⊢
  simp only [show (2 : Nat) ^ (2 + 1) = 8 from rfl]
  omega

/-- `concat`'s arguments with no abort, sealed: `CatPre`, the slices `34` elements at most in all, the room for
    `kCat`. -/
@[irreducible] def CatPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  CatPre env ret top regs m r M' ∧
    (M'.getMem (r .x11 + 8#64)).toNat + (M'.getMem (r .x11 + 24#64)).toNat ≤ 34 ∧
    (env.next M').toNat + kCat ≤ env.heapEnd.toNat

/-- After `concat` with no abort, sealed: `CatPost`, the result's length the slices', the sponge's tag word kept,
    `NEXT` within `kCat`. -/
@[irreducible] def CatPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  CatPost env ret top regs m r M' r' m' ∧
    (vecLen m' (r .x10)).toNat = (M'.getMem (r .x11 + 8#64)).toNat + (M'.getMem (r .x11 + 24#64)).toNat ∧
    m'.getMem (regs .x12) = M'.getMem (regs .x12) ∧ (env.next m').toNat ≤ (env.next M').toNat + kCat

/-- **`concat`'s no-abort contract at its call**, from `CatPreB` to `CatPostB`. -/
theorem catB_sealed {p : Lprog (Op Reg) Reg} {j needC : Nat} (hcat : CsW env p j needC) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needC (CatPreB env ret top regs m) (CatPostB env ret top regs m) SretVecOut := by
  have hO := hC.tO
  refine Isa.TContract.mono hcat (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CatPreB at hcp
    obtain ⟨hcp, hS, hfit⟩ := hcp
    have hcp' := hcp
    unfold CatPre at hcp'
    obtain ⟨-, -, -, e12, -, -, -⟩ := hcp'
    refine ⟨?_, ?_⟩
    · unfold CatPre at hcp
      obtain ⟨e2, ⟨l1, l2, al⟩, ⟨s1, s2, sal⟩, e12, h0, h1, hB⟩ := hcp
      obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
      obtain ⟨hwA, hoA, -, -⟩ := frs hO hB hlim htop (a := r .x11) (n := 32) s1 (by omega)
      have hnx := hB.1.1.2.1
      have hE := hW'.heapEnd_le
      unfold Runtime.ConcatSliceET.PreT SretPre
      rw [e2, e12]
      simp only [show (2#64).toNat = 2 from rfl]
      refine ⟨hoS, hwS, al, by decide, hoA, hwA, sal, fun k hk => ?_⟩
      have a8 : r .x11 + BitVec.ofNat 64 (16 * 0 + 8) = r .x11 + 8#64 := rfl
      have a16 : r .x11 + BitVec.ofNat 64 (16 * 1) = r .x11 + 16#64 := rfl
      have a24 : r .x11 + BitVec.ofNat 64 (16 * 1 + 8) = r .x11 + 24#64 := rfl
      have a0 : r .x11 + BitVec.ofNat 64 (16 * 0) = r .x11 := BitVec.add_zero _
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · simp only [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, a0, a8]
        exact sliceT_of_slOk h0 hnx hE
      · simp only [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, a16, a24]
        exact sliceT_of_slOk h1 hnx hE
    · unfold Fits; have := csBudget_le e12 hS; omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold CatPreB at hcp
    obtain ⟨hcp, hS', -⟩ := hcp
    unfold CatPre at hcp
    obtain ⟨e2, hS, -, e12, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold CatPostB CatPost
    obtain ⟨hPT, hN⟩ := hP
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 24) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => by
        unfold SretVecOut at h; simpa only [Layouts.Vec.byteSize] using h
    have e : Runtime.ConcatSliceET.lenSum M' (r .x11) (r .x12).toNat =
        (M'.getMem (r .x11 + 8#64)).toNat + (M'.getMem (r .x11 + 24#64)).toNat := by
      rw [e12, show (2#64).toNat = 2 from rfl, lenSum_two]
    refine ⟨⟨b, k1, k2, hPT.1⟩, by rw [hPT.2.1, e], tag_of hC hlim hf ?_, by have := csBudget_le e12 hS'; omega⟩
    unfold SretVecOut; exact slot_ne hC hS

/-- `eq_kernel`'s arguments with no abort, sealed: `EkPre`, four coordinates, the room for `kEk`. -/
@[irreducible] def EkPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  EkPre env ret top regs m r M' ∧ r .x12 = 4#64 ∧ (env.next M').toNat + kEk ≤ env.heapEnd.toNat

/-- After `eq_kernel` with no abort, sealed: `EkPost`, the sponge's tag word kept, `NEXT` within `kEk`. -/
@[irreducible] def EkPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  EkPost env ret top regs m r M' r' m' ∧ m'.getMem (regs .x12) = M'.getMem (regs .x12) ∧
    (env.next m').toNat ≤ (env.next M').toNat + kEk

/-- `eq_kernel`'s charge at four coordinates. -/
theorem eqBudget_eq {r : Reg → Word} {M : MachineState} (h12 : r .x12 = 4#64) :
    Multilinear.EqKernelB.eqBudget r M = kEk := by
  simp only [Multilinear.EqKernelB.eqBudget, Field.ScaledNewB.scaledBudget, h12, kEk]; rfl

/-- A slice with some capacity's `VecOk` is `Placed`. -/
theorem slOk_placed {M : MachineState} {q l : Word} (h : SlOk env M q l) :
    l.toNat = 0 ∨ Runtime.WinB.Placed env M q (16 * l.toNat) := by
  obtain ⟨c, hb, hl, -⟩ := h
  rcases hb with h0 | ⟨-, h2, -⟩
  · exact .inl (by omega)
  · unfold Env.Live at h2; exact .inr (.inl (by omega))

/-- **`eq_kernel`'s no-abort contract at its call**, from `EkPreB` to `EkPostB`. -/
theorem ekB_sealed {p : Lprog (Op Reg) Reg} {j needK : Nat} (hek : EkW env p j needK) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needK (EkPreB env ret top regs m) (EkPostB env ret top regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize) := by
  have hO := hC.tO
  refine Isa.TContract.mono hek (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold EkPreB at hcp
    obtain ⟨hcp, h12, hfit⟩ := hcp
    unfold EkPre at hcp
    obtain ⟨e2, ⟨l1, l2, al⟩, hs, hB⟩ := hcp
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    refine ⟨?_, by unfold Fits; rw [eqBudget_eq h12]; exact hfit, slOk_placed hs⟩
    unfold Multilinear.EqKernelT.PreT
    rw [e2]
    exact ⟨hwS, al, hoS, ekSlice_of hs hB.1.1.2.1⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold EkPreB at hcp
    obtain ⟨hcp, h12, -⟩ := hcp
    unfold EkPre at hcp
    obtain ⟨e2, hS, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold EkPostB EkPost
    obtain ⟨hPT, hN⟩ := hP
    rw [eqBudget_eq h12] at hN
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 24) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => by
        unfold Spec.Whir.SretOut at h; simpa only [Layouts.Vec.byteSize] using h
    refine ⟨⟨b, k1, k2, hPT.1, hPT.2.1⟩, tag_of hC hlim hf ?_, hN⟩
    unfold Spec.Whir.SretOut; exact slot_ne hC hS

/-- After `dot` with no abort, sealed: `DtPost`, the sponge's tag word and `NEXT` kept. -/
@[irreducible] def DtPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  DtPost env ret top regs m r M' r' m' ∧ m'.getMem (regs .x12) = M'.getMem (regs .x12) ∧
    (env.next m').toNat ≤ (env.next M').toNat

/-- **`dot`'s no-abort contract at its call**, from `DtPre` to `DtPostB`. -/
theorem dtB_sealed {p : Lprog (Op Reg) Reg} {j needD : Nat} (hdt : DtW env p j needD) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    HoldsT env p j needD (DtPre env ret top regs m) (DtPostB env ret top regs m) := by
  have hO := hC.tO
  refine Isa.TContract.mono hdt
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold DtPre at hcp
    obtain ⟨e2, e11, e13, h1, h2, hB⟩ := hcp
    rw [e13] at h2
    rw [e11] at h1
    have hnx := hB.1.1.2.1
    obtain ⟨o1, w1, a1⟩ := slOk_own (sp := r .x2) h1 (by decide) hnx
    obtain ⟨o2, w2, a2⟩ := slOk_own (sp := r .x2) h2 (by decide) hnx
    unfold Multilinear.DotSafeT.PreS
    rw [e11, e13]
    exact ⟨rfl, o1, o2, .inr ⟨w1, a1, w2, a2⟩⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold DtPre at hcp
    obtain ⟨e2, -, -, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold DtPostB
    exact ⟨dtPost_of hO hB hlim hf hc hst fun a h => hf.getMem_above (by omega) (BitVec.le_def.1 h) id,
      tag_of hC hlim hf id, by omega⟩

/-- After `E::mul`, sealed: `NEXT` kept. -/
@[irreducible] def MuPost (env : Env) (_r : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) :
    Prop :=
  (env.next m').toNat ≤ (env.next m).toNat

/-- **`E::mul`'s contract with its heap use**, its postcondition sealed. -/
theorem muB_sealed {p : Lprog (Op Reg) Reg} {j needM : Nat} (hem : MuW env p j needM) :
    HoldsT env p j needM (fun _ _ => True) (MuPost env) :=
  Isa.TContract.mono hem (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ⟨⟨ha, hf, hst, by unfold MuPost; omega⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)

end Rv64mc.Proof.Bus.BusBalB.PB
