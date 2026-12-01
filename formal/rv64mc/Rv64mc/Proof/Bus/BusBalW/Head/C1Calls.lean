/-
  Rv64mc.Proof.Bus.BusBalW.Head.C1Calls

  The calls of `verify_bus_balance`'s head from the claims' closure to the third claim (instructions 164 to 182) with
  values, sealed over `BusBalT`'s total seals: `try_map` (`tm_sealedF`, over `TryMapW.FnT` at the point `pt` and the
  values `vs`: the two claims at the slot) and `From` (`fr_sealedF`, over `ClaimsFromW.FnT` at the claims `c0`, `c1`:
  a live vector of them). A call's keep fact gives `TrK` when it writes only the frame (`trK_call`).

  ## Main definitions

  * `TmPreF`, `TmPostF`, `FrPreF`, `FrPostF`

  ## Main results

  * `tm_sealedF`, `fr_sealedF`, `trK_call`
-/

import Rv64mc.Proof.Bus.BusBalW.Head.Sc
import Rv64mc.Proof.Bus.BusBalT.Cl1
import Rv64mc.Proof.Bus.TryMapW
import Rv64mc.Proof.Bus.ClaimsFromW
import Rv64mc.Proof.Runtime.EBufW

namespace Rv64mc.Proof.Bus.BusBalW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (BaseM FSlot TmPre TmPost FrPre FrPost frs slot_post)
open Rv64mc.Proof.Transcript.TranscriptReprT (OwnedT)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- `try_map`'s arguments at `pt`, `vs`, sealed: `TmPre` and the closure's point and values. -/
@[irreducible] def TmPreF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (pt vs : List E)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  TmPre env ret top regs m r M' ∧
    SliceArgs EListAt M' (M'.getMem (r .x11 + 8#64)) (M'.getMem (r .x11 + 16#64)) (pt.map Model.limbs) ∧
    SliceArgs EListAt M' (M'.getMem (M'.getMem (r .x11 + 24#64) + 8#64))
      (M'.getMem (M'.getMem (r .x11 + 24#64) + 16#64)) (vs.map Model.limbs)

/-- After `try_map`, sealed: `TmPost` and the two claims at the slot. -/
@[irreducible] def TmPostF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (pt vs : List E)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  TmPost env ret top regs m r M' r' m' ∧
    ArrayAt Layouts.ColumnClaim.byteSize (Spec.Bus.ColumnClaimAt env) m' (r .x10) (TryMapW.claimsOf pt vs)

/-- **`try_map`'s functional contract at its call**, from `TmPreF` to `TmPostF`. -/
theorem tm_sealedF {p : Lprog (Op Reg) Reg} {j needT : Nat} (htm : TryMapW.FnT env p j needT)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (pt vs : List E) :
    HoldsT env p j needT (TmPreF env ret top regs m pt vs) (TmPostF env ret top regs m pt vs)
      (fun regs _ => InRange (regs .x10) (2 * Layouts.ColumnClaim.byteSize)) (Stop := AbortStop) := by
  refine Isa.TContract.mono (htm pt vs) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold TmPreF at hcp
    obtain ⟨hcp, s1, s2⟩ := hcp
    unfold TmPre at hcp
    obtain ⟨e2, ⟨l1, l2, al⟩, ⟨c1, c2, ca⟩, hb, ⟨v1, v2, -⟩, hv, hB⟩ := hcp
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 96) l1 (by omega)
    obtain ⟨hwC, hoC, -, -⟩ := frs hO hB hlim htop (a := r .x11) (n := 32) c1 (by omega)
    obtain ⟨-, hoV, -, -⟩ := frs hO hB hlim htop (a := M'.getMem (r .x11 + 24#64)) (n := 24) v1 (by omega)
    refine ⟨?_, s1, s2⟩
    unfold TryMapT.PreT TryMapT.ClosureT
    rw [e2]
    exact ⟨hoS, hwS, al, hwC, ca, hoC, hb, hv, hoV⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold TmPreF at hcp
    obtain ⟨hcp, -, -⟩ := hcp
    unfold TmPre at hcp
    obtain ⟨e2, hS, -, -, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold TmPostF TmPost
    obtain ⟨hP, hA⟩ := hP
    unfold TryMapT.PostT TryMapT.ClaimT at hP
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 96) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => h
    exact ⟨⟨b, k1, k2, hP.1.1, hP.2.1⟩, hA⟩

/-- `From`'s arguments at `c0`, `c1`, sealed: `FrPre` and the array holding them. -/
@[irreducible] def FrPreF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (c0 c1 : ColumnClaim)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  FrPre env ret top regs m r M' ∧
    ArrayAt Layouts.ColumnClaim.byteSize (Spec.Bus.ColumnClaimAt env) M' (r .x11) [c0, c1]

/-- After `From`, sealed: `FrPost` and a live vector of `[c0, c1]` at the slot. -/
@[irreducible] def FrPostF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (c0 c1 : ColumnClaim)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  FrPost env ret top regs m r M' r' m' ∧
    LiveVecAt env Layouts.ColumnClaim.byteSize
      (ArrayAt Layouts.ColumnClaim.byteSize (Spec.Bus.ColumnClaimAt env)) m' (r .x10) [c0, c1]

/-- **`From`'s functional contract at its call**, from `FrPreF` to `FrPostF`. -/
theorem fr_sealedF {p : Lprog (Op Reg) Reg} {j needF : Nat} (hfr : ClaimsFromW.FnT env p j needF)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (c0 c1 : ColumnClaim) :
    HoldsT env p j needF (FrPreF env ret top regs m c0 c1) (FrPostF env ret top regs m c0 c1) SretVecOut
      (Stop := AbortStop) := by
  refine Isa.TContract.mono (hfr c0 c1) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold FrPreF at hcp
    obtain ⟨hcp, hA⟩ := hcp
    unfold FrPre at hcp
    obtain ⟨e2, ⟨l1, l2, al⟩, ⟨c1', c2, ca⟩, hB⟩ := hcp
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    obtain ⟨hwC, hoC, -, -⟩ := frs hO hB hlim htop (a := r .x11) (n := 96) c1' (by omega)
    have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    unfold ClaimsFromW.PreF ClaimsFromT.FromPreT SretPre
    rw [e2]
    exact ⟨⟨hoS, hwS, al, hwC, hoC⟩, by rw [hsp]; omega, ca, hA⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold FrPreF at hcp
    obtain ⟨hcp, -⟩ := hcp
    unfold FrPre at hcp
    obtain ⟨e2, hS, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold FrPostF FrPost
    obtain ⟨hP, hV⟩ := hP
    unfold ClaimsFromT.FromPostT at hP
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 24) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => h
    exact ⟨⟨b, k1, k2, hP⟩, hV⟩

/-- **`TrK` across a call** from the stack pointer `sp`, at least the heap's end, whose writes `P` lie below `top`. -/
theorem trK_call {P : Word → Prop} {sp : Word} {X Y : MachineState}
    (keep : ∀ x : Word, x.toNat < (env.next X).toNat ∨ sp.toNat ≤ x.toNat → ¬ P x → Y.getMem x = X.getMem x)
    (hn : (env.next X).toNat ≤ (env.next Y).toNat) (hnX : (env.next X).toNat ≤ env.heapEnd.toNat)
    (hsp : env.heapEnd.toNat ≤ sp.toNat) (hsp2 : sp.toNat ≤ top.toNat)
    (hP : ∀ x : Word, P x → sp.toNat ≤ x.toNat ∧ x.toNat < top.toNat) : TrK env top X Y := by
  refine ⟨hn, fun b hb => keep b ?_ fun h => ?_⟩
  · rcases hb with hb | hb
    · exact .inl hb
    · exact .inr (by omega)
  · have := hP b h
    rcases hb with hb | hb <;> omega

end Rv64mc.Proof.Bus.BusBalW.Head

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Head.tm_sealedF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Head.tm_sealedF
