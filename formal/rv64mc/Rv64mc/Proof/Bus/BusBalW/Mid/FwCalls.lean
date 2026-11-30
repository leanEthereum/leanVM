/-
  Rv64mc.Proof.Bus.BusBalW.Mid.FwCalls

  The framework and forms part's calls (instructions 364 to 428) of `verify_bus_balance` with values, each
  `BusBalT.FwBase`'s sealed pre and post with the values beside them: `gpow` (`gpF_sealed`, `GpowT.specT`'s
  `Gpow.Post`), `closure#2` (`fcF_sealed`, `FrameworkW.FnT` at the weights, `memory`, the two `index_mle`s and the
  share, read from their frame words), `from_elem::<Vec<Form>>` (`fvL_sealed`, at `FvL`: the second total contract
  with each copy as long as the argument, `FromElemVecFormBL.CopyLen`, and the result's buffer live).

  ## Main definitions

  * `FvL`, `GpPostF`, `FcPreF`, `FcPostF`, `FvPostL`

  ## Main results

  * `gpF_sealed`, `fcF_sealed`, `fvL_sealed`
-/

import Rv64mc.Proof.Bus.BusBalW.Mid.FwLem
import Rv64mc.Proof.Layout.FromElemVecFormBL

namespace Rv64mc.Proof.Bus.BusBalW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.TranscriptReprT (OwnedT)
open Rv64mc.Proof.Bus.BusBalT (BaseM FSlot GpPre FcPre FcPost FvPre FvPost dtPost_of slot_post slot_nat frs bufw
  slot_al)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **`from_elem::<Vec<Form>>` with the copies' lengths**: the second total contract's precondition, its
    postcondition, `CopyLen` (each copy as long as the argument) and the result's buffer live (allocated, or the
    dangling pointer of an empty vector, below `NEXT`). -/
abbrev FvL (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Layout.FromElemVecFormT.PreT env)
    (fun regs m r' m' => Layout.FromElemVecFormFreshT.PostT env regs m r' m' ∧
      Layout.FromElemVecFormBL.CopyLen regs m m' ∧ env.Live m' (vecPtr m' (regs .x10)) ((regs .x12).toNat * 24))
    SretVecOut AbortStop

/-- After `gpow`, sealed: `DtPost` and its value. -/
@[irreducible] def GpPostF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  BusBalT.DtPost env ret top regs m r M' r' m' ∧ Spec.Layout.Gpow.Post r M' r' m'

/-- **`gpow`'s functional contract at its call**, from `GpPre` to `GpPostF`. -/
theorem gpF_sealed {p : Lprog (Op Reg) Reg} {j needG : Nat} (hgp : Layout.GpowT.specT env p j needG)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    HoldsT env p j needG (GpPre env ret top regs m) (GpPostF env ret top regs m) (Stop := AbortStop) := by
  refine Isa.TContract.mono hgp (fun ret' top' r M' ⟨⟨he, h2', h3', h4', _, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', trivial, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h.elim)
  have he := hpre.1.1
  have hcp := hpre.1.2.2.2.2.1
  unfold GpPre at hcp
  obtain ⟨e2, hB⟩ := hcp
  have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
  subst e2'
  have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
  unfold GpPostF
  exact ⟨dtPost_of hO hB hlim hf hc hst fun a h => hf.getMem_above (by omega) (BitVec.le_def.1 h) id, hP⟩

/-- `closure#2`'s arguments at the weights `ws`, `memory` `mem`, the `index_mle`s `mi`, `bi` and the share `bs`,
    sealed: `FcPre`, and their values at the words the captures point to (`sp + 0x1c8`, `sp + 0x1e0`, `sp + 0x210`,
    `sp + 0x220`, `sp + 0x230`). -/
@[irreducible] def FcPreF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ws mem : List E)
    (mi bi bs : E) (r : Reg → Word) (M' : MachineState) : Prop :=
  FcPre env ret top regs m r M' ∧
    SliceArgs EListAt M' (vecPtr M' (top + 18446744073709550920#64)) (vecLen M' (top + 18446744073709550920#64))
      (ws.map Model.limbs) ∧
    SliceArgs EListAt M' (vecPtr M' (top + 18446744073709550944#64)) (vecLen M' (top + 18446744073709550944#64))
      (mem.map Model.limbs) ∧
    M'.getMem (top + 18446744073709550992#64) = (Model.limbs mi).1 ∧
    M'.getMem (top + 18446744073709551000#64) = (Model.limbs mi).2 ∧
    M'.getMem (top + 18446744073709551008#64) = (Model.limbs bi).1 ∧
    M'.getMem (top + 18446744073709551016#64) = (Model.limbs bi).2 ∧
    M'.getMem (top + 18446744073709551024#64) = (Model.limbs bs).1 ∧
    M'.getMem (top + 18446744073709551032#64) = (Model.limbs bs).2

/-- After `closure#2`, sealed: `FcPost`, and `frameworkRust`'s three fingerprints at the slot's pointer. -/
@[irreducible] def FcPostF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ws mem : List E)
    (mi bi bs : E) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  FcPost env ret top regs m r M' r' m' ∧ vecLen m' (r .x10) = 3#64 ∧
    ∃ fp, Model.frameworkRust ws mem mi bi bs (Model.ofLimbsW (r .x12, r .x13)) (Model.ofLimbsW (r .x14, r .x15))
      (Model.ofLimbsW (r .x16, r .x17)) = some fp ∧ EListAt m' (vecPtr m' (r .x10)) (fp.map Model.limbs)

/-- **`closure#2`'s functional contract at its call**, from `FcPreF` to `FcPostF`. -/
theorem fcF_sealed {p : Lprog (Op Reg) Reg} {j needF : Nat} (hfc : FrameworkW.FnT env p j needF)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0) (ws mem : List E) (mi bi bs : E) :
    HoldsT env p j needF (FcPreF env ret top regs m ws mem mi bi bs) (FcPostF env ret top regs m ws mem mi bi bs)
      FrameworkT.Out (Stop := AbortStop) := by
  refine Isa.TContract.mono (hfc ws mem mi bi bs) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold FcPreF FcPre at hcp
    obtain ⟨⟨e2, ⟨l1, l2, al⟩, e11, c0, c1, c2, c3, c4, hW, hMe, hB⟩, sw, sm, i1, i2, b1, b2, s1, s2⟩ := hcp
    have hnx := hB.1.1.2.1
    have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    have fw : ∀ c : Word, 18446744073709550464 ≤ c.toNat → c.toNat ≤ 18446744073709551504 → c.toNat % 8 = 0 →
        (top + 18446744073709550464#64).toNat ≤ (top + c).toNat ∧ InWin env (top + c) 40 ∧
          (top + c).toNat % 8 = 0 := fun c h1 h2 h3 => by
      have hs := slot_nat hlim h1 (by omega)
      exact ⟨by omega, (frs hO hB hlim htop (a := top + c) (n := 40) hs.1 (by omega)).1, slot_al h16 h3⟩
    have w16 : ∀ c : Word, 18446744073709550464 ≤ c.toNat → c.toNat ≤ 18446744073709551504 → c.toNat % 8 = 0 →
        (top + 18446744073709550464#64).toNat ≤ (top + c).toNat ∧ InWin env (top + c) 16 ∧
          (top + c).toNat % 8 = 0 := fun c h1 h2 h3 => by
      obtain ⟨a, b, c⟩ := fw c h1 h2 h3
      exact ⟨a, b.sub (Nat.le_refl _) (by omega), c⟩
    have w24 : ∀ c : Word, 18446744073709550464 ≤ c.toNat → c.toNat ≤ 18446744073709551504 → c.toNat % 8 = 0 →
        (top + 18446744073709550464#64).toNat ≤ (top + c).toNat ∧ InWin env (top + c) 24 ∧
          (top + c).toNat % 8 = 0 := fun c h1 h2 h3 => by
      obtain ⟨a, b, c⟩ := fw c h1 h2 h3
      exact ⟨a, b.sub (Nat.le_refl _) (by omega), c⟩
    obtain ⟨hwS, -, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    unfold FrameworkW.PreF FrameworkT.PreT
    rw [e2, e11]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [c0, c1, c2, c3, c4]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    obtain ⟨a0, b0, d0⟩ := w24 18446744073709550920#64 (by decide) (by decide) (by decide)
    obtain ⟨a1, b1', d1⟩ := w16 18446744073709550992#64 (by decide) (by decide) (by decide)
    obtain ⟨a2, b2', d2⟩ := w24 18446744073709550944#64 (by decide) (by decide) (by decide)
    obtain ⟨a3, b3, d3⟩ := w16 18446744073709551008#64 (by decide) (by decide) (by decide)
    obtain ⟨a4, b4, d4⟩ := w16 18446744073709551024#64 (by decide) (by decide) (by decide)
    obtain ⟨a5, b5, d5⟩ := fw 18446744073709551064#64 (by decide) (by decide) (by decide)
    have q0 := bufw hW hnx
    have q2 := bufw hMe hnx
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at q0 q2
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecLen_eq] at sw sm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at sw sm
    refine ⟨⟨by omega, hwS, al, a5, b5, d5, a0, b0, d0, q0, a1, b1', d1, a2, b2', d2, q2, a3, b3, d3, a4, b4, d4⟩,
      sw, sm, ?_, ?_, ?_⟩
    all_goals simp only [EAt, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
    exacts [⟨i1, i2⟩, ⟨b1, b2⟩, ⟨s1, s2⟩]
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold FcPreF FcPre at hcp
    obtain ⟨⟨e2, hS, -, -, -, -, -, -, -, -, hB⟩, -⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold FcPostF FcPost
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 24) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => by
        unfold FrameworkT.Out at h; simpa only [Layouts.Vec.byteSize] using h
    obtain ⟨⟨hV, hl⟩, fp, hfp, hE⟩ := hP
    exact ⟨⟨b, k1, k2, hV⟩, hl, fp, hfp, hE⟩

/-- After `from_elem::<Vec<Form>>`, sealed: `FvPost`, `CopyLen`, the result's buffer live. -/
@[irreducible] def FvPostL (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  FvPost env ret top regs m r M' r' m' ∧ Layout.FromElemVecFormBL.CopyLen r M' m' ∧
    env.Live m' (vecPtr m' (r .x10)) ((r .x12).toNat * 24)

/-- **`from_elem::<Vec<Form>>`'s contract with the copies' lengths at its call**, from `FvPre` to `FvPostL`. -/
theorem fvL_sealed {p : Lprog (Op Reg) Reg} {j needF : Nat} (hfv : FvL env p j needF)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needF (FvPre env ret top regs m) (FvPostL env ret top regs m) SretVecOut (Stop := AbortStop) := by
  refine Isa.TContract.mono hfv (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold FvPre at hcp
    obtain ⟨e2, ⟨l1, l2, al⟩, ⟨s1, s2, sal⟩, hV, h24, hB⟩ := hcp
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    obtain ⟨-, hoA, -, -⟩ := frs hO hB hlim htop (a := r .x11) (n := 24) s1 (by omega)
    have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    unfold Layout.FromElemVecFormT.PreT SretPre
    rw [e2]
    exact ⟨hoS, by omega, hwS, al, hoA, hV, h24⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold FvPre at hcp
    obtain ⟨e2, hS, -, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold FvPostL FvPost
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 24) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => by
        unfold SretVecOut at h; simpa only [Layouts.Vec.byteSize] using h
    exact ⟨⟨b, k1, k2, hP.1⟩, hP.2.1, hP.2.2⟩

end Rv64mc.Proof.Bus.BusBalW.Mid
