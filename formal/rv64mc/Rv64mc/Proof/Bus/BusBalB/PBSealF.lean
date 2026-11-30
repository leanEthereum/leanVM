/-
  Rv64mc.Proof.Bus.BusBalB.PBSealF

  The framework and forms part's callees (instructions 364 to 428) sealed at their calls with no abort:
  `BusBalT.FwBase`'s sealed pre- and postconditions with the sponge's tag word kept and the charges (`gpow` none,
  `closure#2` `55` under its `LenOk`, `from_elem::<Form>` `512`, `from_elem::<Vec<Form>>` `kFev` for six copies of
  three empty `Form`s, `FromElemVecFormB.srcB_empty3`).

  `from_elem::<Vec<Form>>`'s no-abort contract (`BoolB2c5.fromElemVecFormW`) states each copy's buffer but not its
  length; the forms at the side loop's head (`FormsInit`) need each copy of the three `Form`s to have three. The part
  takes it in the stronger form `FvWL` (`fromElemVecFormW`'s with `CopyLen`: every element as long as the argument).

  ## Main definitions

  * `GpW`, `FcW`, `FeW`, `CopyLen`, `FvWL`, `kFev`, `FcPreB`, `FcPostB`, `FePreB`, `FePostB`, `FvPreB`, `FvPostB`

  ## Main results

  * `gpB_sealed`, `fcB_sealed`, `feB_sealed`, `fvB_sealed`
-/

import Rv64mc.Proof.Bus.BusBalB.PBSeal
import Rv64mc.Proof.Bus.FrameworkB
import Rv64mc.Proof.Layout.FromElemFormB
import Rv64mc.Proof.Layout.FromElemVecFormB

namespace Rv64mc.Proof.Bus.BusBalB.PB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT)
open Rv64mc.Proof.Bus.BusBalT

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-! ## The callees' no-abort contracts with their heap use -/

/-- `gpow` keeping `NEXT` (`BoolB1e.gpowW`). -/
abbrev GpW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun _ _ => True)
    (fun regs m r' m' => Spec.Layout.Gpow.Post regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

/-- `closure#2` with no abort (`BoolB2c.frameworkW`). -/
abbrev FcW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (FrameworkB.PreB env)
    (fun regs m r' m' => FrameworkT.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + FrameworkB.fwBudget regs m) FrameworkT.Out

/-- `from_elem::<Form>` with no abort (`BoolB1a4.fromElemFormW`). -/
abbrev FeW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Layout.FromElemFormB.PreB env)
    (fun regs m r' m' => Layout.FromElemFormT.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Layout.FromElemFormB.fefBudget regs m) SretVecOut

/-- **Every copy as long as the argument**: the `n` `Vec<Form>`s of the result at `a0` each of the element's (`a1`)
    length. -/
def CopyLen (regs : Reg → Word) (m : MachineState) (m' : MachineState) : Prop :=
  ∀ i, i < (regs .x12).toNat →
    vecLen m' (vecPtr m' (regs .x10) + BitVec.ofNat 64 (24 * i)) = vecLen m (regs .x11)

/-- `from_elem::<Vec<Form>>` with no abort (`BoolB2c5.fromElemVecFormW`'s form), with `CopyLen`. -/
abbrev FvWL (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Layout.FromElemVecFormB.PreB env)
    (fun regs m r' m' => (Layout.FromElemVecFormFreshT.PostT env regs m r' m' ∧ CopyLen regs m m') ∧
      (env.next m').toNat ≤ (env.next m).toNat + Layout.FromElemVecFormB.fevBudget regs m)
    SretVecOut

/-- `from_elem::<Vec<Form>>`'s charge: six copies of three empty `Form`s. -/
def kFev : Nat := 751

/-! ## The calls, sealed -/

/-- **`gpow`'s contract at its call**, from `GpPre` to `DtPostB`. -/
theorem gpB_sealed {p : Lprog (Op Reg) Reg} {j needG : Nat} (hgp : GpW env p j needG) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    HoldsT env p j needG (GpPre env ret top regs m) (DtPostB env ret top regs m) := by
  have hO := hC.tO
  refine Isa.TContract.mono hgp (fun ret' top' r M' ⟨⟨he, h2', h3', h4', _, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', trivial, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  have he := hpre.1.1
  have hcp := hpre.1.2.2.2.2.1
  unfold GpPre at hcp
  obtain ⟨e2, hB⟩ := hcp
  have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
  subst e2'
  have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
  unfold DtPostB
  exact ⟨dtPost_of hO hB hlim hf hc hst fun a h => hf.getMem_above (by omega) (BitVec.le_def.1 h) id,
    tag_of hC hlim hf id, by omega⟩

/-- `closure#2`'s arguments with no abort, sealed: `FcPre`, the weights' sixteen elements, `memory`'s `MemLen`, the
    room for `55`. -/
@[irreducible] def FcPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  FcPre env ret top regs m r M' ∧ vecLen M' (top + 18446744073709550920#64) = 16#64 ∧ MemLen top M' ∧
    (env.next M').toNat + 55 ≤ env.heapEnd.toNat

/-- After `closure#2` with no abort, sealed: `FcPost`, the result's three elements, the sponge's tag word kept,
    `NEXT` within `55`. -/
@[irreducible] def FcPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  FcPost env ret top regs m r M' r' m' ∧ vecLen m' (r .x10) = 3#64 ∧ m'.getMem (regs .x12) = M'.getMem (regs .x12) ∧
    (env.next m').toNat ≤ (env.next M').toNat + 55

/-- **`closure#2`'s no-abort contract at its call**, from `FcPreB` to `FcPostB`. -/
theorem fcB_sealed {p : Lprog (Op Reg) Reg} {j needF : Nat} (hfc : FcW env p j needF) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0) :
    HoldsT env p j needF (FcPreB env ret top regs m) (FcPostB env ret top regs m) FrameworkT.Out := by
  have hO := hC.tO
  refine Isa.TContract.mono hfc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold FcPreB at hcp
    obtain ⟨hcp, hwl, hml, hfit⟩ := hcp
    have hcp' := hcp
    unfold FcPre at hcp'
    obtain ⟨-, -, e11, c0, -, c2, -, -, -, -, -⟩ := hcp'
    refine ⟨?_, ⟨?_, ?_⟩, by unfold Fits FrameworkB.fwBudget; exact hfit⟩
    · unfold FcPre at hcp
      obtain ⟨e2, ⟨l1, l2, al⟩, e11, c0, c1, c2, c3, c4, hW, hMe, hB⟩ := hcp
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
      unfold FrameworkT.PreT
      rw [e2, e11]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [c0, c1, c2, c3, c4]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      obtain ⟨a0, b0, d0⟩ := w24 18446744073709550920#64 (by decide) (by decide) (by decide)
      obtain ⟨a1, b1, d1⟩ := w16 18446744073709550992#64 (by decide) (by decide) (by decide)
      obtain ⟨a2, b2, d2⟩ := w24 18446744073709550944#64 (by decide) (by decide) (by decide)
      obtain ⟨a3, b3, d3⟩ := w16 18446744073709551008#64 (by decide) (by decide) (by decide)
      obtain ⟨a4, b4, d4⟩ := w16 18446744073709551024#64 (by decide) (by decide) (by decide)
      obtain ⟨a5, b5, d5⟩ := fw 18446744073709551064#64 (by decide) (by decide) (by decide)
      have q0 := bufw hW hnx
      have q2 := bufw hMe hnx
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at q0 q2
      exact ⟨by omega, hwS, al, a5, b5, d5, a0, b0, d0, q0, a1, b1, d1, a2, b2, d2, q2, a3, b3, d3, a4, b4, d4⟩
    · rw [e11, c0, ← Runtime.VecHdrT.vecLen_eq, hwl]; decide
    · rw [e11, BitVec.add_assoc, show (18446744073709551064#64 : Word) + 16#64 = 18446744073709551080#64 from rfl,
        c2, ← Runtime.VecHdrT.vecLen_eq]
      exact hml
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold FcPreB at hcp
    obtain ⟨hcp, -, -, -⟩ := hcp
    unfold FcPre at hcp
    obtain ⟨e2, hS, -, -, -, -, -, -, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold FcPostB FcPost
    obtain ⟨hPT, hN⟩ := hP
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 24) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => by
        unfold FrameworkT.Out at h; simpa only [Layouts.Vec.byteSize] using h
    refine ⟨⟨b, k1, k2, hPT.1⟩, hPT.2, tag_of hC hlim hf ?_, by unfold FrameworkB.fwBudget at hN; omega⟩
    unfold FrameworkT.Out; exact slot_ne hC hS

/-- `from_elem::<Form>`'s arguments with no abort, sealed: `FePre`, the room for `512`. -/
@[irreducible] def FePreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  FePre env ret top regs m r M' ∧ (env.next M').toNat + 512 ≤ env.heapEnd.toNat

/-- After `from_elem::<Form>` with no abort, sealed: `FePost`, the sponge's tag word kept, `NEXT` within `512`. -/
@[irreducible] def FePostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  FePost env ret top regs m r M' r' m' ∧ m'.getMem (regs .x12) = M'.getMem (regs .x12) ∧
    (env.next m').toNat ≤ (env.next M').toNat + 512

/-- **`from_elem::<Form>`'s no-abort contract at its call**, from `FePreB` to `FePostB`. -/
theorem feB_sealed {p : Lprog (Op Reg) Reg} {j needF : Nat} (hfe : FeW env p j needF) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needF (FePreB env ret top regs m) (FePostB env ret top regs m) SretVecOut := by
  have hO := hC.tO
  refine Isa.TContract.mono hfe (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold FePreB at hcp
    obtain ⟨hcp, hfit⟩ := hcp
    refine ⟨?_, by unfold Fits Layout.FromElemFormB.fefBudget; exact hfit⟩
    unfold FePre at hcp
    obtain ⟨e2, ⟨l1, l2, al⟩, ⟨s1, s2, sal⟩, h0, h16, hB⟩ := hcp
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    obtain ⟨hwA, hoA, -, -⟩ := frs hO hB hlim htop (a := r .x11) (n := 24) s1 (by omega)
    unfold Layout.FromElemFormT.PreT SretPre
    rw [e2]
    exact ⟨hoS, hwS, al, hoA, vecT_e hwA sal h0 h16, by rw [Runtime.VecHdrT.vecLen_eq, h16]⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold FePreB at hcp
    obtain ⟨hcp, -⟩ := hcp
    unfold FePre at hcp
    obtain ⟨e2, hS, -, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold FePostB FePost
    obtain ⟨hPT, hN⟩ := hP
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 24) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => by
        unfold SretVecOut at h; simpa only [Layouts.Vec.byteSize] using h
    refine ⟨⟨b, k1, k2, hPT⟩, tag_of hC hlim hf ?_, by unfold Layout.FromElemFormB.fefBudget at hN; omega⟩
    unfold SretVecOut; exact slot_ne hC hS

/-- `from_elem::<Vec<Form>>`'s arguments with no abort, sealed: `FvPre`, at most six copies of three empty `Form`s,
    the room for `kFev`. -/
@[irreducible] def FvPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  FvPre env ret top regs m r M' ∧ (r .x12).toNat ≤ 6 ∧ vecLen M' (r .x11) = 3#64 ∧
    (∀ i, i < 3 → vecLen M' (vecPtr M' (r .x11) + BitVec.ofNat 64 (24 * i)) = 0#64) ∧
    (env.next M').toNat + kFev ≤ env.heapEnd.toNat

/-- After `from_elem::<Vec<Form>>` with no abort, sealed: `FvPost`, `CopyLen`, the sponge's tag word kept, `NEXT`
    within `kFev`. -/
@[irreducible] def FvPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  FvPost env ret top regs m r M' r' m' ∧ CopyLen r M' m' ∧ m'.getMem (regs .x12) = M'.getMem (regs .x12) ∧
    (env.next m').toNat ≤ (env.next M').toNat + kFev

/-- `from_elem::<Vec<Form>>`'s charge at six copies of three empty `Form`s at most. -/
theorem fevBudget_le {r : Reg → Word} {M : MachineState} (h12 : (r .x12).toNat ≤ 6) (h3 : vecLen M (r .x11) = 3#64)
    (h0 : ∀ i, i < 3 → vecLen M (vecPtr M (r .x11) + BitVec.ofNat 64 (24 * i)) = 0#64) :
    Layout.FromElemVecFormB.fevBudget r M ≤ kFev := by
  unfold Layout.FromElemVecFormB.fevBudget kFev
  rw [Layout.FromElemVecFormB.srcB_empty3 h3 h0]
  omega

/-- **`from_elem::<Vec<Form>>`'s no-abort contract at its call**, from `FvPreB` to `FvPostB`. -/
theorem fvB_sealed {p : Lprog (Op Reg) Reg} {j needF : Nat} (hfv : FvWL env p j needF) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needF (FvPreB env ret top regs m) (FvPostB env ret top regs m) SretVecOut := by
  have hO := hC.tO
  refine Isa.TContract.mono hfv (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold FvPreB at hcp
    obtain ⟨hcp, h12, h3, h0, hfit⟩ := hcp
    refine ⟨?_, by unfold Fits; have := fevBudget_le h12 h3 h0; omega⟩
    unfold FvPre at hcp
    obtain ⟨e2, ⟨l1, l2, al⟩, ⟨s1, s2, sal⟩, hV, h24, hB⟩ := hcp
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    obtain ⟨-, hoA, -, -⟩ := frs hO hB hlim htop (a := r .x11) (n := 24) s1 (by omega)
    have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    unfold Layout.FromElemVecFormT.PreT SretPre
    rw [e2]
    exact ⟨hoS, by omega, hwS, al, hoA, hV, h24⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold FvPreB at hcp
    obtain ⟨hcp, h12, h3, h0, -⟩ := hcp
    unfold FvPre at hcp
    obtain ⟨e2, hS, -, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold FvPostB FvPost
    obtain ⟨⟨hPT, hCL⟩, hN⟩ := hP
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 24) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => by
        unfold SretVecOut at h; simpa only [Layouts.Vec.byteSize] using h
    refine ⟨⟨b, k1, k2, hPT⟩, hCL, tag_of hC hlim hf ?_, by have := fevBudget_le h12 h3 h0; omega⟩
    unfold SretVecOut; exact slot_ne hC hS

end Rv64mc.Proof.Bus.BusBalB.PB
