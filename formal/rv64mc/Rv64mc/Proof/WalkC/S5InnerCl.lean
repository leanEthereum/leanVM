/-
  Rv64mc.Proof.WalkC.S5InnerCl

  `clone::<E>`'s combined contract at the column claims' inner loop's call (template label 353) in `walk`'s combined
  part `S5C`: `WalkB.clSealedB`'s no-abort contract joined (`HoldsT.and_post`) with track P13a's second functional
  contract `CloneEFP.CloneSpecP` (finding F6) at the source's elements `es`: the clone at `sp + 0x458` holds `es`, and
  an empty clone's pointer is the dangling `8`, `Live` (`DstT`), which `ColumnClaimAt` asks of a claim's point.

  ## Main definitions

  * `DstT`, `ClPC`, `ClQC`

  ## Main results

  * `clSealedC`
-/

import Rv64mc.Proof.WalkC.S5Loop
import Rv64mc.Proof.WalkB.S5Inner
import Rv64mc.Proof.Runtime.CloneEFP

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT (Ctx sp H5 ClP)
open Rv64mc.Proof.WalkB (ClPB ClQB clSealedB)
open Rv64mc.Proof.Runtime.CloneEF (Src dst_elim)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The clone at `sp + 0x458` holds `es`**, its buffer allocated since `M` unless empty, and when `es` is empty its
    pointer is the dangling `8`, `Live`. -/
def DstT (env : Env) (es : List (Word × Word)) (top : Word) (M M' : MachineState) : Prop :=
  EListAt M' (vecPtr M' (top + 18446744073709551464#64)) es ∧
    (es.length = 0 ∨ env.Fresh M M' (vecPtr M' (top + 18446744073709551464#64)) (es.length * 16)) ∧
    (es.length = 0 → vecPtr M' (top + 18446744073709551464#64) = 8#64 ∧
      env.Live M' (vecPtr M' (top + 18446744073709551464#64)) 0)

/-- `clone`'s combined precondition at label 353: `ClPB` and the source holding `es`. -/
@[irreducible] def ClPC (env : Env) (ret top : Word) (regs : Reg → Word) (m Ms : MachineState) (c0 q0 c q l : Word)
    (es : List (Word × Word)) (r : Reg → Word) (M : MachineState) : Prop :=
  ClPB env ret top regs m Ms c0 q0 c q l r M ∧ Src es r M

/-- `clone`'s combined postcondition at label 353: `ClQB` and `DstT`. -/
@[irreducible] def ClQC (env : Env) (ret top : Word) (regs : Reg → Word) (m Ms : MachineState) (c0 q0 c q l : Word)
    (es : List (Word × Word)) (r : Reg → Word) (M : MachineState) (r' : Reg → Word) (M' : MachineState) : Prop :=
  ClQB env ret top regs m Ms c0 q0 c q l r M r' M' ∧ DstT env es top M M'

/-- **`clone`'s combined contract at label 353**, from `ClPC` to `ClQC`. -/
theorem clSealedC {p : Lprog (Op Reg) Reg} {j needC : Nat}
    (hcl : HoldsT env p j needC (Runtime.CloneB.ClonePreB env 16)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.CloneB.cloneBudget 16 regs m) SretVecOut)
    (hF6 : Runtime.CloneEFP.CloneSpecP env p j needC)
    {ret top : Word} {regs : Reg → Word} {m : MachineState}
    (hC : Ctx env top regs m) {Ms : MachineState} {c0 q0 c q l : Word} (hH : H5 env top regs m Ms c0 q0)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (es : List (Word × Word)) :
    HoldsT env p j needC (ClPC env ret top regs m Ms c0 q0 c q l es) (ClQC env ret top regs m Ms c0 q0 c q l es)
      SretVecOut := by
  have hl := env.layout
  have htl := top.isLt
  have ehs : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
  have hB := clSealedB (ret := ret) (Ms := Ms) (c0 := c0) (q0 := q0) (c := c) (q := q) (l := l) hcl hC hH hlim htop
    hal
  have hB' : HoldsT env p j needC (ClPC env ret top regs m Ms c0 q0 c q l es)
      (ClQB env ret top regs m Ms c0 q0 c q l) SretVecOut :=
    Isa.TContract.mono hB (fun _ _ _ _ ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
      ⟨⟨he, h2', h3', h4', by unfold ClPC at hcp; exact hcp.1, h6'⟩, hW'⟩) (fun _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ h => h)
  have hF : HoldsT env p j needC (ClPC env ret top regs m Ms c0 q0 c q l es) (fun _ M _ M' => DstT env es top M M')
      SretVecOut AbortStop := by
    refine Isa.TContract.mono (hF6 es) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
      ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
      (fun _ _ _ _ _ _ _ h => h)
    · unfold ClPC at hcp
      obtain ⟨hcp, hsrc⟩ := hcp
      unfold ClPB at hcp
      obtain ⟨hcp, -, -⟩ := hcp
      unfold ClP at hcp
      obtain ⟨e2, e10, hb, -⟩ := hcp
      have esp : (sp top).toNat = top.toNat - 1264 := by tn
      refine ⟨⟨⟨.inr (by rw [e2, e10, ehs, esp]; omega), by rw [e10, ehs]; simp only [Layouts.Vec.byteSize]; omega⟩,
        ?_, by rw [e10, ehs]; omega, hb⟩, hsrc⟩
      unfold Runtime.MemsetT.InWin; rw [e10, ehs]; simp only [Layouts.Vec.byteSize]; right; omega
    · have hcp := hpre.1.2.2.2.2.1
      unfold ClPC at hcp
      obtain ⟨hcp, hsrc⟩ := hcp
      unfold ClPB ClP at hcp
      obtain ⟨⟨-, e10, -, -⟩, -, -⟩ := hcp
      unfold Src at hsrc
      obtain ⟨-, hlen, -⟩ := hsrc
      obtain ⟨⟨⟨-, -, hfr⟩, hD⟩, hP0⟩ := hP
      have hD' := dst_elim hD
      rw [e10] at hD'
      rw [e10, hlen] at hfr
      refine ⟨⟨ha, hf, hst, hD'.1, hfr, fun h0 => ?_⟩, hc⟩
      have := Runtime.CloneEFP.ptr0_elim hP0 (by rw [hlen, h0])
      rwa [e10] at this
  refine Isa.TContract.mono (hB'.and_post hF) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨hab, hfr, hst, hQ, hD⟩, hc⟩ => ⟨⟨hab, hfr, hst, ?_⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  unfold ClQC
  exact ⟨hQ, hD⟩

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.clSealedC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.clSealedC
