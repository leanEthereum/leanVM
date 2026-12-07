/-
  Rv64mc.Proof.Layout.FlushesArith.Total

  **`verifier::layout::flushes_arith` meets `FlushesArithC`**: `total_of_parts` (`Parts.lean`) applied to the parts'
  theorems (`F1.lean`, `F2.lean`, `M1.lean` to `M5.lean`, `A1.lean`, `A2.lean`, `Ret.lean`). The run's fixed facts
  `Fx` come from the entry's `HoldsTH` precondition (`fx_of_pre`), given the template, its link, the image's
  allocator and the two constant arrays the code reads. At the faithful image (`total_image`), the callees'
  contracts are their image theorems.

  ## Main results

  * `fx_of_pre`: `Fx` from the entry's precondition
  * `total_of`: `FlushesArithC` over any program holding the template, given the callees
  * `total_image`: `FlushesArithC` at the faithful image
-/

import Rv64mc.Proof.Layout.FlushesArith.F1
import Rv64mc.Proof.Layout.FlushesArith.F2
import Rv64mc.Proof.Layout.FlushesArith.M1
import Rv64mc.Proof.Layout.FlushesArith.M2
import Rv64mc.Proof.Layout.FlushesArith.M3
import Rv64mc.Proof.Layout.FlushesArith.M4
import Rv64mc.Proof.Layout.FlushesArith.M5
import Rv64mc.Proof.Layout.FlushesArith.A1
import Rv64mc.Proof.Layout.FlushesArith.A2
import Rv64mc.Proof.Layout.FlushesArith.Ret
import Rv64mc.Proof.Layout.FlushesArith.T
import Rv64mc.Proof.Layout.ColImage
import Rv64mc.Proof.Layout.ProdImage
import Rv64mc.Proof.Layout.AddScaledImage
import Rv64mc.Proof.Layout.Flushes.StateDerivedImage
import Rv64mc.Proof.Layout.Flushes.MemoryImage
import Rv64mc.Proof.Layout.Flushes.MemoryColsImage
import Rv64mc.Proof.Layout.Flushes.BytecodeImage
import Rv64mc.Proof.Field.EPow
import Rv64mc.Proof.Alloc.AllocateFirstFitImage
import Rv64mc.Proof.Alloc.DeallocateImage
import Rv64mc.Proof.Alloc.Halt
import Rv64mc.Gen.Link.Verifier.Layout

namespace Rv64mc.Proof.Layout.FlushesArith

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Proof.Heap
open Rv64mc.Proof.Shared Rv64mc.Proof.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.Gen.Verifier.Layout.FlushesArith (Link tmpl)

/-- **The run's fixed facts from the entry's precondition**: the stack, its alignment, the windows and `sp` are
`HoldsTH.pre`'s at `top = sp + 0x1a0`; the rest are the template's and the environment's. -/
theorem fx_of_pre {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (dVA : DataWords env (L.d_c16_493630ab.hi + L.d_c16_493630ab.lo)
      Gen.Verifier.Layout.FlushesArith.d_c16_493630ab_words)
    (dVB : DataWords env (L.d_c16_1f281a4e.hi + L.d_c16_1f281a4e.lo)
      Gen.Verifier.Layout.FlushesArith.d_c16_1f281a4e_words)
    (hn : Gen.Needs.Verifier.Layout.FlushesArith ≤ need) {ret top : Word} {R0 : Reg → Word} {m0 : MachineState}
    {live : List Hole} {τ : Nat}
    (h : HoldsTH.pre env need (fun regs m => FlushesArithPre live [] τ regs m ∧ HeapPre env.alloc live [] τ m)
      ret top R0 m0) :
    Fx env p i L need (top + 0xfffffffffffffe60#64) m0 R0 live τ := by
  obtain ⟨⟨⟨-, hsp⟩, hstk, -, ⟨hpre, hheap⟩, h16⟩, hW⟩ := h
  have e : top + 0xfffffffffffffe60#64 + 0x1a0#64 = top := by bv_omega
  exact { hp, hL, hae, hA, dVA, dVB, needLe := hn, stk := by rw [e]; exact hstk, al := by rw [e]; exact h16,
          win := by rw [e]; exact hW, hsp := by rw [e]; exact hsp, pre := hpre, hheap }

/-- **`flushes_arith` is total** (`FlushesArithC`) over any program holding its template, on the image's allocator,
given the two constant arrays the code reads in the static data, its frozen callees and L2's (`Callees`,
`CalleesL`). -/
theorem total_of {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} {L : Link}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (dVA : DataWords env (L.d_c16_493630ab.hi + L.d_c16_493630ab.lo)
      Gen.Verifier.Layout.FlushesArith.d_c16_493630ab_words)
    (dVB : DataWords env (L.d_c16_1f281a4e.hi + L.d_c16_1f281a4e.lo)
      Gen.Verifier.Layout.FlushesArith.d_c16_1f281a4e_words)
    (hn : Gen.Needs.Verifier.Layout.FlushesArith ≤ need) (hC : Callees env p L need)
    (hCL : CalleesL env p L need) :
    FlushesArithC env p i need :=
  total_of_parts env p i need L hC hCL (fun _ _ _ _ _ _ h => fx_of_pre hp hL hae hA dVA dVB hn h)
    gF1 gF2 gM1 gM2 gM3 gM4 gM5 gA1 gA2 gT gRet

/-- info: 'Rv64mc.Proof.Layout.FlushesArith.total_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms total_of

open MachineChecked.RiscV.Lift Gen.Verifier.Layout.FlushesArith in
/-- **`flushes_arith` of the faithful image is total** (`FlushesArithC`), on the image's allocator, for every `need` at
least its generated stack need, given its two constant arrays, the masks of `clmul` and `E::pow` and the concat
capacity word in the static data. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image)
    (dVA : DataWords env link.d_c16_493630ab.addr Gen.Verifier.Layout.FlushesArith.d_c16_493630ab_words)
    (dVB : DataWords env link.d_c16_1f281a4e.addr Gen.Verifier.Layout.FlushesArith.d_c16_1f281a4e_words)
    (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (hd' : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data)
    (hdc : (0xa0000388#64, 0x0555555555555555#64) ∈ env.data) {need : Nat}
    (hn : Gen.Needs.Verifier.Layout.FlushesArith ≤ need) :
    FlushesArithC env (liftProg Gen.fns) Gen.Idx.Verifier.Layout.FlushesArith need := by
  have h3 : 1536 ≤ need := hn
  have hC : Callees env (liftProg Gen.fns) link need :=
    { col := ⟨_, Col.total_image env hae le_rfl hd hd', by unfold Gen.Needs.Verifier.Layout.Col; omega⟩
      prod := ⟨_, Prod.total_image env hae le_rfl hd hd', by unfold Gen.Needs.Verifier.Layout.Prod; omega⟩
      addScaled := ⟨_, AddScaled.total_image env hae hd le_rfl,
        by unfold Gen.Needs.Verifier.Layout.Form.AddScaled; omega⟩
      pow := ⟨288, Field.EPow.total_image env hd hd' le_rfl, by omega⟩
      aff := Alloc.AllocateFirstFit.total_image env
      dealloc := ⟨80, Alloc.Deallocate.total_image env le_rfl, by omega⟩
      halt := Alloc.Halt.halt_image env }
  have hCL : CalleesL env (liftProg Gen.fns) link need :=
    { stateDerived := ⟨_, StateDerived.total_image env hae le_rfl hd hd',
        by unfold Gen.Needs.Verifier.Layout.Flushes.StateDerived; omega⟩
      bytecode := ⟨_, Flushes.Bytecode.total_image env hae le_rfl hd hd' hdc,
        by unfold Gen.Needs.Verifier.Layout.Flushes.Bytecode; omega⟩
      memoryCols := ⟨_, Flushes.MemoryCols.total_image env hae le_rfl hd hd' hdc,
        by unfold Gen.Needs.Verifier.Layout.Flushes.MemoryCols; omega⟩
      memory := ⟨_, Flushes.Memory.total_image env hae le_rfl hd hd' hdc,
        by unfold Gen.Needs.Verifier.Layout.Flushes.Memory; omega⟩ }
  exact total_of tmpl_eq wf hae (wf_d_ALLOCATOR.trans rfl) (by rw [wf_d_c16_493630ab]; exact dVA)
    (by rw [wf_d_c16_1f281a4e]; exact dVB) hn hC hCL

/-- info: 'Rv64mc.Proof.Layout.FlushesArith.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms total_image

end Rv64mc.Proof.Layout.FlushesArith
