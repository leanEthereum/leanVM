/-
  Rv64mcFaithful.ProofF.Layout.FlushesArith.Total

  **`verifier::layout::flushes_arith` meets `FlushesArithC`**: `total_of_parts` (`Parts.lean`) applied to the parts'
  theorems (`F1.lean`, `F2.lean`, `M1.lean` to `M5.lean`, `A1.lean`, `A2.lean`, `Ret.lean`). The run's fixed facts
  `Fx` come from the entry's `HoldsTH` precondition (`fx_of_pre`), given the template, its link, the image's
  allocator and the two constant arrays the code reads. At the faithful image (`total_image`), the callees'
  contracts are their image theorems but `bytecode`'s, which is not proved at the image yet and stays a hypothesis.

  ## Main results

  * `fx_of_pre`: `Fx` from the entry's precondition
  * `total_of`: `FlushesArithC` over any program holding the template, given the callees
  * `total_image`: `FlushesArithC` at the faithful image, given `bytecode`'s contract there
-/

import Rv64mcFaithful.ProofF.Layout.FlushesArith.F1
import Rv64mcFaithful.ProofF.Layout.FlushesArith.F2
import Rv64mcFaithful.ProofF.Layout.FlushesArith.M1
import Rv64mcFaithful.ProofF.Layout.FlushesArith.M2
import Rv64mcFaithful.ProofF.Layout.FlushesArith.M3
import Rv64mcFaithful.ProofF.Layout.FlushesArith.M4
import Rv64mcFaithful.ProofF.Layout.FlushesArith.M5
import Rv64mcFaithful.ProofF.Layout.FlushesArith.A1
import Rv64mcFaithful.ProofF.Layout.FlushesArith.A2
import Rv64mcFaithful.ProofF.Layout.FlushesArith.Ret
import Rv64mcFaithful.ProofF.Layout.FlushesArith.T
import Rv64mcFaithful.ProofF.Layout.ColImage
import Rv64mcFaithful.ProofF.Layout.ProdImage
import Rv64mcFaithful.ProofF.Layout.AddScaledImage
import Rv64mcFaithful.ProofF.Layout.Flushes.StateDerivedImage
import Rv64mcFaithful.ProofF.Layout.Flushes.MemoryImage
import Rv64mcFaithful.ProofF.Layout.Flushes.MemoryColsImage
import Rv64mcFaithful.ProofF.Field.EPow
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mc.GenF.Link.Verifier.Layout

namespace Rv64mc.ProofF.Layout.FlushesArith

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.FlushesArith (Link tmpl)

/-- **The run's fixed facts from the entry's precondition**: the stack, its alignment, the windows and `sp` are
`HoldsTH.pre`'s at `top = sp + 0x1a0`; the rest are the template's and the environment's. -/
theorem fx_of_pre {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (dVA : DataWords env (L.d_c16_493630ab.hi + L.d_c16_493630ab.lo)
      GenF.Verifier.Layout.FlushesArith.d_c16_493630ab_words)
    (dVB : DataWords env (L.d_c16_1f281a4e.hi + L.d_c16_1f281a4e.lo)
      GenF.Verifier.Layout.FlushesArith.d_c16_1f281a4e_words)
    (hn : GenF.Needs.Verifier.Layout.FlushesArith ≤ need) {ret top : Word} {R0 : Reg → Word} {m0 : MachineState}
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
      GenF.Verifier.Layout.FlushesArith.d_c16_493630ab_words)
    (dVB : DataWords env (L.d_c16_1f281a4e.hi + L.d_c16_1f281a4e.lo)
      GenF.Verifier.Layout.FlushesArith.d_c16_1f281a4e_words)
    (hn : GenF.Needs.Verifier.Layout.FlushesArith ≤ need) (hC : Callees env p L need)
    (hCL : CalleesL env p L need) :
    FlushesArithC env p i need :=
  total_of_parts env p i need L hC hCL (fun _ _ _ _ _ _ h => fx_of_pre hp hL hae hA dVA dVB hn h)
    gF1 gF2 gM1 gM2 gM3 gM4 gM5 gA1 gA2 gT gRet

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.total_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms total_of

open MachineChecked.RiscV.Lift GenF.Verifier.Layout.FlushesArith in
/-- **`flushes_arith` of the faithful image is total** (`FlushesArithC`), on the image's allocator, for every `need` at
least its generated stack need, given its two constant arrays, the masks of `clmul` and `E::pow` and the concat
capacity word in the static data, and `bytecode`'s contract at the image (`BytecodeFC`, not proved there yet). -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image)
    (dVA : DataWords env link.d_c16_493630ab.addr GenF.Verifier.Layout.FlushesArith.d_c16_493630ab_words)
    (dVB : DataWords env link.d_c16_1f281a4e.addr GenF.Verifier.Layout.FlushesArith.d_c16_1f281a4e_words)
    (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (hd' : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data)
    (hdc : (0xa0000388#64, 0x0555555555555555#64) ∈ env.data) {need : Nat}
    (hn : GenF.Needs.Verifier.Layout.FlushesArith ≤ need)
    (hB : ∃ n, BytecodeFC env (liftProg GenF.fns) link.bytecode.idx n ∧ 0x1a0 + n ≤ need) :
    FlushesArithC env (liftProg GenF.fns) GenF.Idx.Verifier.Layout.FlushesArith need := by
  have h3 : 1536 ≤ need := hn
  have hC : Callees env (liftProg GenF.fns) link need :=
    { col := ⟨_, Col.total_image env hae le_rfl hd hd', by unfold GenF.Needs.Verifier.Layout.Col; omega⟩
      prod := ⟨_, Prod.total_image env hae le_rfl hd hd', by unfold GenF.Needs.Verifier.Layout.Prod; omega⟩
      addScaled := ⟨_, AddScaled.total_image env hae hd le_rfl,
        by unfold GenF.Needs.Verifier.Layout.Form.AddScaled; omega⟩
      pow := ⟨288, Field.EPow.total_image env hd hd' le_rfl, by omega⟩
      aff := Alloc.AllocateFirstFit.total_image env
      dealloc := ⟨80, Alloc.Deallocate.total_image env le_rfl, by omega⟩
      halt := Alloc.Halt.halt_image env }
  have hCL : CalleesL env (liftProg GenF.fns) link need :=
    { stateDerived := ⟨_, StateDerived.total_image env hae le_rfl hd hd',
        by unfold GenF.Needs.Verifier.Layout.Flushes.StateDerived; omega⟩
      bytecode := hB
      memoryCols := ⟨_, Flushes.MemoryCols.total_image env hae le_rfl hd hd' hdc,
        by unfold GenF.Needs.Verifier.Layout.Flushes.MemoryCols; omega⟩
      memory := ⟨_, Flushes.Memory.total_image env hae le_rfl hd hd' hdc,
        by unfold GenF.Needs.Verifier.Layout.Flushes.Memory; omega⟩ }
  exact total_of tmpl_eq wf hae (wf_d_ALLOCATOR.trans rfl) (by rw [wf_d_c16_493630ab]; exact dVA)
    (by rw [wf_d_c16_1f281a4e]; exact dVB) hn hC hCL

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms total_image

end Rv64mc.ProofF.Layout.FlushesArith
