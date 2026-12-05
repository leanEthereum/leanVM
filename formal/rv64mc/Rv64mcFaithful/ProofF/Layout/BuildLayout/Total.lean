/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.Total

  **`verifier::layout::build_layout` meets `BuildLayoutC`**: `total_of_parts` (`Parts.lean`) applied to the parts'
  theorems. The run's fixed facts `Fx` come from the entry's `HoldsTH` precondition (`fx_of_pre`), given the template,
  its link, the image's allocator, the addresses of `COUNT_COLUMNS` and `TABLE_WIDTHS` and the constant arrays the code
  reads. At the faithful image (`total_image`), the link facts are its kernel equations and the callees' contracts
  are their image theorems.

  ## Main results

  * `fx_of_pre`: `Fx` from the entry's precondition
  * `total_of`: `BuildLayoutC` over any program holding the template, given the callees
  * `total_image`: `BuildLayoutC` at the faithful image
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.FE0
import Rv64mcFaithful.ProofF.Layout.BuildLayout.FErr
import Rv64mcFaithful.ProofF.Layout.BuildLayout.FH
import Rv64mcFaithful.ProofF.Layout.BuildLayout.FCH
import Rv64mcFaithful.ProofF.Layout.BuildLayout.FOT
import Rv64mcFaithful.ProofF.Layout.BuildLayout.FUF
import Rv64mcFaithful.ProofF.Layout.BuildLayout.FUC
import Rv64mcFaithful.ProofF.Layout.BuildLayout.HUT
import Rv64mcFaithful.ProofF.Layout.BuildLayout.FLF
import Rv64mcFaithful.ProofF.Layout.BuildLayout.FLC
import Rv64mcFaithful.ProofF.Layout.BuildLayout.HLT
import Rv64mcFaithful.ProofF.Layout.BuildLayout.MCC
import Rv64mcFaithful.ProofF.Layout.BuildLayout.BKS
import Rv64mcFaithful.ProofF.Layout.BuildLayout.HKT
import Rv64mcFaithful.ProofF.Layout.BuildLayout.BKD
import Rv64mcFaithful.ProofF.Layout.BuildLayout.BFP
import Rv64mcFaithful.ProofF.Layout.BuildLayout.BFS
import Rv64mcFaithful.ProofF.Layout.BuildLayout.BBI
import Rv64mcFaithful.ProofF.Layout.BuildLayout.BBK
import Rv64mcFaithful.ProofF.Layout.BuildLayout.BGSO
import Rv64mcFaithful.ProofF.Layout.BuildLayout.BOF
import Rv64mcFaithful.ProofF.Layout.BuildLayout.BFR
import Rv64mcFaithful.ProofF.Layout.BuildLayout.BPL
import Rv64mcFaithful.ProofF.Layout.BuildLayout.LCW
import Rv64mcFaithful.ProofF.Layout.BuildLayout.BRet
import Rv64mcFaithful.ProofF.Layout.Tables.Total
import Rv64mcFaithful.ProofF.Multilinear.StackOffsetsImage
import Rv64mcFaithful.ProofF.Mem.Closure
import Rv64mcFaithful.ProofF.Mem.Memset
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mc.GenF.Link.Verifier.Layout

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)
open GenF.Verifier.Layout.BuildLayout (d_c8_14ca7de5_words d_c96_da3654e1_words
  d_c48_a47cc263_words d_c32_26fb1651_words d_c16_493630ab_words d_c32_20f51232_words d_c32_f1efd351_words
  d_c216_55964384_words)

/-- **The run's fixed facts from the entry's precondition**: the frame's numbers, the stack, its alignment, the
windows and `sp` are `HoldsTH.pre`'s at `top = sp + 0x240`; the rest are the template's and the environment's. -/
theorem fx_of_pre {p : Lprog (Op Reg) Reg} {i need : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (hCCa : L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo = 0xa00010c0#64)
    (hWa : L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo = 0xa0001258#64)
    (hn : GenF.Needs.Verifier.Layout.BuildLayout ≤ need) (V : Ent) (hae : V.env.alloc = AllocEnv.image)
    (dDB : DataWords V.env (L.d_c8_14ca7de5.hi + L.d_c8_14ca7de5.lo) d_c8_14ca7de5_words)
    (dDT : DataWords V.env (L.d_c69_18e75470.hi + L.d_c69_18e75470.lo - 3#64) dtW)
    (dCC : DataWords V.env (L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo) (d_c96_da3654e1_words L))
    (dW : DataWords V.env (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo) d_c48_a47cc263_words)
    (dC0 : DataWords V.env (L.d_c32_26fb1651.hi + L.d_c32_26fb1651.lo) d_c32_26fb1651_words)
    (dC2 : DataWords V.env (L.d_c16_493630ab.hi + L.d_c16_493630ab.lo) d_c16_493630ab_words)
    (dC3 : DataWords V.env (L.d_c32_20f51232.hi + L.d_c32_20f51232.lo) d_c32_20f51232_words)
    (dC4 : DataWords V.env (L.d_c32_f1efd351.hi + L.d_c32_f1efd351.lo) d_c32_f1efd351_words)
    (dC5 : DataWords V.env (L.d_c216_55964384.hi + L.d_c216_55964384.lo) d_c216_55964384_words)
    (hpi : V.p = p) (hi : V.i = i) (hsp : V.sp = V.top + 0xfffffffffffffdc0#64)
    (h : HoldsTH.pre V.env need
      (fun regs m => BuildLayoutPre V.rows V.live [] V.τ regs m ∧ HeapPre V.env.alloc V.live [] V.τ m)
      V.ret V.top V.R0 V.m0) :
    Fx V L need := by
  obtain ⟨⟨⟨-, hr0⟩, hstk, -, ⟨hpre, hheap⟩, h16⟩, hW⟩ := h
  have hn' : 3648 ≤ need := hn
  have ht := hW.top_le
  have hl := hW.stackLimit_ge
  have e : V.sp + 0x240#64 = V.top := by rw [hsp]; bv_omega
  have eN : V.sp.toNat + 0x240 = V.top.toNat := by
    rw [hsp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine { ctx := ?_, hL := hpi ▸ hL, hA, hCCa, hWa, dDB, dDT, dCC, dW, dC0, dC2, dC3, dC4, dC5, needLe := hn, hsp,
           r0sp := hr0, pre := hpre }
  exact
    { hp := by rw [← hpi, ← hi] at hp; exact hp
      hae, top := e, spN := eN, stk := hstk, fsn := by show 0x240 ≤ need; omega, fs16 := by decide
      al := h16, win := hW, hheap, lohi := by decide, hifs := by decide
      km := fun M M' h ⟨⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩, s14, s15, s16⟩ =>
        ⟨⟨(h _ (by decide) (by decide)).trans s1, (h _ (by decide) (by decide)).trans s2,
          (h _ (by decide) (by decide)).trans s3, (h _ (by decide) (by decide)).trans s4,
          (h _ (by decide) (by decide)).trans s5, (h _ (by decide) (by decide)).trans s6,
          (h _ (by decide) (by decide)).trans s7, (h _ (by decide) (by decide)).trans s8,
          (h _ (by decide) (by decide)).trans s9, (h _ (by decide) (by decide)).trans s10,
          (h _ (by decide) (by decide)).trans s11, (h _ (by decide) (by decide)).trans s12,
          (h _ (by decide) (by decide)).trans s13⟩, (h _ (by decide) (by decide)).trans s14,
          (h _ (by decide) (by decide)).trans s15, (h _ (by decide) (by decide)).trans s16⟩
      kr := fun _ _ _ _ => trivial }

/-- **`build_layout` is total** (`BuildLayoutC`) over any program holding its template, on the image's allocator,
given the link's addresses of its allocator's static, `COUNT_COLUMNS` and `TABLE_WIDTHS`, the constant arrays the
code reads in the static data and its frozen callees (`Callees`). -/
theorem total_of {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (hCCa : L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo = 0xa00010c0#64)
    (hWa : L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo = 0xa0001258#64)
    (dDB : DataWords env (L.d_c8_14ca7de5.hi + L.d_c8_14ca7de5.lo) d_c8_14ca7de5_words)
    (dDT : DataWords env (L.d_c69_18e75470.hi + L.d_c69_18e75470.lo - 3#64) dtW)
    (dCC : DataWords env (L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo) (d_c96_da3654e1_words L))
    (dW : DataWords env (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo) d_c48_a47cc263_words)
    (dC0 : DataWords env (L.d_c32_26fb1651.hi + L.d_c32_26fb1651.lo) d_c32_26fb1651_words)
    (dC2 : DataWords env (L.d_c16_493630ab.hi + L.d_c16_493630ab.lo) d_c16_493630ab_words)
    (dC3 : DataWords env (L.d_c32_20f51232.hi + L.d_c32_20f51232.lo) d_c32_20f51232_words)
    (dC4 : DataWords env (L.d_c32_f1efd351.hi + L.d_c32_f1efd351.lo) d_c32_f1efd351_words)
    (dC5 : DataWords env (L.d_c216_55964384.hi + L.d_c216_55964384.lo) d_c216_55964384_words)
    (hn : GenF.Needs.Verifier.Layout.BuildLayout ≤ need) (hC : Callees env p L need) :
    BuildLayoutC env p i need :=
  total_of_parts env p i need L hC
    (fun V he hpi hi hsp h => by
      subst he
      exact fx_of_pre hp hL hA hCCa hWa hn V hae dDB dDT dCC dW dC0 dC2 dC3 dC4 dC5 hpi hi hsp h)
    gE0 gErr gH gCH gOT gUF gUC gUT gLF gLC gLT gCC gKS gKT gKD gFP gFS gBI gBK gSO gOF gFR gPL gCW gRet

open GenF.Verifier.Layout.BuildLayout in
/-- The de Bruijn table's aligned words start three bytes below its link address. -/
theorem dt_base : link.d_c69_18e75470.addr - 3#64 = 0xa0000680#64 := by decide +kernel

open MachineChecked.RiscV.Lift GenF.Verifier.Layout.BuildLayout in
/-- **`build_layout` of the faithful image is total** (`BuildLayoutC`), on the image's allocator, for every `need` at
least its generated stack need, given its constant arrays, `tables`' (`TablesData`), `keccak_f`'s tables, the masks
of `clmul` and `E::pow` in the static data and an 8-aligned stack limit (`tables`' callees'). -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image)
    (dDB : DataWords env link.d_c8_14ca7de5.addr d_c8_14ca7de5_words)
    (dDT : DataWords env 0xa0000680#64 dtW)
    (dCC : DataWords env link.d_c96_da3654e1.addr (d_c96_da3654e1_words link))
    (dW : DataWords env link.d_c48_a47cc263.addr d_c48_a47cc263_words)
    (dC0 : DataWords env link.d_c32_26fb1651.addr d_c32_26fb1651_words)
    (dC2 : DataWords env link.d_c16_493630ab.addr d_c16_493630ab_words)
    (dC3 : DataWords env link.d_c32_20f51232.addr d_c32_20f51232_words)
    (dC4 : DataWords env link.d_c32_f1efd351.addr d_c32_f1efd351_words)
    (dC5 : DataWords env link.d_c216_55964384.addr d_c216_55964384_words)
    (hdata : TablesData env) (hK : Hash.KeccakF.KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0)
    (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (hd' : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data) {need : Nat}
    (hn : GenF.Needs.Verifier.Layout.BuildLayout ≤ need) :
    BuildLayoutC env (liftProg GenF.fns) GenF.Idx.Verifier.Layout.BuildLayout need := by
  have h3 : 3648 ≤ need := hn
  have htop : env.alloc.top % 8 = 0 := by rw [hae]; rfl
  have hA := Mem.Closure.alloc_image_c env htop
  have hC : Callees env (liftProg GenF.fns) link need :=
    { aff := hA.1
      rustAlloc := ⟨48, hA.2.2.1 48 le_rfl, by omega⟩
      dealloc := ⟨80, hA.2.1 80 le_rfl, by omega⟩
      reserve := ⟨224, (hA.2.2.2.2 224 le_rfl).2.2.2.2.2.2.2.2, by omega⟩
      memcpy := ⟨16, Mem.Closure.memcpy_image env le_rfl, by omega⟩
      memset := ⟨0, Mem.Memset.memset_image env 0, by omega⟩
      tables := ⟨3072, Tables.total_image env hae hdata hK hsl hd hd' le_rfl, by omega⟩
      stackOffsets := ⟨80, Multilinear.StackOffsets.total_image env hae le_rfl, by omega⟩
      halt := Alloc.Halt.halt_image env }
  exact total_of tmpl_eq wf hae (wf_d_ALLOCATOR.trans rfl) (wf_d_c96_da3654e1.trans rfl)
    (wf_d_c48_a47cc263.trans rfl) (by rw [wf_d_c8_14ca7de5]; exact dDB)
    (by rw [wf_d_c69_18e75470, dt_base]; exact dDT)
    (by rw [wf_d_c96_da3654e1]; exact dCC) (by rw [wf_d_c48_a47cc263]; exact dW)
    (by rw [wf_d_c32_26fb1651]; exact dC0) (by rw [wf_d_c16_493630ab]; exact dC2)
    (by rw [wf_d_c32_20f51232]; exact dC3) (by rw [wf_d_c32_f1efd351]; exact dC4)
    (by rw [wf_d_c216_55964384]; exact dC5) hn hC

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.total_image
