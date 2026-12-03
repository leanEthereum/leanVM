/-
  Rv64mcFaithful.ProofF.Layout.Tables.Total

  **`verifier::layout::tables` meets `TablesC`**: `total_of_parts` (`Tables/Parts.lean`) applied to the 37 parts'
  theorems (`T1.lean` to `T32.lean`, `Step.lean`, `Ret.lean`) at `tablesCharges` and the budget `tablesBudget`
  (`Tables/Budget.lean`). The run's fixed facts `Fx` come from the entry's `HoldsTH` precondition (`fx_of_pre`), given
  the template, its link, the image's allocator and the constant arrays the code reads. At the faithful image
  (`total_image`), the frozen callees' contracts are their image theorems; L2's and L3's seven contracts
  (`CalleesL`) are not proved at the image yet and stay a hypothesis.

  ## Main definitions

  * `TablesData`: `tables`' constant arrays in the image's static data

  ## Main results

  * `fx_of_pre`: `Fx` from the entry's precondition
  * `total_of`: `TablesC` over any program holding the template (`total` is `Parts.lean`'s charge sum)
  * `total_image`: `TablesC` at the faithful image, from `CalleesL` at its link
-/

import Rv64mcFaithful.ProofF.Layout.Tables.Budget
import Rv64mcFaithful.ProofF.Layout.Tables.T1
import Rv64mcFaithful.ProofF.Layout.Tables.T2
import Rv64mcFaithful.ProofF.Layout.Tables.T3
import Rv64mcFaithful.ProofF.Layout.Tables.T4
import Rv64mcFaithful.ProofF.Layout.Tables.T5
import Rv64mcFaithful.ProofF.Layout.Tables.T6
import Rv64mcFaithful.ProofF.Layout.Tables.T7
import Rv64mcFaithful.ProofF.Layout.Tables.T8
import Rv64mcFaithful.ProofF.Layout.Tables.T9a
import Rv64mcFaithful.ProofF.Layout.Tables.T9b
import Rv64mcFaithful.ProofF.Layout.Tables.T10
import Rv64mcFaithful.ProofF.Layout.Tables.T11
import Rv64mcFaithful.ProofF.Layout.Tables.T12
import Rv64mcFaithful.ProofF.Layout.Tables.T13a
import Rv64mcFaithful.ProofF.Layout.Tables.T13b
import Rv64mcFaithful.ProofF.Layout.Tables.T14
import Rv64mcFaithful.ProofF.Layout.Tables.Step
import Rv64mcFaithful.ProofF.Layout.Tables.T15
import Rv64mcFaithful.ProofF.Layout.Tables.T16
import Rv64mcFaithful.ProofF.Layout.Tables.T17
import Rv64mcFaithful.ProofF.Layout.Tables.T18
import Rv64mcFaithful.ProofF.Layout.Tables.T19
import Rv64mcFaithful.ProofF.Layout.Tables.T20
import Rv64mcFaithful.ProofF.Layout.Tables.T21
import Rv64mcFaithful.ProofF.Layout.Tables.T22
import Rv64mcFaithful.ProofF.Layout.Tables.T23
import Rv64mcFaithful.ProofF.Layout.Tables.T24
import Rv64mcFaithful.ProofF.Layout.Tables.T25
import Rv64mcFaithful.ProofF.Layout.Tables.T26
import Rv64mcFaithful.ProofF.Layout.Tables.T27
import Rv64mcFaithful.ProofF.Layout.Tables.T28
import Rv64mcFaithful.ProofF.Layout.Tables.T29
import Rv64mcFaithful.ProofF.Layout.Tables.T30
import Rv64mcFaithful.ProofF.Layout.Tables.T31
import Rv64mcFaithful.ProofF.Layout.Tables.T32
import Rv64mcFaithful.ProofF.Layout.Tables.Ret
import Rv64mcFaithful.ProofF.Layout.ColImage
import Rv64mcFaithful.ProofF.Layout.ProdImage
import Rv64mcFaithful.ProofF.Layout.AddScaledImage
import Rv64mcFaithful.ProofF.Field.EPow
import Rv64mcFaithful.ProofF.Mem.Memset
import Rv64mcFaithful.ProofF.Mem.Closure
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mc.GenF.Link.Verifier.Layout

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)

/-- **The run's fixed facts from the entry's precondition**: the stack, its alignment, the windows and `sp` are
`HoldsTH.pre`'s at `top = sp + 0x600`; the rest are the template's and the environment's. -/
theorem fx_of_pre {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (dOM : DataWords env (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo)
      GenF.Verifier.Layout.Tables.d_c32_b0e6f25f_words)
    (dK : DataWords env (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo)
      GenF.Verifier.Layout.Tables.d_c16_fd223b85_words)
    (d7 : DataWords env (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo) GenF.Verifier.Layout.Tables.d_c8_aae89fc0_words)
    (dV3 : DataWords env (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo)
      GenF.Verifier.Layout.Tables.d_c16_5ec0616d_words)
    (d5 : DataWords env (L.d_c8_f13ee6ed.hi + L.d_c8_f13ee6ed.lo) GenF.Verifier.Layout.Tables.d_c8_f13ee6ed_words)
    (d6 : DataWords env (L.d_c8_23d7f42b.hi + L.d_c8_23d7f42b.lo) GenF.Verifier.Layout.Tables.d_c8_23d7f42b_words)
    (d7' : DataWords env (L.d_c8_aae89fc0_1.hi + L.d_c8_aae89fc0_1.lo)
      GenF.Verifier.Layout.Tables.d_c8_aae89fc0_1_words)
    (hn : GenF.Needs.Verifier.Layout.Tables ≤ need) {ret top : Word} {R0 : Reg → Word} {m0 : MachineState}
    {live : List Hole} {τ : Nat}
    (h : HoldsTH.pre env need (fun regs m => TablesPre live [] τ regs m ∧ HeapPre env.alloc live [] τ m)
      ret top R0 m0) :
    Fx env p i L need (top + 0xfffffffffffffa00#64) m0 R0 live τ := by
  obtain ⟨⟨⟨-, hsp⟩, hstk, -, ⟨hpre, hheap⟩, h16⟩, hW⟩ := h
  have e : top + 0xfffffffffffffa00#64 + 0x600#64 = top := by bv_omega
  exact { hp, hL, hae, hA, dOM, dK, d7, dV3, d5, d6, d7', needLe := hn, stk := by rw [e]; exact hstk,
          al := by rw [e]; exact h16, win := by rw [e]; exact hW, hsp := by rw [e]; exact hsp, pre := hpre, hheap }

/-- **`tables` is total** (`TablesC`) over any program holding its template, on the image's allocator, given the
constant arrays the code reads in the static data, its frozen callees and L2's and L3's (`Callees`, `CalleesL`). -/
theorem total_of {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} {L : Link}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (dOM : DataWords env (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo)
      GenF.Verifier.Layout.Tables.d_c32_b0e6f25f_words)
    (dK : DataWords env (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo)
      GenF.Verifier.Layout.Tables.d_c16_fd223b85_words)
    (d7 : DataWords env (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo) GenF.Verifier.Layout.Tables.d_c8_aae89fc0_words)
    (dV3 : DataWords env (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo)
      GenF.Verifier.Layout.Tables.d_c16_5ec0616d_words)
    (d5 : DataWords env (L.d_c8_f13ee6ed.hi + L.d_c8_f13ee6ed.lo) GenF.Verifier.Layout.Tables.d_c8_f13ee6ed_words)
    (d6 : DataWords env (L.d_c8_23d7f42b.hi + L.d_c8_23d7f42b.lo) GenF.Verifier.Layout.Tables.d_c8_23d7f42b_words)
    (d7' : DataWords env (L.d_c8_aae89fc0_1.hi + L.d_c8_aae89fc0_1.lo)
      GenF.Verifier.Layout.Tables.d_c8_aae89fc0_1_words)
    (hn : GenF.Needs.Verifier.Layout.Tables ≤ need) (hC : Callees env p L need) (hCL : CalleesL env p L need) :
    TablesC env p i need :=
  total_of_parts tablesCharges env p i need L hC hCL
    (fun _ _ _ _ _ _ h => fx_of_pre hp hL hae hA dOM dK d7 dV3 d5 d6 d7' hn h)
    gT1 gT2 gT3 gT4 gT5 gT6 T7.gT7 gT8 gT9a gT9b gT10 gT11 T12.gT12 T13.gT13a T13.gT13b gT14 gStep gT15 gT16 gT17
    gT18 gT19 gT20 gT21 gT22 gT23 gT24 gT25 gT26 gT27 gT28 gT29 gT30 gT31 gT32 gRet tablesBudget

/-- **`tables`' constant arrays in the image's static data**: `O_M` and the `memory_cols` column slices at the
addresses the image's link gives them, with the words the image holds there. An environment fact. -/
def TablesData (env : EnvH) : Prop :=
  DataWords env GenF.Verifier.Layout.Tables.link.d_c32_b0e6f25f.addr
      GenF.Verifier.Layout.Tables.d_c32_b0e6f25f_words ∧
    DataWords env GenF.Verifier.Layout.Tables.link.d_c16_fd223b85.addr
      GenF.Verifier.Layout.Tables.d_c16_fd223b85_words ∧
    DataWords env GenF.Verifier.Layout.Tables.link.d_c8_aae89fc0.addr
      GenF.Verifier.Layout.Tables.d_c8_aae89fc0_words ∧
    DataWords env GenF.Verifier.Layout.Tables.link.d_c16_5ec0616d.addr
      GenF.Verifier.Layout.Tables.d_c16_5ec0616d_words ∧
    DataWords env GenF.Verifier.Layout.Tables.link.d_c8_f13ee6ed.addr
      GenF.Verifier.Layout.Tables.d_c8_f13ee6ed_words ∧
    DataWords env GenF.Verifier.Layout.Tables.link.d_c8_23d7f42b.addr
      GenF.Verifier.Layout.Tables.d_c8_23d7f42b_words ∧
    DataWords env GenF.Verifier.Layout.Tables.link.d_c8_aae89fc0_1.addr
      GenF.Verifier.Layout.Tables.d_c8_aae89fc0_1_words

open MachineChecked.RiscV.Lift GenF.Verifier.Layout.Tables in
/-- **`tables` of the faithful image is total** (`TablesC`), on the image's allocator, for every `need` at least its
generated stack need, given its constant arrays, `keccak_f`'s tables and the masks of `clmul` and `E::pow` in the
static data, an 8-aligned stack limit (`keccak_f`'s), and L2's and L3's seven contracts at the image's link. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) (hdata : TablesData env)
    (hK : KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0)
    (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (hd' : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data) {need : Nat}
    (hn : GenF.Needs.Verifier.Layout.Tables ≤ need) (hCL : CalleesL env (liftProg GenF.fns) link need) :
    TablesC env (liftProg GenF.fns) GenF.Idx.Verifier.Layout.Tables need := by
  obtain ⟨dOM, dK, d7, dV3, d5, d6, d7'⟩ := hdata
  have h3 : 3072 ≤ need := hn
  have hC : Callees env (liftProg GenF.fns) link need :=
    { col := ⟨_, Col.total_image env hae le_rfl hd hd', by unfold GenF.Needs.Verifier.Layout.Col; omega⟩
      prod := ⟨_, Prod.total_image env hae le_rfl hd hd', by unfold GenF.Needs.Verifier.Layout.Prod; omega⟩
      addScaled := ⟨_, AddScaled.total_image env hae hd le_rfl,
        by unfold GenF.Needs.Verifier.Layout.Form.AddScaled; omega⟩
      pow := ⟨288, Field.EPow.total_image env hd hd' le_rfl, by omega⟩
      memset := ⟨0, Mem.Memset.memset_image env 0, by omega⟩
      keccakF := ⟨656, Mem.Closure.keccakF_closed hK hsl le_rfl, by omega⟩
      aff := Alloc.AllocateFirstFit.total_image env
      dealloc := ⟨80, Alloc.Deallocate.total_image env le_rfl, by omega⟩
      halt := Alloc.Halt.halt_image env }
  exact total_of tmpl_eq wf hae (wf_d_ALLOCATOR.trans rfl) (by rw [wf_d_c32_b0e6f25f]; exact dOM)
    (by rw [wf_d_c16_fd223b85]; exact dK) (by rw [wf_d_c8_aae89fc0]; exact d7)
    (by rw [wf_d_c16_5ec0616d]; exact dV3) (by rw [wf_d_c8_f13ee6ed]; exact d5)
    (by rw [wf_d_c8_23d7f42b]; exact d6) (by rw [wf_d_c8_aae89fc0_1]; exact d7') hn hC hCL

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.fx_of_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.fx_of_pre

/-- info: 'Rv64mc.ProofF.Layout.Tables.total_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.total_of

/-- info: 'Rv64mc.ProofF.Layout.Tables.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.total_image
