/-
  Rv64mc.Table.BoolB1e19

  `MainSpecB`'s second contract of `build_layout` (function 45) at the image, wave 8's track B1e batch 19, at every
  heap end `e₀.lowerHeap h` below an `e₀` whose heap ends at `HEAP_END` (`hend`, which the functional contracts of
  `tables`, `col` and `column_kappas` need), as `BoolB1e18.tablesBF`:

  * `buildLayoutB`: `BuildLayoutB.total` over its callees' no-abort instances: `tables` with the Model's `Flushes`
    (`tablesFl`, from `BoolB1e18.tablesBF`), `col` with its result aligned (`colFl`, `LayoutLimbB.colBF_lower`),
    `column_kappas` with the Model's kappas (`columnKappasFl`, `BoolB1e3.columnKappasW` with
    `LayoutP8P5b.columnKappasF` by `HoldsT.of_holds_lower`), and the drop glue of `Vec<Form>` keeping `NEXT`
    (`dropFormNB`).
  * `buildLayoutW`: its heap use, `NEXT` at most `blBudget` higher (`BuildLayoutB.within`).

  Left as hypotheses, environment facts: `alloc`'s `NEXT`, the heap's end, `clmul_low`'s constant, `keccak_f`'s
  tables, the static words `build_layout`, `tables`' builders, `column_kappas`, `Vec<Form>::clone` and
  `count_columns` read, and `count_columns`' two data facts.

  ## Main results

  * `tablesFl`, `colFl`, `ckPreT_raise`, `columnKappasFl`, `dropFormNB`, `buildLayoutB`, `buildLayoutW`
-/

import Rv64mc.Proof.Layout.BuildLayoutB.Total
import Rv64mc.Proof.Layout.LayoutLimbB
import Rv64mc.Table.BoolB1e18
import Rv64mc.Table.BoolB1e9
import Rv64mc.Table.BoolB1e3
import Rv64mc.Table.BoolB1e
import Rv64mc.Table.BoolB1a
import Rv64mc.Table.BoolB1a4
import Rv64mc.Table.LayoutP8P5b
import Rv64mc.Table.LayoutP8P5d
import Rv64mc.Table.FormT6e
import Rv64mc.Table.RuntimeT
import Rv64mc.Table.MemT
import Rv64mc.Table.VecT
import Rv64mc.Table.VecT6c
import Rv64mc.Gen.Link.Verifier.Layout

namespace Rv64mc.Table.BoolB1e19

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

/-- `column_kappas`' total precondition at the higher end. -/
theorem ckPreT_raise {e₀ : Env} {h : Word} {regs : Reg → Word} {m : MachineState}
    (hp : ColumnKappasT.PreT (e₀.lowerHeap h) regs m) : ColumnKappasT.PreT e₀ regs m :=
  ⟨hp.1, hp.2.1.raise, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩

section
variable (e₀ : Env) (h : Word) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = e₀.nextAddr)
  (hend : e₀.heapEnd = 0x78000000#64)

section
variable (hd : FieldT.ClmulTable e₀) (hk : HashT.KeccakTables e₀)
  (hdk : DataRef.InData e₀ [(Verifier.Layout.FlushesKeccak.link.d_c32_b0e6f25f,
    Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
  (hdb : DataRef.InData e₀ [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
    Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
  (hdc : DataRef.InData e₀ [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
    Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
  (hds : DataRef.InData e₀
    [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
      Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)])
  (hm0 : DataRef.InData e₀ [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_493630ab,
    Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_493630ab_words)])
  (hm1 : DataRef.InData e₀ [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_1f281a4e,
    Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_1f281a4e_words)])
  (ha0 : DataRef.InData e₀ [(Verifier.Layout.FlushesArith.link.d_c16_493630ab,
    Verifier.Layout.FlushesArith.d_c16_493630ab_words)])
  (ha1 : DataRef.InData e₀ [(Verifier.Layout.FlushesArith.link.d_c16_1f281a4e,
    Verifier.Layout.FlushesArith.d_c16_1f281a4e_words)])
  (ha2 : DataRef.InData e₀ [(Verifier.Layout.FlushesArith.link.d_c48_d54022a9,
    Verifier.Layout.FlushesArith.d_c48_d54022a9_words)])
  (ha3 : DataRef.InData e₀ [(Verifier.Layout.FlushesArith.link.d_c72_414ecd3a,
    Verifier.Layout.FlushesArith.d_c72_414ecd3a_words)])
  (hdf : DataRef.InData e₀ [(Verifier.Layout.FlushesSet.link.d_c16_fd223b85,
    Verifier.Layout.FlushesSet.d_c16_fd223b85_words)])
  (hdd : DataRef.InData e₀ [(Verifier.Layout.FlushesDeref.link.d_c8_aae89fc0,
    Verifier.Layout.FlushesDeref.d_c8_aae89fc0_words), (Verifier.Layout.FlushesDeref.link.d_c16_5ec0616d,
    Verifier.Layout.FlushesDeref.d_c16_5ec0616d_words)])
  (hd1 : DataRef.InData e₀ [(Verifier.Layout.FlushesJump.link.d_c8_f13ee6ed,
    Verifier.Layout.FlushesJump.d_c8_f13ee6ed_words)])
  (hd2 : DataRef.InData e₀ [(Verifier.Layout.FlushesJump.link.d_c8_23d7f42b,
    Verifier.Layout.FlushesJump.d_c8_23d7f42b_words)])
  (hd3 : DataRef.InData e₀ [(Verifier.Layout.FlushesJump.link.d_c8_aae89fc0,
    Verifier.Layout.FlushesJump.d_c8_aae89fc0_words)])
include hnext hend hd hk hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3

/-- **`tables` with no abort and the Model's `Flushes`** (`TablesFl`), in `BuildLayoutB.total`'s form: `tablesBF`'s
    `TablesT.PostF` at `e₀` reads `env` only through `NEXT`, which the lower end keeps. -/
theorem tablesFl :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Tables Needs.Verifier.Layout.Tables
      (TablesB.PreB (e₀.lowerHeap h))
      (fun regs m r' m' => (TablesBaseT.PostT (e₀.lowerHeap h) regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + TablesBudB.tB) ∧
        BuildLayoutB.TablesFl (e₀.lowerHeap h) regs m r' m')
      Spec.Runtime.SretVecOut :=
  BuildLayoutB.holdsT_post
    (BoolB1e18.tablesBF e₀ h hnext hend hd hk hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3)
    fun _ _ _ _ ⟨hb, _, hf⟩ => ⟨hb, fun i hi => (hf i hi).2.2⟩

end

include hnext hend in
/-- **`col` with no abort, its result aligned**, in `BuildLayoutB.total`'s form (`LayoutLimbB.colBF_lower`). -/
theorem colFl (hd : FieldT.ClmulTable e₀) :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Col Needs.Verifier.Layout.Col
      (ColB.ColPreB (e₀.lowerHeap h))
      (fun regs m r' m' => (Spec.Layout.Constant.Post (e₀.lowerHeap h)
        (Model.colRust (regs .x11).toNat (regs .x12).toNat) regs m r' m' ∧ TermAlT.FormAl m' (regs .x10)) ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + ColB.colBudget regs m)
      Spec.Layout.Term.Out :=
  BuildLayoutB.holdsT_post
    (LayoutLimbB.colBF_lower (by rw [hend]; decide) (BoolB1e.colW (e₀.lowerHeap h) hnext hd)
      (LayoutLimbF.colAF_of (FormT6e.colAl e₀ hnext hend hd) (LayoutP8P5d.colSelfF e₀ hnext hend hd)))
    fun _ _ _ _ ⟨⟨ha, _⟩, hb⟩ => ⟨ha, hb⟩

include hnext hend in
/-- **`column_kappas` with no abort and the Model's kappas of `ops`**, in `BuildLayoutB.total`'s form:
    `BoolB1e3.columnKappasW` at the lower end with `LayoutP8P5b.columnKappasF` at `e₀` (`HoldsT.of_holds_lower`). -/
theorem columnKappasFl (hck : DataRef.InData e₀ [(Verifier.Layout.ColumnKappas.link.d_c48_a47cc263,
      Verifier.Layout.ColumnKappas.d_c48_a47cc263_words)]) (ops : List Nat) :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.ColumnKappas Needs.Verifier.Layout.ColumnKappas
      (fun r m => ColumnKappasB.PreB (e₀.lowerHeap h) r m ∧ ColumnKappasW.PreF (e₀.lowerHeap h) ops r m)
      (fun r m r' m' => ColumnKappasW.PostF (e₀.lowerHeap h) ops r m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + ColumnKappasB.ckBudget r m)
      Spec.Runtime.SretVecOut :=
  have hw := (BoolB1e3.columnKappasW (e₀.lowerHeap h) hnext hck).mono
    (Pre' := HoldsT.pre (e₀.lowerHeap h) Needs.Verifier.Layout.ColumnKappas
      (fun r m => ColumnKappasB.PreB (e₀.lowerHeap h) r m ∧ ColumnKappasW.PreF (e₀.lowerHeap h) ops r m))
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hwin⟩ => ⟨⟨he, hs, hst, hn, hP.1, hal⟩, hwin⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h
  (HoldsT.of_holds_lower hw (LayoutP8P5b.columnKappasF e₀ hnext hend hck ops).holds_abort
      fun _ _ hP hW => ⟨⟨ckPreT_raise hP.2.1, hP.2.2⟩, hW.raise (by rw [hend]; decide)⟩).mono
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf', hs, ⟨hc, hb⟩, ⟨_, hl, hu⟩⟩, hco⟩ => ⟨⟨ha, hf', hs, ⟨hc, hl, hu⟩, hb⟩, hco⟩)
    fun _ _ _ _ _ _ _ h => h

/-- The drop glue of `Vec<Form>` keeps `NEXT` (`BuildLayoutB.DropNB`). -/
theorem dropFormNB (env : Env) :
    BuildLayoutB.DropNB env (liftProg fns) Verifier.Layout.BuildLayout.link.dropGlueVecForm.idx 0 :=
  BoolB1e9.dropVecFormN env

section
variable (hd : FieldT.ClmulTable e₀) (hk : HashT.KeccakTables e₀)
  (hdata : DataRef.InData e₀ (BuildLayoutT.tables Verifier.Layout.BuildLayout.link))
  (hdk : DataRef.InData e₀ [(Verifier.Layout.FlushesKeccak.link.d_c32_b0e6f25f,
    Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
  (hdb : DataRef.InData e₀ [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
    Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
  (hdc : DataRef.InData e₀ [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
    Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
  (hds : DataRef.InData e₀
    [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
      Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)])
  (hm0 : DataRef.InData e₀ [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_493630ab,
    Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_493630ab_words)])
  (hm1 : DataRef.InData e₀ [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_1f281a4e,
    Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_1f281a4e_words)])
  (ha0 : DataRef.InData e₀ [(Verifier.Layout.FlushesArith.link.d_c16_493630ab,
    Verifier.Layout.FlushesArith.d_c16_493630ab_words)])
  (ha1 : DataRef.InData e₀ [(Verifier.Layout.FlushesArith.link.d_c16_1f281a4e,
    Verifier.Layout.FlushesArith.d_c16_1f281a4e_words)])
  (ha2 : DataRef.InData e₀ [(Verifier.Layout.FlushesArith.link.d_c48_d54022a9,
    Verifier.Layout.FlushesArith.d_c48_d54022a9_words)])
  (ha3 : DataRef.InData e₀ [(Verifier.Layout.FlushesArith.link.d_c72_414ecd3a,
    Verifier.Layout.FlushesArith.d_c72_414ecd3a_words)])
  (hdf : DataRef.InData e₀ [(Verifier.Layout.FlushesSet.link.d_c16_fd223b85,
    Verifier.Layout.FlushesSet.d_c16_fd223b85_words)])
  (hdd : DataRef.InData e₀ [(Verifier.Layout.FlushesDeref.link.d_c8_aae89fc0,
    Verifier.Layout.FlushesDeref.d_c8_aae89fc0_words), (Verifier.Layout.FlushesDeref.link.d_c16_5ec0616d,
    Verifier.Layout.FlushesDeref.d_c16_5ec0616d_words)])
  (hd1 : DataRef.InData e₀ [(Verifier.Layout.FlushesJump.link.d_c8_f13ee6ed,
    Verifier.Layout.FlushesJump.d_c8_f13ee6ed_words)])
  (hd2 : DataRef.InData e₀ [(Verifier.Layout.FlushesJump.link.d_c8_23d7f42b,
    Verifier.Layout.FlushesJump.d_c8_23d7f42b_words)])
  (hd3 : DataRef.InData e₀ [(Verifier.Layout.FlushesJump.link.d_c8_aae89fc0,
    Verifier.Layout.FlushesJump.d_c8_aae89fc0_words)])
  (hck : DataRef.InData e₀ [(Verifier.Layout.ColumnKappas.link.d_c48_a47cc263,
    Verifier.Layout.ColumnKappas.d_c48_a47cc263_words)])
  (hcl : DataRef.InData e₀
    [(Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_d6dfd6bc, Alloc.Vec.VecForm.AsClone.Clone.d_c8_d6dfd6bc_words),
      (Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_51ab739d, Alloc.Vec.VecForm.AsClone.Clone.d_c8_51ab739d_words)])
  (hin : DataRef.InData e₀ [(Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1,
    Verifier.Layout.Table.CountColumns.d_c96_da3654e1_words Verifier.Layout.Table.CountColumns.link)])
  (hcd : Spec.Layout.Table.CountColumnsData e₀ Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1)
  (hcc : CountColumnsWinT.CountColumnsIn e₀ Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1)
include hnext hend hd hk hdata hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3 hck hcl hin hcd hcc

/-- **`build_layout` with no abort at the image** (function 45), at the lower heap end `e₀.lowerHeap h`. -/
theorem buildLayoutB :
    BuildLayoutB.SpecB (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.BuildLayout
      Needs.Verifier.Layout.BuildLayout :=
  have hlo : 0x78000000 ≤ (e₀.lowerHeap h).staticLo.toNat := by
    have := e₀.layout; show 0x78000000 ≤ e₀.staticLo.toNat; rw [hend] at this; exact this.1
  BuildLayoutB.total (env := e₀.lowerHeap h) (need := Needs.Verifier.Layout.BuildLayout)
    Verifier.Layout.BuildLayout.tmpl_eq Verifier.Layout.BuildLayout.wf hdata
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    (BoolB1a.allocW _ hnext) (RuntimeT.handleError _) (BoolB1a.reserveUsizeW _ hnext)
    (tablesFl e₀ h hnext hend hd hk hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3)
    (fun hs => BoolB1e.keccakShapeW _ hs) (columnKappasFl e₀ h hnext hend hck [0, 1, 2, 3, 4, 5])
    (BoolB1e3.stackW _ hnext hlo) (BoolB1a4.placementNextW _) (BoolB1a.doReserveW _ hnext)
    (BoolB1e18.extendTrustedW _ hnext hcl) (BoolB1e.countColumnsWinW _ hin hcd hcc)
    (BoolB1a.reserveBusBlockW _ hnext) (colFl e₀ h hnext hend hd) (BoolB1e18.cloneFormsW _ hnext hcl)
    (dropFormNB _) (RuntimeT.panicNounwindFmt _) (VecT.dropVecBusBlock _) (VecT6c.dropVecTable _)
    (RuntimeT.memcpy _ (MemT.memcpyT _))

/-- **Its heap use**: `NEXT` at most `blBudget` higher (`BuildLayoutB.within`). -/
theorem buildLayoutW :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.BuildLayout Needs.Verifier.Layout.BuildLayout
      (BuildLayoutB.PreB (e₀.lowerHeap h))
      (fun regs m r' m' => BuildLayoutT.PostT (e₀.lowerHeap h) regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + BuildLayoutBudB.blBudget regs m)
      BuildLayoutT.OutT :=
  BuildLayoutB.within (buildLayoutB e₀ h hnext hend hd hk hdata hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1
    hd2 hd3 hck hcl hin hcd hcc) fun hE => by
      rw [Env.lowerHeap_lowerHeap]
      exact buildLayoutB e₀ _ hnext hend hd hk hdata hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3 hck
        hcl hin hcd hcc

end

end

end Rv64mc.Table.BoolB1e19

/-- info: 'Rv64mc.Table.BoolB1e19.ckPreT_raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e19.ckPreT_raise

/-- info: 'Rv64mc.Table.BoolB1e19.tablesFl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e19.tablesFl

/-- info: 'Rv64mc.Table.BoolB1e19.colFl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e19.colFl

/-- info: 'Rv64mc.Table.BoolB1e19.columnKappasFl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e19.columnKappasFl

/-- info: 'Rv64mc.Table.BoolB1e19.dropFormNB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e19.dropFormNB

/-- info: 'Rv64mc.Table.BoolB1e19.buildLayoutB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e19.buildLayoutB

/-- info: 'Rv64mc.Table.BoolB1e19.buildLayoutW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e19.buildLayoutW
