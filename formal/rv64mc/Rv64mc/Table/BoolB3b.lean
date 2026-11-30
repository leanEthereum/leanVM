/-
  Rv64mc.Table.BoolB3b

  Wave 8 track B3b, `walk`'s prerequisites at the image (`liftProg Gen.fns`):

  * `tableSumcheckL`, `tableSumcheckLW`: `table_sumcheck` (54) with no abort and the rows' shape
    (`TableSumcheckB.specL`: unless `Err`, `min(tables, heights)` rows, row `j`'s values `TABLE_WIDTHS[opcode]` `E`s,
    `Placed`), budget `tsBudget` as `BoolB2c4.tableSumcheckW`'s.
  * `tableSumcheckLF`: the same at every `env.lowerHeap h` with the functional postcondition
    (`TableSumcheckW.PostF`) and the rows' points and values by length (`RowsPt`), the functional precondition read
    at `env` (`TableSumcheckB.combineL` over `BusP8P6f.tableSumcheckF`).
  * `transcriptNewW`, `digestHalvesW`, `committedW`, `grindingBitsW`, `finishW`, `dropVecStackClaimW`,
    `dropVecVecFormW`, `dropLayoutW`: `walk`'s callees 43, 56, 57, 50, 67, 68, 69, 70 keep `NEXT` (budget `0`,
    `HoldsT.within` over the contracts `WalkT6.walk` calls them by, under `WalkB.KeepsNext`'s preconditions).

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB2c4
import Rv64mc.Table.BusP8P6f
import Rv64mc.Proof.Bus.TableSumcheckBL.Fn
import Rv64mc.Proof.WalkB.KeepsNext
import Rv64mc.Table.TranscriptT3
import Rv64mc.Table.TranscriptT
import Rv64mc.Table.RuntimeT
import Rv64mc.Table.VecT
import Rv64mc.Table.VecT6c
import Rv64mc.Table.CopyUseT
import Rv64mc.Gen.Link.Verifier
import Rv64mc.Gen.Link.Core

namespace Rv64mc.Table.BoolB3b

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout Rv64mc.Proof.Runtime

section TableSumcheck

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hd : FieldT.ClmulTable env)
include hnext hd

/-- **`table_sumcheck` with no abort and the rows' shape** (function 54). -/
theorem tableSumcheckL (hk : HashT.KeccakTables env)
    (hopt : DataRef.InData env [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
      Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)])
    (hnc : DataRef.InData env [(Verifier.Layout.Table.NConstraints.link.d_c48_401b839e,
      Verifier.Layout.Table.NConstraints.d_c48_401b839e_words)])
    (hw : DataRef.InData env [(Verifier.Bus.TableSumcheck.link.d_c48_a47cc263,
      Verifier.Bus.TableSumcheck.d_c48_a47cc263_words)]) :
    Proof.Bus.TableSumcheckB.specL env (liftProg fns) Idx.Verifier.Bus.TableSumcheck Needs.Verifier.Bus.TableSumcheck :=
  Proof.Bus.TableSumcheckB.totalL env _ _ _ Verifier.Bus.TableSumcheck.tmpl_eq Verifier.Bus.TableSumcheck.wf hw
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (BoolB1a3.fromElemOptionEW env hnext hopt) (BoolB1c4.sumcheckW env hk hnext hd) (BoolB1a.allocW env hnext)
    (BoolB1a.reserveEW env hnext) (BoolB1a3.fromElemEW env hnext) (BoolB1c4.eMulW env hd) (BoolB0.memcpyW env)
    (BoolB2b2.nextScalarsWE env hk hnext) (BoolB1e.nConstraintsW env hnc) (BoolB2c4.constraintsWL env hnext hd)
    (BoolB1b.dotSafeW env hd) (BoolB2c2F.formEvaluateGW env hd)

/-- **Its heap use**: `NEXT` at most `tsBudget` bytes higher. -/
theorem tableSumcheckLW (hk : HashT.KeccakTables env)
    (hopt : DataRef.InData env [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
      Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)])
    (hnc : DataRef.InData env [(Verifier.Layout.Table.NConstraints.link.d_c48_401b839e,
      Verifier.Layout.Table.NConstraints.d_c48_401b839e_words)])
    (hw : DataRef.InData env [(Verifier.Bus.TableSumcheck.link.d_c48_a47cc263,
      Verifier.Bus.TableSumcheck.d_c48_a47cc263_words)]) :
    HoldsT env (liftProg fns) Idx.Verifier.Bus.TableSumcheck Needs.Verifier.Bus.TableSumcheck
      (Proof.Bus.TableSumcheckB.PreB env) (fun regs m r' m' => Proof.Bus.TableSumcheckB.PostL env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Proof.Bus.TableSumcheckB.tsBudget regs m)
      Proof.Bus.TableSumcheckT.Out :=
  Proof.Bus.TableSumcheckB.withinL (tableSumcheckL env hnext hd hk hopt hnc hw)
    fun hE => tableSumcheckL (env.lowerHeap hE) hnext hd hk hopt hnc hw

/-- **`table_sumcheck` with no abort, the rows' shape, its heap use and its functional postcondition** at every
    heap end `env.lowerHeap h`, for an `env` whose heap ends at `HEAP_END`. -/
theorem tableSumcheckLF (hend : env.heapEnd = 0x78000000#64) (hk : HashT.KeccakTables env)
    (hopt : DataRef.InData env [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
      Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)])
    (hnc : DataRef.InData env [(Verifier.Layout.Table.NConstraints.link.d_c48_401b839e,
      Verifier.Layout.Table.NConstraints.d_c48_401b839e_words)])
    (hw : DataRef.InData env [(Verifier.Bus.TableSumcheck.link.d_c48_a47cc263,
      Verifier.Bus.TableSumcheck.d_c48_a47cc263_words)]) (h : Word) :
    Proof.Bus.TableSumcheckB.specLF env h (liftProg fns) Idx.Verifier.Bus.TableSumcheck
      Needs.Verifier.Bus.TableSumcheck :=
  Proof.Bus.TableSumcheckB.combineL (tableSumcheckLW (env.lowerHeap h) hnext hd hk hopt hnc hw)
    (BusP8P6f.tableSumcheckF env hnext hend hk hd hopt hnc hw) (by rw [hend]; decide)

end TableSumcheck

section KeepsNext

open Rv64mc.Proof.WalkB

variable (env : Env)

/-- **`Transcript::new` keeps `NEXT`** (function 43), the proof's stream `Placed`. -/
theorem transcriptNewW (hk : HashT.KeccakTables env) :
    HoldsT env (liftProg fns) Idx.Verifier.Transcript.Transcript.New Needs.Verifier.Transcript.Transcript.New
      (TnPreB env) (fun regs m r' m' => Proof.Transcript.TranscriptNewT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0) (Spec.Whir.SretOut Layouts.Transcript.byteSize) :=
  HoldsT.within (Pre := TnPreB) (B := fun _ _ => 0) ((TranscriptT3.transcriptNew env hk).pre_mono fun _ _ h => h.1)
    (fun hE => (TranscriptT3.transcriptNew (env.lowerHeap hE) hk).pre_mono fun _ _ h => h.1)
    fun _ _ _ _ _ h hE => tnPreB_lower h (by omega)

/-- **`Digest::halves` keeps `NEXT`** (function 56), at `WalkT.hvSafe`'s contract. -/
theorem digestHalvesW :
    HoldsT env (liftProg fns) Idx.Verifier.Hash.Digest.Halves Needs.Verifier.Hash.Digest.Halves
      (Proof.WalkT.HvSafePre env) (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Spec.Hash.DigestHalves.Out :=
  HoldsT.within (Pre := Proof.WalkT.HvSafePre) (B := fun _ _ => 0)
    (Proof.WalkT.hvSafe env _ _ _ Verifier.Hash.Digest.Halves.tmpl_eq Verifier.Hash.Digest.Halves.wf
      (need := Needs.Verifier.Hash.Digest.Halves) (by decide) (CopyUseT.digestWords env))
    (fun hE => Proof.WalkT.hvSafe (env.lowerHeap hE) _ _ _ Verifier.Hash.Digest.Halves.tmpl_eq
      Verifier.Hash.Digest.Halves.wf (need := Needs.Verifier.Hash.Digest.Halves) (by decide)
      (CopyUseT.digestWords (env.lowerHeap hE)))
    fun _ _ _ _ _ h hE => hvPre_lower h (by omega)

/-- **`Layout::committed` keeps `NEXT`** (function 57), at `WalkT.cmSafe`'s contract, the placements and the slot
    `Placed`. -/
theorem committedW :
    HoldsT env (liftProg fns) Idx.Verifier.Layout.Layout.Committed Needs.Verifier.Layout.Layout.Committed
      (CmPreB env) (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) Spec.Layout.Committed.Out :=
  HoldsT.within (Pre := CmPreB) (B := fun _ _ => 0)
    ((Proof.WalkT.cmSafe env _ _ _ Verifier.Layout.Layout.Committed.tmpl_eq
      Needs.Verifier.Layout.Layout.Committed).pre_mono fun _ _ h => h.1)
    (fun hE => (Proof.WalkT.cmSafe (env.lowerHeap hE) _ _ _ Verifier.Layout.Layout.Committed.tmpl_eq
      Needs.Verifier.Layout.Layout.Committed).pre_mono fun _ _ h => h.1)
    fun _ _ _ _ _ h hE => cmPreB_lower h (by omega)

/-- **`grinding_bits` keeps `NEXT`** (function 50). -/
theorem grindingBitsW :
    HoldsT env (liftProg fns) Idx.Verifier.Transcript.GrindingBits Needs.Verifier.Transcript.GrindingBits
      (fun _ _ => True) (fun regs m r' m' => Spec.Transcript.GrindingBits.Post regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun _ _ _ => True) (B := fun _ _ => 0) (TranscriptT.grindingBits env)
    (fun hE => TranscriptT.grindingBits (env.lowerHeap hE)) fun _ _ _ _ _ _ _ => trivial

/-- **`Transcript::finish` keeps `NEXT`** (function 67), at `WalkT.finishSafe`'s contract, the transcript and its
    proof `Placed`. -/
theorem finishW :
    HoldsT env (liftProg fns) Idx.Verifier.Transcript.Transcript.Finish Needs.Verifier.Transcript.Transcript.Finish
      (FinPreB env) (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := FinPreB) (B := fun _ _ => 0)
    ((Proof.WalkT.finishSafe env _ _ _ Verifier.Transcript.Transcript.Finish.tmpl_eq
      Needs.Verifier.Transcript.Transcript.Finish).pre_mono fun _ _ h => h.1)
    (fun hE => (Proof.WalkT.finishSafe (env.lowerHeap hE) _ _ _ Verifier.Transcript.Transcript.Finish.tmpl_eq
      Needs.Verifier.Transcript.Transcript.Finish).pre_mono fun _ _ h => h.1)
    fun _ _ _ _ _ h hE => finPreB_lower h (by omega)

/-- **The drop glue of `Vec<(StackWeight, E)>` keeps `NEXT`** (function 68). -/
theorem dropVecStackClaimW :
    HoldsT env (liftProg fns) Idx.Core.Ptr.DropGlueVecTStackWeightEE Needs.Core.Ptr.DropGlueVecTStackWeightEE
      (fun _ _ => True) (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun _ _ _ => True) (B := fun _ _ => 0) (RuntimeT.dropVecStackClaim env)
    (fun hE => RuntimeT.dropVecStackClaim (env.lowerHeap hE)) fun _ _ _ _ _ _ _ => trivial

/-- **The drop glue of `Vec<Vec<Form>>` keeps `NEXT`** (function 69). -/
theorem dropVecVecFormW :
    HoldsT env (liftProg fns) Idx.Core.Ptr.DropGlueVecVecForm Needs.Core.Ptr.DropGlueVecVecForm
      (fun regs m => VecReprT.BufT env m (regs .x11) (regs .x10) 24)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun e regs m => VecReprT.BufT e m (regs .x11) (regs .x10) 24) (B := fun _ _ => 0)
    (VecT.dropVecVecForm env) (fun hE => VecT.dropVecVecForm (env.lowerHeap hE))
    fun _ _ _ _ _ h _ => (pre_facts h).2.2

/-- **The drop glue of `Layout` keeps `NEXT`** (function 70). -/
theorem dropLayoutW :
    HoldsT env (liftProg fns) Idx.Core.Ptr.DropGlueLayout Needs.Core.Ptr.DropGlueLayout
      (DropLayoutT.PreT env) (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := DropLayoutT.PreT) (B := fun _ _ => 0) (VecT6c.dropLayout env)
    (fun hE => VecT6c.dropLayout (env.lowerHeap hE)) fun _ _ _ _ _ h hE => dropLayout_lower h (by omega)

end KeepsNext

end Rv64mc.Table.BoolB3b

/-- info: 'Rv64mc.Table.BoolB3b.tableSumcheckL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3b.tableSumcheckL

/-- info: 'Rv64mc.Table.BoolB3b.tableSumcheckLW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3b.tableSumcheckLW

/-- info: 'Rv64mc.Table.BoolB3b.tableSumcheckLF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3b.tableSumcheckLF

/-- info: 'Rv64mc.Table.BoolB3b.transcriptNewW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3b.transcriptNewW

/-- info: 'Rv64mc.Table.BoolB3b.digestHalvesW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3b.digestHalvesW

/-- info: 'Rv64mc.Table.BoolB3b.committedW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3b.committedW

/-- info: 'Rv64mc.Table.BoolB3b.grindingBitsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3b.grindingBitsW

/-- info: 'Rv64mc.Table.BoolB3b.finishW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3b.finishW

/-- info: 'Rv64mc.Table.BoolB3b.dropVecStackClaimW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3b.dropVecStackClaimW

/-- info: 'Rv64mc.Table.BoolB3b.dropVecVecFormW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3b.dropVecVecFormW

/-- info: 'Rv64mc.Table.BoolB3b.dropLayoutW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3b.dropLayoutW
