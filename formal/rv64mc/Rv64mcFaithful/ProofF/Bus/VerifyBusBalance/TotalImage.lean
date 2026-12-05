/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.TotalImage

  **`verify_bus_balance` of the faithful image meets `VerifyBusBalanceC`** (wave B2): `total_of_parts` with the
  seven proved goals (`goalB26`, `goalB33` to `goalB37b`) and every callee discharged by its image theorem, at every
  need from the generated one, from environment facts only.

  ## Main results

  * `callees_image`: `Callees` at the image
  * `total_image`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.TotalOfParts
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsGoal
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BlkGoals
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfGoals
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfInGoal
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfAsGoal
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BlkGoals2
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BlkGoals3
import Rv64mcFaithful.ProofF.Bus.BusLayout
import Rv64mcFaithful.ProofF.Transcript.GrindCheckImage
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage
import Rv64mcFaithful.ProofF.Alloc.RustAlloc
import Rv64mcFaithful.ProofF.Transcript.DuplexImage
import Rv64mcFaithful.ProofF.Transcript.SumcheckImage
import Rv64mcFaithful.ProofF.Transcript.NextScalarsImage
import Rv64mcFaithful.ProofF.Transcript.NextScalarImage
import Rv64mcFaithful.ProofF.Multilinear.PolyEval
import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalEImage
import Rv64mcFaithful.ProofF.Multilinear.IndexMle
import Rv64mcFaithful.ProofF.Multilinear.EqKernelImage
import Rv64mcFaithful.ProofF.Multilinear.Dot
import Rv64mcFaithful.ProofF.Runtime.ConcatVec.ConcatVecImage
import Rv64mcFaithful.ProofF.Runtime.ConcatSlice.ConcatSliceImage
import Rv64mcFaithful.ProofF.Runtime.Panics
import Rv64mcFaithful.ProofF.Bus.TryMap
import Rv64mcFaithful.ProofF.Bus.ClaimsFrom
import Rv64mcFaithful.ProofF.Bus.Claim
import Rv64mcFaithful.ProofF.Bus.Framework
import Rv64mcFaithful.ProofF.Bus.FromElemForm
import Rv64mcFaithful.ProofF.Bus.FromElemForms
import Rv64mcFaithful.ProofF.Bus.Selectors
import Rv64mcFaithful.ProofF.Bus.Shifted
import Rv64mcFaithful.ProofF.Drop.DropGlueBusImage
import Rv64mcFaithful.ProofF.Field.EMul
import Rv64mcFaithful.ProofF.Field.EPow
import Rv64mcFaithful.ProofF.Field.Clmul
import Rv64mcFaithful.ProofF.Field.ESumChain
import Rv64mcFaithful.ProofF.Bytecode.Evaluate
import Rv64mcFaithful.ProofF.Layout.AddScaledImage
import Rv64mcFaithful.ProofF.Layout.FormEval
import Rv64mcFaithful.ProofF.Mem.Closure
import Rv64mc.GenF.Link.Verifier.Bus
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.ProofF.Shared MachineChecked.RiscV.Lift

/-- **The callees of the faithful image at their contracts**, each at its generated need, within the frame's at
every `need` from `verify_bus_balance`'s generated one: `keccak_f`'s tables, the class mask `0x8888…` (also
`clmul`'s), `pow`'s mask `0xaaaa…` and an 8-aligned stack limit in the environment. -/
theorem callees_image (env : EnvH) (hae : env.alloc = AllocEnv.image) (hdata : KeccakFData env)
    (hsl : env.stackLimit.toNat % 8 = 0) (hd8 : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (hda : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data) {need : Nat}
    (hn : GenF.Needs.Verifier.Bus.VerifyBusBalance ≤ need) :
    Callees env (liftProg GenF.fns) GenF.Verifier.Bus.VerifyBusBalance.link need := by
  unfold GenF.Needs.Verifier.Bus.VerifyBusBalance at hn
  obtain ⟨-, -, -, -, hG⟩ := Mem.Closure.alloc_image_c env (by rw [hae]; decide)
  obtain ⟨-, -, hGE, -, -, -, hGC, -, -⟩ := hG 224 le_rfl
  exact
    { busLayout := ⟨208, BusLayout.total_image env hae (by decide), by omega⟩
      grindCheck := ⟨928, Transcript.GrindCheck.grindCheck_image hdata hsl le_rfl, by omega⟩
      aff := Alloc.AllocateFirstFit.total_image env
      halt := Alloc.Halt.halt_image env
      dealloc := ⟨80, Alloc.Deallocate.total_image env le_rfl, by omega⟩
      duplex := ⟨880, Transcript.Duplex.duplex_image hdata hsl le_rfl, by omega⟩
      polyEval := ⟨272, Multilinear.PolyEval.total_image env hd8 le_rfl, by omega⟩
      rustAlloc := ⟨48, Alloc.RustAlloc.total_image env le_rfl (Alloc.Halt.halt_image env), by omega⟩
      sumcheck := ⟨1376, Transcript.Sumcheck.total_image hae hdata hsl hd8 (by decide), by omega⟩
      nextScalars := ⟨1040, Transcript.NextScalars.total_image hae hdata hsl (by decide), by omega⟩
      multilinearEval := ⟨816, Multilinear.MultilinearEvalE.total_image env hae hd8 le_rfl, by omega⟩
      concatVec := ⟨320, Runtime.ConcatVec.total_image env hae (by decide), by omega⟩
      nextScalar := ⟨928, Transcript.NextScalar.nextScalar_image hdata hsl le_rfl, by omega⟩
      tryMap := ⟨160, TryMap.total_image env hae (by decide), by omega⟩
      claimsFrom := ⟨80, ClaimsFrom.total_image env hae (by decide), by omega⟩
      claim := ⟨128, Claim.total_image env hae (by decide), by omega⟩
      indexMle := ⟨304, Multilinear.IndexMle.total_image env hd8 le_rfl, by omega⟩
      dropClaims := ⟨144, Drop.Bus.columnClaims_image env hae (by decide), by omega⟩
      concatSlice := ⟨320, Runtime.ConcatSlice.total_image env hae (by decide), by omega⟩
      eqKernel := ⟨752, Multilinear.EqKernel.total_image env hae hd8 le_rfl, by omega⟩
      dot := ⟨288, Multilinear.Dot.total_image env hd8 le_rfl, by omega⟩
      mul := ⟨240, Field.EMul.total_image env hd8 le_rfl, by omega⟩
      evaluate := ⟨1216, Bytecode.Evaluate.total_image env hae hd8 (by decide), by omega⟩
      growClaims := ⟨224, hGC, by omega⟩
      pow := ⟨288, Field.EPow.total_image env hd8 hda le_rfl, by omega⟩
      framework := ⟨560, Framework.total_image env hae hd8 (by decide), by omega⟩
      fromElemForm := ⟨192, FromElemForm.total_image env hae (by decide), by omega⟩
      fromElemForms := ⟨320, FromElemForms.total_image env hae (by decide), by omega⟩
      selectors := ⟨464, Selectors.total_image env hae hd8 (by decide), by omega⟩
      shifted := ⟨80, Shifted.total_image env hae (by decide), by omega⟩
      addScaled := ⟨416, Layout.AddScaled.total_image env hae hd8 (by decide), by omega⟩
      clmul := ⟨160, Field.Clmul.total_image env hd8 le_rfl, by omega⟩
      formEval := ⟨336, Layout.FormEval.total_image env (by decide) hd8, by omega⟩
      sumChain := ⟨144, Field.ESumChain.total_image env hae le_rfl, by omega⟩
      growTotals := ⟨224, hGE, by omega⟩
      dropSides := ⟨128, Drop.Bus.sides_image env hae (by decide), by omega⟩
      memcpy := ⟨16, Mem.Closure.memcpy_image env le_rfl, by omega⟩
      dropLayout := ⟨112, Drop.Bus.busLayout_image env hae (by decide), by omega⟩
      sliceIndexFail := Runtime.Panics.sliceIndexFail_image env 0
      panicFmt := Alloc.Halt.panic_fmt_image env 0
      panicBoundsCheck := Runtime.Panics.panicBoundsCheck_image env 0 }

/-- **`verify_bus_balance` of the faithful image meets `VerifyBusBalanceC`**, for every `need` at least its
generated need, on the image's allocator, from environment facts only:
`keccak_f`'s tables, the class mask `0x8888…`, `vec![None; n]`'s bound `0x0555…`, `pow`'s mask `0xaaaa…`, the count
side's weights `[1]`, the zero block `d_c96_2ea9ab91` and an 8-aligned stack limit. -/
theorem total_image (env : EnvH)
    (hae : env.alloc = AllocEnv.image) (hdata : KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0)
    (hd8 : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (hd5 : (0xa0000388#64, 0x0555555555555555#64) ∈ env.data)
    (hda : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data)
    (hd16 : DataWords env 0xa0000420#64 GenF.Verifier.Bus.VerifyBusBalance.d_c16_4cbbd8ca_words)
    (hd96 : DataWords env 0xa00012b8#64 GenF.Verifier.Bus.VerifyBusBalance.d_c96_2ea9ab91_words) {need : Nat}
    (hn : GenF.Needs.Verifier.Bus.VerifyBusBalance ≤ need) :
    VerifyBusBalanceC env (liftProg GenF.fns) GenF.Idx.Verifier.Bus.VerifyBusBalance need := by
  have hss := env.stat_le_stack
  rw [hae] at hss; simp only [AllocEnv.image] at hss
  exact total_of_parts goalB26 BfIn.goalB33 Bf.goalB34 Bf.goalB35 goalB36 goalB37a goalB37b
    GenF.Verifier.Bus.VerifyBusBalance.tmpl_eq GenF.Verifier.Bus.VerifyBusBalance.wf hae rfl
    (callees_image env hae hdata hsl hd8 hda hn)
    ⟨hd5, hd8, hd16, hd96, by show 0xa00012b8 + 96 ≤ env.stackLimit.toNat; omega⟩

end Rv64mc.ProofF.Bus.VerifyBusBalance

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.callees_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.callees_image

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.total_image
