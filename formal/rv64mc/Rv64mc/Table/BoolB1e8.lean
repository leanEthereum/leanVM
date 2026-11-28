/-
  Rv64mc.Table.BoolB1e8

  `MainSpecB`'s second contracts of wave 8's track B1e at the image, batch 8, at every heap end `e₀.lowerHeap h`
  below an `e₀` whose heap ends at `HEAP_END` (`hend`, which the functional `clone` of track P5 needs), as
  `BoolB1e5`'s, and at a plain `env` (the `…E` forms, through `Env.raise`):

  * `specExtendFormB`, `specExtendFormW` (`specExtendFormBE`, `specExtendFormWE`): `Vec<Form>::spec_extend` from a
    slice (202) with no abort, cloning its source, under `Fits` of `seBudget fs` (`reserve`'s charge and the source's
    clones from their Model values), and its heap use that budget; given its bound's word in the static data.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.BoolB1e7
import Rv64mc.Table.LayoutP8P5g
import Rv64mc.Proof.Layout.SpecExtendFormB

namespace Rv64mc.Table.BoolB1e8

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

section
variable (e₀ : Env) (h : Word) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = e₀.nextAddr)
  (hend : e₀.heapEnd = 0x78000000#64)
  (hds : DataRef.InData e₀
    [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
      Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)])
include hnext hend hds

/-- `Vec<Form>::spec_extend` from a slice with no abort, cloning its source. -/
theorem specExtendFormB :
    SpecExtendFormB.SpecB (e₀.lowerHeap h) (liftProg fns)
      Idx.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend
      Needs.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend :=
  SpecExtendFormB.total (e₀.lowerHeap h) _ _ Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link
    Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.tmpl_eq
    Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.wf hds (by decide) (by decide) (by decide)
    (by decide) (BoolB1a.reserveFormW _ hnext) (BoolB1a.allocW _ hnext)
    (AddScaledInsB.cloneBF_lower (by rw [hend]; decide) (BoolB1a3.cloneUsizeW _ hnext)
      (LayoutP8P5c.cloneUsizeF e₀ hnext hend))
    (RuntimeT.handleError _)

/-- Its heap use: `NEXT` at most `seBudget fs` higher. -/
theorem specExtendFormW (fs : List LeanVM.Protocol.Verifier.Form) :
    HoldsT (e₀.lowerHeap h) (liftProg fns) Idx.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend
      Needs.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend
      (SpecExtendFormB.PreB (e₀.lowerHeap h) fs)
      (fun regs m r' m' => SpecExtendFormF.PostF (e₀.lowerHeap h) fs regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + SpecExtendFormB.seBudget fs regs m)
      SpecExtendFormT.OutT :=
  SpecExtendFormB.within (specExtendFormB e₀ h hnext hend hds)
    (fun hE => by rw [Env.lowerHeap_lowerHeap]; exact specExtendFormB e₀ _ hnext hend hds) fs

end

section
variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hlo : 0x78000000 ≤ env.staticLo.toNat)
  (hds : DataRef.InData env
    [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
      Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)])
include hnext hlo hds

/-- `Vec<Form>::spec_extend` from a slice with no abort, at `env`. -/
theorem specExtendFormBE :
    SpecExtendFormB.SpecB env (liftProg fns) Idx.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend
      Needs.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend :=
  fun fs => HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    specExtendFormB (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hds fs

/-- Its heap use at `env`: `NEXT` at most `seBudget fs` higher. -/
theorem specExtendFormWE (fs : List LeanVM.Protocol.Verifier.Form) :
    HoldsT env (liftProg fns) Idx.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend
      Needs.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend (SpecExtendFormB.PreB env fs)
      (fun regs m r' m' => SpecExtendFormF.PostF env fs regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + SpecExtendFormB.seBudget fs regs m)
      SpecExtendFormT.OutT :=
  HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    specExtendFormW (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hds fs

end

end Rv64mc.Table.BoolB1e8

/-- info: 'Rv64mc.Table.BoolB1e8.specExtendFormB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e8.specExtendFormB

/-- info: 'Rv64mc.Table.BoolB1e8.specExtendFormW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e8.specExtendFormW

/-- info: 'Rv64mc.Table.BoolB1e8.specExtendFormBE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e8.specExtendFormBE

/-- info: 'Rv64mc.Table.BoolB1e8.specExtendFormWE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1e8.specExtendFormWE
