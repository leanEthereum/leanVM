/-
  Rv64mc.Table.BoolB2c6

  `MainSpecB`'s second contracts of wave 8's track B2c at the image, batch 6.

  * `addScaledBG`: `Form::add_scaled` (163) with no abort and no ghost (`AddScaledBG.SpecBG`): its values read from
    memory, its heap use `asBS` over `self`'s length word, `other`'s length and a monomial bound, and
    `AddScaledFreshT`'s postcondition; at every heap end `e₀.lowerHeap h` below an `e₀` whose heap ends at `HEAP_END`
    (`hend`), as `BoolB1e5`'s, from `BoolB1e5.addScaledW` and `LayoutT7c4s.addScaledFresh`.
  * `addScaledBGE`: the same at a plain `env` (`Env.raise`, as `BoolB1e6`).

  ## Main results

  * `addScaledBG`, `addScaledBGE`
-/

import Rv64mc.Table.BoolB1e6
import Rv64mc.Table.LayoutT7c4s
import Rv64mc.Proof.Layout.AddScaledBG

namespace Rv64mc.Table.BoolB2c6

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

/-- `Form::add_scaled` with no abort and no ghost, at every lower heap end of `e₀`. -/
theorem addScaledBG (e₀ : Env) (h : Word) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = e₀.nextAddr)
    (hend : e₀.heapEnd = 0x78000000#64) (hd : FieldT.ClmulTable e₀) :
    AddScaledBG.SpecBG (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Layout.Form.AddScaled
      Needs.Verifier.Layout.Form.AddScaled :=
  AddScaledBG.specBG_of (by rw [hend]; decide) (BoolB1e5.addScaledW e₀ h hnext hend hd)
    (LayoutT7c4s.addScaledFresh e₀ hnext hend hd)

/-- `Form::add_scaled` with no abort and no ghost, at `env`. -/
theorem addScaledBGE (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hlo : 0x78000000 ≤ env.staticLo.toNat) (hd : FieldT.ClmulTable env) :
    AddScaledBG.SpecBG env (liftProg fns) Idx.Verifier.Layout.Form.AddScaled Needs.Verifier.Layout.Form.AddScaled :=
  fun lo D => HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    addScaledBG (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) hd lo D

end Rv64mc.Table.BoolB2c6

/-- info: 'Rv64mc.Table.BoolB2c6.addScaledBG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c6.addScaledBG

/-- info: 'Rv64mc.Table.BoolB2c6.addScaledBGE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c6.addScaledBGE
