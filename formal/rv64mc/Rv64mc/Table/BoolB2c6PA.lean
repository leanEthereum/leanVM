/-
  Rv64mc.Table.BoolB2c6PA

  `MainSpecB`'s second contracts of wave 8's track B2c at the image, batch 6, for `verify_bus_balance`'s part A.

  * `busLayoutBF`: `bus_layout` (150) with no abort, its heap use and its value (`BusLayoutBF.SpecBF`), at every heap
    end `e₀.lowerHeap h` below an `e₀` whose heap ends at `HEAP_END` (`hend`), from `BoolB1e2.busLayoutW` and
    `BusP8P6d.busLayoutF`; `busLayoutBFE` the same at a plain `env` (`Env.raise`, as `BoolB2c6.addScaledBGE`).
  * `busGrindingBitsW`: `bus_grinding_bits` (no abort already) with its heap use `0`, from `BusT.busGrindingBits`.

  ## Main results

  * `busLayoutBF`, `busLayoutBFE`, `busGrindingBitsW`
-/

import Rv64mc.Table.BoolB1e2
import Rv64mc.Table.BusP8P6d
import Rv64mc.Table.BusT
import Rv64mc.Proof.Bus.BusLayoutBF

namespace Rv64mc.Table.BoolB2c6PA

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bus

/-- `bus_layout` with no abort and its value, at every lower heap end of `e₀`. -/
theorem busLayoutBF (e₀ : Env) (h : Word)
    (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = e₀.nextAddr)
    (hend : e₀.heapEnd = 0x78000000#64) :
    BusLayoutBF.SpecBF (e₀.lowerHeap h) (liftProg fns) Idx.Verifier.Bus.BusLayout Needs.Verifier.Bus.BusLayout :=
  BusLayoutBF.specBF_of (by rw [hend]; decide) (BoolB1e2.busLayoutW (e₀.lowerHeap h) hnext)
    (BusP8P6d.busLayoutF e₀ hnext hend)

/-- `bus_layout` with no abort and its value, at `env`. -/
theorem busLayoutBFE (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hlo : 0x78000000 ≤ env.staticLo.toNat) :
    BusLayoutBF.SpecBF env (liftProg fns) Idx.Verifier.Bus.BusLayout Needs.Verifier.Bus.BusLayout :=
  fun fw bs => HoldsT.of_heapEnd_le fun he => env.raise_lowerHeap hlo he ▸
    busLayoutBF (env.raise hlo) env.heapEnd hnext (env.raise_heapEnd hlo) fw bs

/-- `bus_grinding_bits` with its heap use `0`. -/
theorem busGrindingBitsW (env : Env) :
    HoldsT env (liftProg fns) Idx.Verifier.Bus.BusGrindingBits Needs.Verifier.Bus.BusGrindingBits
      Spec.Bus.BusGrindingBits.Pre
      (fun r m r' m' => Spec.Bus.BusGrindingBits.Post r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun _ => Spec.Bus.BusGrindingBits.Pre) (B := fun _ _ => 0) (BusT.busGrindingBits env)
    (fun hE => BusT.busGrindingBits (env.lowerHeap hE)) fun _ _ _ _ _ h _ => h.1.2.2.2.2.1

end Rv64mc.Table.BoolB2c6PA

/-- info: 'Rv64mc.Table.BoolB2c6PA.busLayoutBF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c6PA.busLayoutBF

/-- info: 'Rv64mc.Table.BoolB2c6PA.busLayoutBFE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c6PA.busLayoutBFE

/-- info: 'Rv64mc.Table.BoolB2c6PA.busGrindingBitsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB2c6PA.busGrindingBitsW
