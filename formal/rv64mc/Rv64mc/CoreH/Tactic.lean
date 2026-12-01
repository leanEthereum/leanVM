/-
  Rv64mc.CoreH.Tactic

  What `rv_symT` (`Tactic/SymT.lean`) leaves of a `HoldsTH` proof and closes for `HoldsT` by itself: the frame,
  `Static` and `WindowsH`. `rv_symT` is generic in the contract (it steps `Total` goals, and calls through any
  definition that unfolds to `Isa.TContract`), but its side-goal closer knows today's `Env.Frame`, `Env.Static` and
  `Windows` by name. Rather than edit the executor (which every proof imports), this module adds, in a new file:

  * `rv_frameW`: a goal `FrameW W m X`, with `X` the memory the function made from `m` by stores and calls, reduced to
    one goal `W a` per store (`FrameW.setMem`, `FrameW.setByte`) and one write-set inclusion per callee frame in the
    context (`FrameW.trans`); `FrameW.refl` at `m`.
  * `rv_staticH`: a goal `env.Static X` through stores, to one apartness goal per store, from a hypothesis.
  * `rv_windowsH h`: a callee's `WindowsH env t M` from the entry's `h : WindowsH env top m`, the code map kept by
    `simp` over the stores and the callees' code facts in the context, the stack top lower by `omega`.
  * `memNat` over stores: `memNat_setMem_eq`, `memNat_setMem_ne`.

  ## Main results

  * `FrameW.setByte`, `memNat_setMem_eq`, `memNat_setMem_ne`, `memNat_setMem`
  * `rv_frameW`, `rv_staticH`, `rv_windowsH`
-/

import Rv64mc.CoreH.HoldsT

namespace Rv64mc

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap

/-- A byte store, into the write set at its doubleword. -/
theorem FrameW.setByte {W : Word → Prop} {m m₁ : MachineState} {a : Word} {c : BitVec 8} (h : FrameW W m m₁)
    (ha : W (alignToDword a)) : FrameW W m (m₁.setByte a c) :=
  h.setMem ha

/-- A store keeps the code map. -/
theorem code_setMem' {m : MachineState} {a v : Word} : (m.setMem a v).code = m.code := MachineState.code_setMem

theorem memNat_setMem_eq {m : MachineState} {a v : Word} {x : Nat} (hx : x = a.toNat) :
    memNat (m.setMem a v) x = v.toNat := by
  subst hx
  simp [memNat, MachineState.getMem, MachineState.setMem]

theorem memNat_setMem_ne {m : MachineState} {a v : Word} {x : Nat} (hx : x < 2 ^ 64) (hne : x ≠ a.toNat) :
    memNat (m.setMem a v) x = memNat m x := by
  have : BitVec.ofNat 64 x ≠ a := fun h => hne (by rw [← h, BitVec.toNat_ofNat]; omega)
  simp [memNat, MachineState.getMem, MachineState.setMem, this]

/-- `memNat` after a store, as a function. -/
theorem memNat_setMem {m : MachineState} {a v : Word} :
    memNat (m.setMem a v) = fun x => if BitVec.ofNat 64 x = a then v.toNat else memNat m x := by
  funext x
  by_cases h : BitVec.ofNat 64 x = a <;> simp [memNat, MachineState.getMem, MachineState.setMem, h]

end Rv64mc

/-- **`rv_frameW`**: `FrameW W m X` through the stores and the callee frames in the context, leaving `W a` for each
store and `∀ a, W' a → W a` for each callee. -/
macro "rv_frameW" : tactic => `(tactic|
  repeat (first
    | exact Rv64mc.FrameW.refl _ _
    | refine Rv64mc.FrameW.setMem ?_ ?_
    | refine Rv64mc.FrameW.setByte ?_ ?_
    | (refine Rv64mc.FrameW.trans ?_ (by assumption) ?_)))

/-- **`rv_staticH`**: `env.Static X` through the stores from a hypothesis, leaving each store's apartness from the
static data. -/
macro "rv_staticH" : tactic => `(tactic|
  repeat (first
    | assumption
    | refine Rv64mc.EnvH.static_setMem ?_ ?_))

/-- **`rv_windowsH h`**: a callee's `WindowsH` from the entry's `h`, the code map by `simp`, the stack top by
`omega`. -/
macro "rv_windowsH " h:term : tactic => `(tactic|
  first
    | exact $h
    | exact ($h).after (by simp only [MachineState.code_setMem, MachineState.code_setByte, *])
    | exact (($h).callee (by omega)).after (by simp only [MachineState.code_setMem, MachineState.code_setByte, *]))

/-- info: 'Rv64mc.memNat_setMem_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.memNat_setMem_ne
