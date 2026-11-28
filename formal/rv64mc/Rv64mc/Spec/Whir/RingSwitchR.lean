/-
  Rv64mc.Spec.Whir.RingSwitchR

  `ring_coefficients` and `ring_target` with their arguments in the registers the image passes them in. `f` is
  always `RING_MAP_WIDTH = 8` challenges long, a length the compiler folded into both functions: `ring_switch` passes
  `f`'s pointer alone, so `ring_coefficients(f, g)` takes `f` in `a1` and `g` as `(a2, a3)` (`ring_switch`'s template
  labels 35 to 40), and `ring_target(s, f, g)` takes `s` as `(a0, a1)`, `f` in `a2` and `g` as `(a3, a4)` (labels 41
  to 47); `Spec.Whir.RingSwitch.coefficientsSpec` and `targetSpec` read `f` as a slice and `g` one register later.
  The total contracts (`RingCoefficientsT.PreT`, `RingTargetT.PreT`) read these registers. Otherwise as the first
  contracts: each slice's elements in the heap (`ESlice`, `Live`; at the site `f` and `g` are `samples`' vector's
  halves and `s` a vector's elements).

  ## Main definitions

  * `CoefficientsPreR`, `coefficientsSpecR`, `TargetPreR`, `targetSpecR`, `SwitchPreR`, `switchSpecR`

  `ring_switch`'s first contract (`switchSpec`) cannot be proved either: it calls `grind_check` (template step 17),
  whose precondition asks the transcript's proof safe from the callee's frame (`ProofSafe`), and its `SwitchPre`
  does not give it, nor that the result's slot is apart from the proof and the point's header apart from the
  transcript (the slot is written at steps 57 to 64 and the header read at steps 48 to 50, after the transcript's
  writes). `SwitchPreR` adds the three, as `RingSwitchT.PreT` has them; `walk` (step 589) meets them: the slot at
  `sp + 0x2c0`, the header at `sp + 0x440`, the transcript at `sp + 0x98` of its frame, the proof in `main`'s.
-/

import Rv64mc.Spec.Whir.RingSwitch

namespace Rv64mc.Spec.Whir.RingSwitch

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Whir.RingWeight Rv64mc.Spec.Transcript

/-- `RING_MAP_WIDTH` elements' limbs from `a`, in the heap. -/
def FAt (env : Env) (m : MachineState) (a : Word) (f : List E) : Prop :=
  f.length = 8 ∧ EListAt m a (f.map Model.limbs) ∧ env.Live m a (Layouts.E.byteSize * 8)

def CoefficientsPreR (env : Env) (f g : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  env.Owned m (regs .x2) (regs .x10) Layouts.Vec.byteSize ∧ FAt env m (regs .x11) f ∧
    ESlice env m (regs .x12) (regs .x13) g

/-- **The contract of `ring_coefficients` as compiled**, function `i` of `p` with `need` bytes of stack. -/
def coefficientsSpecR (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ f g, Holds env p i need (CoefficientsPreR env f g) (CoefficientsPost env f g) (SretOut Layouts.Vec.byteSize)

def TargetPreR (env : Env) (s f g : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  ESlice env m (regs .x10) (regs .x11) s ∧ FAt env m (regs .x12) f ∧ ESlice env m (regs .x13) (regs .x14) g

/-- **The contract of `ring_target` as compiled**, function `i` of `p` with `need` bytes of stack. -/
def targetSpecR (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ s f g, Holds env p i need (TargetPreR env s f g) (TargetPost s f g)

def SwitchPreR (env : Env) (t : Model.TState) (point s : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  SwitchPre env t point s regs m ∧ ProofSafe env m (regs .x2) (regs .x14) ∧
    Apart (regs .x10) Layouts.ResultERingWeight.byteSize (proofAddr m (regs .x14)) Layouts.Proof.byteSize ∧
    Apart (regs .x11) Layouts.Vec.byteSize (regs .x14) Layouts.Transcript.byteSize

/-- **The contract of `ring_switch` with the proof safe**, function `i` of `p` with `need` bytes of stack. -/
def switchSpecR (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t point s, Holds env p i need (SwitchPreR env t point s) (SwitchPost env t point s) SwitchOut

end Rv64mc.Spec.Whir.RingSwitch
