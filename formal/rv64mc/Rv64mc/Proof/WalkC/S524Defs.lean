/-
  Rv64mc.Proof.WalkC.S524Defs

  The join at label 524 (pc 1048) between `walk`'s combined parts `S5` (producing) and `S6E` (consuming).

  `S7` pushes the outputs' claim into the spare capacity `[q + 48 l, q + 48 c)` of the column claims' buffer
  (capacity `c` at `sp + 0x3c8`, pointer `q` at `sp + 0x3d0`, length `l` at `sp + 0x3d8`) when it has room, and then
  reads the claims and `FrF`'s ghosts. `I524C` states them at the state only. `F524E` is `F524` with the claims
  `CCsS` (kept by every memory `Keep5` to the state outside the spare capacity, as along `S5`'s loop) and `FrF` kept
  by every such memory. That the buffer is at or above the walk entry's `NEXT` and live is `I524X`'s (`H5`,
  `ClaimsV`).

  ## Main definitions

  * `F524E`, `I524E`

  ## Main results

  * `f524_of_E`, `i524C_of_E`
-/

import Rv64mc.Proof.WalkC.S5Defs

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkW (InvW Gh GhOk Rest FrF F524 kKec)
open Rv64mc.Proof.WalkB (I524X)
open Rv64mc.Spec.Bus (EvaluationsAt)

/-- **`F524` robust to the column claims' spare capacity**: the claims (capacity `sp + 0x3c8`, pointer `sp + 0x3d0`,
    length `sp + 0x3d8`) `CCsS`, and `FrF` kept by every memory `Keep5` to the state outside the spare capacity. -/
def F524E (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (top : Word) (M : MachineState) :
    Prop :=
  ∃ (g : Gh) (bus : Model.BusResultRust) (claims : List ColumnClaim) (evs : List (List E × List E))
    (tk : Model.TState),
    Rest env bc pi pf top M (kKec g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus claims evs) tk ∧
      GhOk bc g ∧
      CCsS env top M (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64))
        (M.getMem (top + 18446744073709551336#64)) claims ∧
      (∀ X, Keep5 env top M X
        ((M.getMem (top + 18446744073709551328#64)).toNat + 48 * (M.getMem (top + 18446744073709551336#64)).toNat)
        ((M.getMem (top + 18446744073709551328#64)).toNat + 48 * (M.getMem (top + 18446744073709551320#64)).toNat) →
        FrF env bc top X g) ∧
      SliceArgs (ArrayAt Layouts.VecEVecE.byteSize (EvaluationsAt env)) M (M.getMem (top + 18446744073709550400#64))
        (M.getMem (top + 18446744073709550392#64)) evs

/-- **Step 1048**: `I524X` with `F524E`. -/
def I524E : InvW := fun bc pi pf env ret top regs m R M => I524X env ret top regs m R M ∧ F524E env bc pi pf top M

/-- `F524E` gives `F524`. -/
theorem f524_of_E {env : Env} {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {top : Word}
    {M : MachineState} (h : F524E env bc pi pf top M) : F524 env bc pi pf top M := by
  obtain ⟨g, bus, claims, evs, tk, h1, h2, h3, h4, h5⟩ := h
  exact ⟨g, bus, claims, evs, tk, h1, h2, h4 M Keep5.refl, h3.self, h5⟩

/-- `I524E` gives `I524C`. -/
theorem i524C_of_E {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {env : Env} {ret top : Word}
    {regs R : Reg → Word} {m M : MachineState} (h : I524E bc pi pf env ret top regs m R M) :
    I524C bc pi pf env ret top regs m R M :=
  ⟨h.1, f524_of_E h.2⟩

end Rv64mc.Proof.WalkC
