/-
  Rv64mc.Proof.WalkC.S8Defs

  The join at label 661 (pc 1322) that `walk`'s combined parts `S7D` (producing) and `S8` (consuming) share.

  `Defs.lean`'s `I661C` does not give `extend_desugared`'s functional precondition (`ExtendDesugaredF.Fun`): `F661`'s
  column claims have their own existential count, unrelated to the iterator's end word, and nothing states their
  points' buffers apart from the stack claims' vector. `F661E` is `F661` with the count the iterator's (its end word
  at `sp + 0x2c8` the cursor at `slot` plus `48 n`) and each claim's point `Away` from the vector at `sclA`.

  ## Main definitions

  * `F661E`, `I661E`

  ## Main results

  * `i661C_of_E`
-/

import Rv64mc.Proof.WalkC.Defs

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkW (InvW Rest GhOk FrF F661 kOpen stackClaims slot sclA)
open Rv64mc.Proof.WalkB (I661B)
open Rv64mc.Spec.Whir.StackedOpening (ClaimsAt)

/-- **`F661` with the iterator's count and the points apart from the stack claims' vector**: the column claims `cl`
    are the `n` at the cursor (`slot`), the iterator's end word `sp + 0x2c8` is the cursor plus `48 n`, and each
    claim's point buffer is `Away` from the vector at `sclA`. -/
def F661E (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (top : Word) (M : MachineState) :
    Prop :=
  ∃ (g : WalkW.Gh) (q : Model.PlacementRust) (rw : Model.RingWeightRust) (rt : E) (cl : List ColumnClaim)
    (s : Model.SummaryRust) (tk : Model.TState),
    Rest env bc pi pf top M
      (kOpen g.root g.layout.stackLog g.rate.toNat (stackClaims g.layout q rw rt cl g.oodPoint g.oodValue) s) tk ∧
      GhOk bc g ∧ FrF env bc top M g ∧ ClaimsAt env M (vecPtr M (sclA top)) [(.placedRing q rw, rt)] ∧
      ∃ n : Word, WalkW.CCs env M (M.getMem (slot top)) n cl ∧
        M.getMem (top + 18446744073709551064#64) = M.getMem (slot top) + BitVec.ofNat 64 (48 * n.toNat) ∧
        ∀ k (hk : k < cl.length), Runtime.ExtendDesugaredT.Away M (sclA top)
          (vecPtr M (M.getMem (slot top) + BitVec.ofNat 64 (Layouts.ColumnClaim.byteSize * k) +
            BitVec.ofNat 64 Layouts.ColumnClaim.point)) (Layouts.E.byteSize * cl[k].point.length)

/-- **Step 1322**: `I661B` with `F661E`. -/
def I661E : InvW := fun bc pi pf env ret top regs m R M =>
  I661B env ret top regs m R M ∧ F661E env bc pi pf top M

/-- `F661E` gives `F661`. -/
theorem f661_of_E {env : Env} {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {top : Word}
    {M : MachineState} (h : F661E env bc pi pf top M) : F661 env bc pi pf top M := by
  obtain ⟨g, q, rw, rt, cl, s, tk, h1, h2, h3, h4, n, h5, -⟩ := h
  exact ⟨g, q, rw, rt, cl, s, tk, h1, h2, h3, h4, n, h5⟩

/-- `I661E` gives `I661C`. -/
theorem i661C_of_E {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {env : Env} {ret top : Word}
    {regs R : Reg → Word} {m M : MachineState} (h : I661E bc pi pf env ret top regs m R M) :
    I661C bc pi pf env ret top regs m R M :=
  ⟨h.1, f661_of_E h.2⟩

end Rv64mc.Proof.WalkC
