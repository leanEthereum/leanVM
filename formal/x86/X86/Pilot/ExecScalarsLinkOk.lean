module

public import X86.Pilot.ExecScalarsLinkStepH

/-!
# `cpu::execute::execute_scalars`: `Mem::link`, inlined (`DerefLinkOk`)

`turn`: one turn of the link's loop, from its head (`LT`) through `Mem::at`, the state byte, `get_or_insert`, the new
chain, the edge and the chain's head or last edge, to the next turn's head or out. `derefLinkOk`: `l0`, turn 0,
turn 1, from the callees' contracts in the model's terms (`AtSpec`, `GoiSpec`, `GrowPSpec`).
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsDerefDefs X86.Pilot.ExecScalarsDerefM
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost] {S : Sem} (GR : GRep S)

/-- **One turn** of the link. -/
theorem turn {k : Nat} (hp : Placed code k) (hat : AtSpec) (hgoi : GoiSpec) (hgrow : GrowPSpec) {m : MachineData}
    {s : StW S.G} {a1 a2 a3 : Nat} {mw0 : MemW} {g : S.G} {j : Nat} {st : MachineState}
    (hX : LT GR k m s a1 a2 a3 mw0 g j st) {Q : MachineState → Prop}
    (hT : j = 0 → ∀ st', LT GR k m s a1 a2 a3 mw0 g 1 st' → Eventually stepX Q st')
    (hO : j = 1 → ∀ st', DQ GR k m s a1 a2 a3 (mw0.link a2 a3) g st' → Eventually stepX Q st') :
    Eventually stepX Q st := by
  have rest : ∀ st', LE GR k m s a1 a2 a3 mw0 g j st' → Eventually stepX Q st' := fun _ hE =>
    (le GR hp hgrow hE).bind fun _ hF =>
      lf GR hp hF (fun _ hG => lg GR hp hG hT hO) (fun _ hH => lh GR hp hH hT hO)
  exact (lt GR hp hat hX).bind fun _ hA => (la GR hp hA).bind fun _ hB => (lb GR hp hgoi hB).bind fun _ hC =>
    lc GR hp hgrow hC (fun _ hD => (ld GR hp hD).bind fun _ hE => rest _ hE) rest

/-- **`Mem::link(a2, a3)`, inlined**, from the callees' contracts in the model's terms. -/
theorem derefLinkOk {k : Nat} (hp : Placed code k) (hat : AtSpec) (hgoi : GoiSpec) (hgrow : GrowPSpec) :
    DerefLinkOk GR k := fun _ _ _ _ _ _ _ _ hML h1 h2 =>
  (l0 GR hp hML ⟨Nat.zero_le 1, h1, h2⟩).bind fun _ hT0 =>
    turn GR hp hat hgoi hgrow hT0 (fun _ _ hT1 => turn GR hp hat hgoi hgrow hT1 (fun h => absurd h (by decide))
      fun _ _ hQ => .done _ hQ) fun h => absurd h (by decide)

end

end X86.Pilot.ExecScalarsLink
