module

public import X86.Pilot.ExecScalarsJumpStep2
public import X86.Pilot.ExecScalarsJumpStep6

/-!
# `cpu::execute::execute_scalars`: the `JUMP` arm

`jumpOk`: the arm from its steps: three reads (each word in `K`, the reads' growth bound from the model's bound,
`ufit_of`), the bumps, then the next instruction or both `log_below`s.
-/

namespace X86.Pilot.ExecScalarsJumpOk

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsRead X86.Pilot.ExecScalarsJumpDefs
open X86.Pilot.ExecScalarsJumpStep1 X86.Pilot.ExecScalarsJumpStep2 X86.Pilot.ExecScalarsJumpStep4
open X86.Pilot.ExecScalarsJumpStep5 X86.Pilot.ExecScalarsJumpStep6
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

/-- **The `JUMP` arm**, from the callees' contracts and the model's law that a log is below its bound. -/
theorem jumpOk {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hrd : ReadSpec) (hbump : BumpSpec)
    (hlog : LogSpec GR) (hlaw : LogLaw S) : JumpOk GR k := by
  intro m s r st ⟨a, b, c, hop⟩ hA hok
  rw [hop] at hok
  obtain ⟨ha, hb, hc, hu1, hu2, hu3, hk1, hk2, hk3, h0, h1⟩ := jump_ok hok
  exact (j1 GR hp hrd hop hA ha hb hc (ufit_of hA.dec.1 hu1)).bind fun _ e1 =>
    (j2 GR hp hrd e1 hk1 (ufit_of e1.dec.1 hu2)).bind fun _ e2 =>
      (j3 GR hp hrd e2 hk2 (ufit_of e2.dec.1 hu3)).bind fun _ e3 =>
        (j4 GR hp hbump e3 hk3).bind fun _ e4 => j5 GR hp hlog hlaw e4 h0 fun hne => by
          obtain ⟨npc, g1, nfp, g2, hl1, hl2, rfl⟩ := h1 hne
          exact ⟨npc, g1, hl1, fun _ e5 => (j6 GR hp hlog hlaw e5 hl2).bind fun _ e6 => j7 GR hp e6⟩

end

end X86.Pilot.ExecScalarsJumpOk
