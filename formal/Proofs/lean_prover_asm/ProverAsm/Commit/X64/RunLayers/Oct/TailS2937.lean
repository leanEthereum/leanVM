module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2937s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2937n

/-!
# The radix-8 closure: a group's last lanes, the schedule from `c2937`

The schedule's inputs after half-row `15`'s `memcpy`, on to `c2102`. Each walk's leaves checked by
one Boolean (`tlLive`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

/-- **The schedule from `c2937`**: the schedule's inputs after half-row `15`'s `memcpy`, on to
`c2102`. -/
theorem c2937_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (tlCut 2937 s yIn (halfF 15)) (PT yIn (halfF 15) [] S a m0 s) g st) :
    Eventually (step1 Host.exe) (AfterT k S a m0 s [(2045, y2045, f2045, []), (2102, y2102, f2102, [])] g) st := by
  cases s with
  | true =>
    have hc := kT2937s
    rw [wT2937s, Option.getD_some] at hc
    exact tl_step hp h hS hA wT2937s hc
  | false =>
    have hc := kT2937n
    rw [wT2937n, Option.getD_some] at hc
    exact tl_step hp h hS hA wT2937n hc

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
