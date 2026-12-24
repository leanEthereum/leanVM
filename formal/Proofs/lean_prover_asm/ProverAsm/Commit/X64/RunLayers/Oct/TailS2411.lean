module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2411s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2411n

/-!
# The radix-8 closure: a group's last lanes, the schedule from `c2411`

`c + e0 + e1`'s butterflies, then the outputs: `c2454`, or with `r ≥ 4` `c2454B`. Each walk's
leaves checked by one Boolean (`outLive`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

/-- **The schedule from `c2411`**: the outputs. -/
theorem c2411_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (tlCut 2411 s y2411 f2411) (PT y2411 f2411 [] S a m0 s) g st) :
    Eventually (step1 Host.exe) (AfterO k S a m0 s g) st := by
  cases s with
  | true =>
    have hc := kT2411s
    rw [wT2411s, Option.getD_some] at hc
    exact out_step hp h hS hA wT2411s hc
  | false =>
    have hc := kT2411n
    rw [wT2411n, Option.getD_some] at hc
    exact out_step hp h hS hA wT2411n hc

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
