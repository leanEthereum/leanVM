module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2360s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2360n

/-!
# The radix-8 closure: a group's last lanes, the schedule from `c2360`

`c + e0`'s and `c + e1`'s butterflies (`c2411`). Each walk's leaves checked by one Boolean
(`tlLive`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

/-- **The schedule from `c2360`**: `c + e0`'s and `c + e1`'s butterflies (`c2411`). -/
theorem c2360_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (tlCut 2360 s y2360 f2238) (PT y2360 f2238 [] S a m0 s) g st) :
    Eventually (step1 Host.exe) (AfterT k S a m0 s [(2411, y2411, f2411, [])] g) st := by
  cases s with
  | true =>
    have hc := kT2360s
    rw [wT2360s, Option.getD_some] at hc
    exact tl_step hp h hS hA wT2360s hc
  | false =>
    have hc := kT2360n
    rw [wT2360n, Option.getD_some] at hc
    exact tl_step hp h hS hA wT2360n hc

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
