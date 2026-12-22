module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2238s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2238n

/-!
# The radix-8 closure: a group's last lanes, the schedule from `c2238`

`c + e1`'s butterflies (`c2411`), `c + e0` zero. Each walk's leaves checked by one Boolean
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

/-- **The schedule from `c2238`**: `c + e1`'s butterflies (`c2411`), `c + e0` zero. -/
theorem c2238_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (tlCut 2238 s y2238 f2238) (PT y2238 f2238 [4] S a m0 s) g st) :
    Eventually (step1 Host.exe) (AfterT k S a m0 s [(2411, y2411, f2411, [])] g) st := by
  cases s with
  | true =>
    have hc := kT2238s
    rw [wT2238s, Option.getD_some] at hc
    exact tl_step hp h hS hA wT2238s hc
  | false =>
    have hc := kT2238n
    rw [wT2238n, Option.getD_some] at hc
    exact tl_step hp h hS hA wT2238n hc

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
