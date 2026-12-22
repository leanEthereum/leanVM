module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2102s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2102n

/-!
# The radix-8 closure: a group's last lanes, the schedule from `c2102`

`a`'s butterflies (`c2183`). Each walk's leaves checked by one Boolean (`tlLive`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

/-- **The schedule from `c2102`**: `a`'s butterflies (`c2183`). -/
theorem c2102_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (tlCut 2102 s y2102 f2102) (PT y2102 f2102 [] S a m0 s) g st) :
    Eventually (step1 Host.exe) (AfterT k S a m0 s [(2183, y2183, f2183, [])] g) st := by
  cases s with
  | true =>
    have hc := kT2102s
    rw [wT2102s, Option.getD_some] at hc
    exact tl_step hp h hS hA wT2102s hc
  | false =>
    have hc := kT2102n
    rw [wT2102n, Option.getD_some] at hc
    exact tl_step hp h hS hA wT2102n hc

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
