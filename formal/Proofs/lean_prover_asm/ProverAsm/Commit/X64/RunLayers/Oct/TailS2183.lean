module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2183s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2183n

/-!
# The radix-8 closure: a group's last lanes, the schedule from `c2183`

The test of `a + d` (`c2200` with `c` nonzero, `c2349` with `c` zero). Each walk's leaves
checked by one Boolean (`tlLive`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

/-- **The schedule from `c2183`**: the tests of `a + d`, `c`, `c + e0` (`c2238` with `c + e0` zero,
else `c2360`). -/
theorem c2183_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (tlCut 2183 s y2183 f2183) (PT y2183 f2183 [] S a m0 s) g st) :
    Eventually (step1 Host.exe) (AfterT k S a m0 s [(2200, y2200, f2200, []), (2349, y2200, f2200, [3])] g) st := by
  cases s with
  | true =>
    have hc := kT2183s
    rw [wT2183s, Option.getD_some] at hc
    exact tl_step hp h hS hA wT2183s hc
  | false =>
    have hc := kT2183n
    rw [wT2183n, Option.getD_some] at hc
    exact tl_step hp h hS hA wT2183n hc

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
