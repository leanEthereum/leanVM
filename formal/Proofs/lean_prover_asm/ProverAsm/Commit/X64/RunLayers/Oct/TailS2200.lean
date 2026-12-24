module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2200s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2200n

/-!
# The radix-8 closure: a group's last lanes, the schedule from `c2200`

`c`'s butterflies, then the test of `c + e0` (`c2238` with `c + e0` zero, else `c2360`). Each walk's leaves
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

/-- **The schedule from `c2200`**: the tests of `a + d`, `c`, `c + e0` (`c2238` with `c + e0` zero,
else `c2360`). -/
theorem c2200_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (tlCut 2200 s y2200 f2200) (PT y2200 f2200 [] S a m0 s) g st) :
    Eventually (step1 Host.exe) (AfterT k S a m0 s [(2238, y2238, f2238, [4]), (2360, y2360, f2238, [])] g) st := by
  cases s with
  | true =>
    have hc := kT2200s
    rw [wT2200s, Option.getD_some] at hc
    exact tl_step hp h hS hA wT2200s hc
  | false =>
    have hc := kT2200n
    rw [wT2200n, Option.getD_some] at hc
    exact tl_step hp h hS hA wT2200n hc

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
