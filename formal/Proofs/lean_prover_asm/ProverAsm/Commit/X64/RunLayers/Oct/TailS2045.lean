module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2045s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailS2045n

/-!
# The radix-8 closure: a group's last lanes, the schedule from `c2045`

The second half of `t0`'s butterflies (`c2102`). Each walk's leaves checked by one Boolean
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

/-- **The schedule from `c2045`**: the tests of `a + d`, `c`, `c + e0` (`c2238` with `c + e0` zero,
else `c2360`). -/
theorem c2045_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (tlCut 2045 s y2045 f2045) (PT y2045 f2045 [] S a m0 s) g st) :
    Eventually (step1 Host.exe) (AfterT k S a m0 s [(2102, y2102, f2102, [])] g) st := by
  cases s with
  | true =>
    have hc := kT2045s
    rw [wT2045s, Option.getD_some] at hc
    exact tl_step hp h hS hA wT2045s hc
  | false =>
    have hc := kT2045n
    rw [wT2045n, Option.getD_some] at hc
    exact tl_step hp h hS hA wT2045n hc

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
