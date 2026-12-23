module

public import ProverAsm.Commit.X64.RunLayers.Oct.LaneKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.Cuts
public meta import ProverAsm.Commit.X64.RunLayers.Oct.LaneKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the third stage's last pair (`c977`)
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk w977n := run code (jumpTable code) cuts (c977 false).i (c977 false).S
sym_walk w977s := run code (jumpTable code) cuts (c977 true).i (c977 true).S

theorem e977nm : edgeOkF 18 (laneσ y458 f458 w977n.S0) (c977 false) (c458 false) 14 w977n.S0
    [(4, 0, 1384)] = true := by decide +kernel
theorem c977nm : ((c977 false).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y458 f458 w977n.S0) [] (c977 false) (c458 false)) = true := by decide +kernel
theorem l977nm : (laneL y458 f458).all (entryOk 200 radix8Schedule 8 (laneL y977 f977) (ghS 200)
    (laneσ y458 f458 w977n.S0) twS (fz 6 true)) = true := by decide +kernel
theorem e977nk : edgeOkF 18 (laneσ y458 f458 w977n.S1) (c977 false) (c458 false) 14 w977n.S1
    [(4, 0, 1384)] = true := by decide +kernel
theorem c977nk : ((c977 false).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y458 f458 w977n.S1) [] (c977 false) (c458 false)) = true := by decide +kernel
theorem l977nk : (laneL y458 f458).all (entryOk 200 radix8Schedule 8 (laneL y977 f977) (ghS 200)
    (laneσ y458 f458 w977n.S1) twS (fz 6 false)) = true := by decide +kernel
theorem e977sm : edgeOkF 18 (laneσ y458 f458 w977s.S0) (c977 true) (c458 true) 14 w977s.S0
    [(4, 0, 1384)] = true := by decide +kernel
theorem c977sm : ((c977 true).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y458 f458 w977s.S0) [] (c977 true) (c458 true)) = true := by decide +kernel
theorem l977sm : (laneL y458 f458).all (entryOk 200 radix8Schedule 8 (laneL y977 f977) (ghS 200)
    (laneσ y458 f458 w977s.S0) twS (fz 6 true)) = true := by decide +kernel
theorem e977sk : edgeOkF 18 (laneσ y458 f458 w977s.S1) (c977 true) (c458 true) 14 w977s.S1
    [(4, 0, 1384)] = true := by decide +kernel
theorem c977sk : ((c977 true).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y458 f458 w977s.S1) [] (c977 true) (c458 true)) = true := by decide +kernel
theorem l977sk : (laneL y458 f458).all (entryOk 200 radix8Schedule 8 (laneL y977 f977) (ghS 200)
    (laneσ y458 f458 w977s.S1) twS (fz 6 false)) = true := by decide +kernel

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

set_option maxHeartbeats 1000000 in
/-- **The third stage's pair `(6, 7)`, by `c + e0 + e1` (twiddle `6`), multiplied or skipped.** -/
theorem c977_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c977 s) (PSt y977 f977 [] S a m0 s) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (c458 s)
      (PSt y458 f458 [] S a m0 s) g' st' ∧ μLane 11 a g' < μLane 10 a g) st := by
  have hP := hA.p.1
  cases s with
  | false =>
    exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w977n ⟨trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, ⟨c, _⟩, hpc⟩ => .done _ (st_leaf (YA := y977) (FA := f977)
        (YB := y458) (FB := f458) (zB := []) (kA := 10) (kB := 11) (Sy := w977n.S0) (A := c977 false)
        (B := c458 false) h hS hA rfl hm hpc e977nm c977nm hz_mul l977nm
        (fun _ h => nomatch h) rfl rfl rfl rfl rfl (by decide) (by decide)),
      fun st' ⟨hm, ⟨c, _⟩, hpc⟩ => .done _ (st_leaf (YA := y977) (FA := f977)
        (YB := y458) (FB := f458) (zB := []) (kA := 10) (kB := 11) (Sy := w977n.S1) (A := c977 false)
        (B := c458 false) h hS hA rfl hm hpc e977nk c977nk
        (hz_of h hP (E := (c977 false).envAt k g st.data) (k0 := 6) rfl (by decide) (xor_zero' c)) l977nk
        (fun _ h => nomatch h) rfl rfl rfl rfl rfl (by decide) (by decide)), trivial⟩
  | true =>
    exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w977s ⟨trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, ⟨c, _⟩, hpc⟩ => .done _ (st_leaf (YA := y977) (FA := f977)
        (YB := y458) (FB := f458) (zB := []) (kA := 10) (kB := 11) (Sy := w977s.S0) (A := c977 true)
        (B := c458 true) h hS hA rfl hm hpc e977sm c977sm hz_mul l977sm
        (fun _ h => nomatch h) rfl rfl rfl rfl rfl (by decide) (by decide)),
      fun st' ⟨hm, ⟨c, _⟩, hpc⟩ => .done _ (st_leaf (YA := y977) (FA := f977)
        (YB := y458) (FB := f458) (zB := []) (kA := 10) (kB := 11) (Sy := w977s.S1) (A := c977 true)
        (B := c458 true) h hS hA rfl hm hpc e977sk c977sk
        (hz_of h hP (E := (c977 true).envAt k g st.data) (k0 := 6) rfl (by decide) (xor_zero' c)) l977sk
        (fun _ h => nomatch h) rfl rfl rfl rfl rfl (by decide) (by decide)), trivial⟩

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
