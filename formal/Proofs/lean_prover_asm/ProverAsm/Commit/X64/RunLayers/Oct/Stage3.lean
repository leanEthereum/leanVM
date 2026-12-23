module

public import ProverAsm.Commit.X64.RunLayers.Oct.LaneKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.Cuts
public meta import ProverAsm.Commit.X64.RunLayers.Oct.LaneKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the third stage's pairs `(2, 3)` and `(4, 5)` (`c900`, `c940`)
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk w900n := run code (jumpTable code) cuts (c900 false).i (c900 false).S
sym_walk w900s := run code (jumpTable code) cuts (c900 true).i (c900 true).S

theorem e900nm : edgeOkF 18 (laneσ y940 f940 w900n.S0) (c900 false) (c940 false) 14 w900n.S0
    [(4, 0, 1384)] = true := by decide +kernel
theorem c900nm : ((c900 false).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y940 f940 w900n.S0) [] (c900 false) (c940 false)) = true := by decide +kernel
theorem l900nm : (laneL y940 f940).all (entryOk 200 radix8Schedule 8 (laneL y900 f900) (ghS 200)
    (laneσ y940 f940 w900n.S0) twS (fz 4 true)) = true := by decide +kernel
theorem e900nk : edgeOkF 18 (laneσ y940 f940 w900n.S1) (c900 false) (c940 false) 14 w900n.S1
    [(4, 0, 1384)] = true := by decide +kernel
theorem c900nk : ((c900 false).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y940 f940 w900n.S1) [] (c900 false) (c940 false)) = true := by decide +kernel
theorem l900nk : (laneL y940 f940).all (entryOk 200 radix8Schedule 8 (laneL y900 f900) (ghS 200)
    (laneσ y940 f940 w900n.S1) twS (fz 4 false)) = true := by decide +kernel
theorem e900sm : edgeOkF 18 (laneσ y940 f940 w900s.S0) (c900 true) (c940 true) 14 w900s.S0
    [(4, 0, 1384)] = true := by decide +kernel
theorem c900sm : ((c900 true).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y940 f940 w900s.S0) [] (c900 true) (c940 true)) = true := by decide +kernel
theorem l900sm : (laneL y940 f940).all (entryOk 200 radix8Schedule 8 (laneL y900 f900) (ghS 200)
    (laneσ y940 f940 w900s.S0) twS (fz 4 true)) = true := by decide +kernel
theorem e900sk : edgeOkF 18 (laneσ y940 f940 w900s.S1) (c900 true) (c940 true) 14 w900s.S1
    [(4, 0, 1384)] = true := by decide +kernel
theorem c900sk : ((c900 true).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y940 f940 w900s.S1) [] (c900 true) (c940 true)) = true := by decide +kernel
theorem l900sk : (laneL y940 f940).all (entryOk 200 radix8Schedule 8 (laneL y900 f900) (ghS 200)
    (laneσ y940 f940 w900s.S1) twS (fz 4 false)) = true := by decide +kernel

sym_walk w940n := run code (jumpTable code) cuts (c940 false).i (c940 false).S
sym_walk w940s := run code (jumpTable code) cuts (c940 true).i (c940 true).S

theorem e940nk : edgeOkF 18 (laneσ y977 f977 w940n.S0) (c940 false) (c977 false) 14 w940n.S0
    [(4, 0, 1384)] = true := by decide +kernel
theorem c940nk : ((c940 false).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y977 f977 w940n.S0) [] (c940 false) (c977 false)) = true := by decide +kernel
theorem l940nk : (laneL y977 f977).all (entryOk 200 radix8Schedule 8 (laneL y940 f940) (ghS 200)
    (laneσ y977 f977 w940n.S0) twS (fz 5 false)) = true := by decide +kernel
theorem e940nm : edgeOkF 18 (laneσ y977 f977 w940n.S1) (c940 false) (c977 false) 14 w940n.S1
    [(4, 0, 1384)] = true := by decide +kernel
theorem c940nm : ((c940 false).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y977 f977 w940n.S1) [] (c940 false) (c977 false)) = true := by decide +kernel
theorem l940nm : (laneL y977 f977).all (entryOk 200 radix8Schedule 8 (laneL y940 f940) (ghS 200)
    (laneσ y977 f977 w940n.S1) twS (fz 5 true)) = true := by decide +kernel
theorem e940sk : edgeOkF 18 (laneσ y977 f977 w940s.S0) (c940 true) (c977 true) 14 w940s.S0
    [(4, 0, 1384)] = true := by decide +kernel
theorem c940sk : ((c940 true).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y977 f977 w940s.S0) [] (c940 true) (c977 true)) = true := by decide +kernel
theorem l940sk : (laneL y977 f977).all (entryOk 200 radix8Schedule 8 (laneL y940 f940) (ghS 200)
    (laneσ y977 f977 w940s.S0) twS (fz 5 false)) = true := by decide +kernel
theorem e940sm : edgeOkF 18 (laneσ y977 f977 w940s.S1) (c940 true) (c977 true) 14 w940s.S1
    [(4, 0, 1384)] = true := by decide +kernel
theorem c940sm : ((c940 true).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y977 f977 w940s.S1) [] (c940 true) (c977 true)) = true := by decide +kernel
theorem l940sm : (laneL y977 f977).all (entryOk 200 radix8Schedule 8 (laneL y940 f940) (ghS 200)
    (laneσ y977 f977 w940s.S1) twS (fz 5 true)) = true := by decide +kernel

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

set_option maxHeartbeats 1000000 in
/-- **The third stage's pair `(2, 3)`, by `c + e0` (twiddle `4`), multiplied or skipped.** -/
theorem c900_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c900 s) (PSt y900 f900 [] S a m0 s) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (c940 s)
      (PSt y940 f940 [] S a m0 s) g' st' ∧ μLane 9 a g' < μLane 8 a g) st := by
  have hP := hA.p.1
  cases s with
  | false =>
    exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w900n ⟨trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, ⟨c, _⟩, hpc⟩ => .done _ (st_leaf (YA := y900) (FA := f900)
        (YB := y940) (FB := f940) (zB := []) (kA := 8) (kB := 9) (Sy := w900n.S0) (A := c900 false)
        (B := c940 false) h hS hA rfl hm hpc e900nm c900nm hz_mul l900nm
        (fun _ h => nomatch h) rfl rfl rfl rfl rfl (by decide) (by decide)),
      fun st' ⟨hm, ⟨c, _⟩, hpc⟩ => .done _ (st_leaf (YA := y900) (FA := f900)
        (YB := y940) (FB := f940) (zB := []) (kA := 8) (kB := 9) (Sy := w900n.S1) (A := c900 false)
        (B := c940 false) h hS hA rfl hm hpc e900nk c900nk
        (hz_of h hP (E := (c900 false).envAt k g st.data) (k0 := 4) rfl (by decide) (xor_zero' c)) l900nk
        (fun _ h => nomatch h) rfl rfl rfl rfl rfl (by decide) (by decide)), trivial⟩
  | true =>
    exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w900s ⟨trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, ⟨c, _⟩, hpc⟩ => .done _ (st_leaf (YA := y900) (FA := f900)
        (YB := y940) (FB := f940) (zB := []) (kA := 8) (kB := 9) (Sy := w900s.S0) (A := c900 true)
        (B := c940 true) h hS hA rfl hm hpc e900sm c900sm hz_mul l900sm
        (fun _ h => nomatch h) rfl rfl rfl rfl rfl (by decide) (by decide)),
      fun st' ⟨hm, ⟨c, _⟩, hpc⟩ => .done _ (st_leaf (YA := y900) (FA := f900)
        (YB := y940) (FB := f940) (zB := []) (kA := 8) (kB := 9) (Sy := w900s.S1) (A := c900 true)
        (B := c940 true) h hS hA rfl hm hpc e900sk c900sk
        (hz_of h hP (E := (c900 true).envAt k g st.data) (k0 := 4) rfl (by decide) (xor_zero' c)) l900sk
        (fun _ h => nomatch h) rfl rfl rfl rfl rfl (by decide) (by decide)), trivial⟩

set_option maxHeartbeats 1000000 in
/-- **The third stage's pair `(4, 5)`, by `c + e1` (twiddle `5`), multiplied or skipped.** -/
theorem c940_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c940 s) (PSt y940 f940 [] S a m0 s) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (c977 s)
      (PSt y977 f977 [] S a m0 s) g' st' ∧ μLane 10 a g' < μLane 9 a g) st := by
  have hP := hA.p.1
  cases s with
  | false =>
    exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w940n ⟨trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, ⟨c, _⟩, hpc⟩ => .done _ (st_leaf (YA := y940) (FA := f940)
        (YB := y977) (FB := f977) (zB := []) (kA := 9) (kB := 10) (Sy := w940n.S0) (A := c940 false)
        (B := c977 false) h hS hA rfl hm hpc e940nk c940nk
        (hz_of h hP (E := (c940 false).envAt k g st.data) (k0 := 5) rfl (by decide) (xor_zero c)) l940nk
        (fun _ h => nomatch h) rfl rfl rfl rfl rfl (by decide) (by decide)),
      fun st' ⟨hm, ⟨c, _⟩, hpc⟩ => .done _ (st_leaf (YA := y940) (FA := f940)
        (YB := y977) (FB := f977) (zB := []) (kA := 9) (kB := 10) (Sy := w940n.S1) (A := c940 false)
        (B := c977 false) h hS hA rfl hm hpc e940nm c940nm hz_mul l940nm
        (fun _ h => nomatch h) rfl rfl rfl rfl rfl (by decide) (by decide)), trivial⟩
  | true =>
    exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w940s ⟨trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, ⟨c, _⟩, hpc⟩ => .done _ (st_leaf (YA := y940) (FA := f940)
        (YB := y977) (FB := f977) (zB := []) (kA := 9) (kB := 10) (Sy := w940s.S0) (A := c940 true)
        (B := c977 true) h hS hA rfl hm hpc e940sk c940sk
        (hz_of h hP (E := (c940 true).envAt k g st.data) (k0 := 5) rfl (by decide) (xor_zero c)) l940sk
        (fun _ h => nomatch h) rfl rfl rfl rfl rfl (by decide) (by decide)),
      fun st' ⟨hm, ⟨c, _⟩, hpc⟩ => .done _ (st_leaf (YA := y940) (FA := f940)
        (YB := y977) (FB := f977) (zB := []) (kA := 9) (kB := 10) (Sy := w940s.S1) (A := c940 true)
        (B := c977 true) h hS hA rfl hm hpc e940sm c940sm hz_mul l940sm
        (fun _ h => nomatch h) rfl rfl rfl rfl rfl (by decide) (by decide)), trivial⟩

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
