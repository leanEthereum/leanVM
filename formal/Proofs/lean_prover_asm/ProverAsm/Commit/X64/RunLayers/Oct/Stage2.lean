module

public import ProverAsm.Commit.X64.RunLayers.Oct.LaneKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.Cuts
public meta import ProverAsm.Commit.X64.RunLayers.Oct.LaneKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the second stage's last pairs and the third's first (`c776`, `c855`)
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk w776n := run code (jumpTable code) cuts (c776 false).i (c776 false).S
sym_walk w776s := run code (jumpTable code) cuts (c776 true).i (c776 true).S

theorem e776nm : edgeOkF 18 (laneσ y855 f855 w776n.S0) (c776 false) (c855 false) 14 w776n.S0
    [(4, 0, 1384)] = true := by decide +kernel
theorem c776nm : ((c776 false).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y855 f855 w776n.S0) [] (c776 false) (c855 false)) = true := by decide +kernel
theorem l776nm : (laneL y855 f855).all (entryOk 200 radix8Schedule 8 (laneL y776 f776) (ghS 200)
    (laneσ y855 f855 w776n.S0) twS (fz 2 true)) = true := by decide +kernel
theorem e776nk : edgeOkF 18 (laneσ y855 f855 w776n.S1) (c776 false) (c855 false) 14 w776n.S1
    [(4, 0, 1384)] = true := by decide +kernel
theorem c776nk : ((c776 false).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y855 f855 w776n.S1) [] (c776 false) (c855 false)) = true := by decide +kernel
theorem l776nk : (laneL y855 f855).all (entryOk 200 radix8Schedule 8 (laneL y776 f776) (ghS 200)
    (laneσ y855 f855 w776n.S1) twS (fz 2 false)) = true := by decide +kernel
theorem e776sm : edgeOkF 18 (laneσ y855 f855 w776s.S0) (c776 true) (c855 true) 14 w776s.S0
    [(4, 0, 1384)] = true := by decide +kernel
theorem c776sm : ((c776 true).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y855 f855 w776s.S0) [] (c776 true) (c855 true)) = true := by decide +kernel
theorem l776sm : (laneL y855 f855).all (entryOk 200 radix8Schedule 8 (laneL y776 f776) (ghS 200)
    (laneσ y855 f855 w776s.S0) twS (fz 2 true)) = true := by decide +kernel
theorem e776sk : edgeOkF 18 (laneσ y855 f855 w776s.S1) (c776 true) (c855 true) 14 w776s.S1
    [(4, 0, 1384)] = true := by decide +kernel
theorem c776sk : ((c776 true).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y855 f855 w776s.S1) [] (c776 true) (c855 true)) = true := by decide +kernel
theorem l776sk : (laneL y855 f855).all (entryOk 200 radix8Schedule 8 (laneL y776 f776) (ghS 200)
    (laneσ y855 f855 w776s.S1) twS (fz 2 false)) = true := by decide +kernel

sym_walk w855n := run code (jumpTable code) cuts (c855 false).i (c855 false).S
sym_walk w855s := run code (jumpTable code) cuts (c855 true).i (c855 true).S

theorem e855nk : edgeOkF 18 (laneσ y900 f900 w855n.S0) (c855 false) (c900 false) 14 w855n.S0
    [(4, 0, 1384)] = true := by decide +kernel
theorem c855nk : ((c855 false).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y900 f900 w855n.S0) [] (c855 false) (c900 false)) = true := by decide +kernel
theorem l855nk : (laneL y900 f900).all (entryOk 200 radix8Schedule 8 (laneL y855 f855) (ghS 200)
    (laneσ y900 f900 w855n.S0) twS (fz 3 false)) = true := by decide +kernel
theorem e855nm : edgeOkF 18 (laneσ y900 f900 w855n.S1) (c855 false) (c900 false) 14 w855n.S1
    [(4, 0, 1384)] = true := by decide +kernel
theorem c855nm : ((c855 false).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y900 f900 w855n.S1) [] (c855 false) (c900 false)) = true := by decide +kernel
theorem l855nm : (laneL y900 f900).all (entryOk 200 radix8Schedule 8 (laneL y855 f855) (ghS 200)
    (laneσ y900 f900 w855n.S1) twS (fz 3 true)) = true := by decide +kernel
theorem e855sk : edgeOkF 18 (laneσ y900 f900 w855s.S0) (c855 true) (c900 true) 14 w855s.S0
    [(4, 0, 1384)] = true := by decide +kernel
theorem c855sk : ((c855 true).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y900 f900 w855s.S0) [] (c855 true) (c900 true)) = true := by decide +kernel
theorem l855sk : (laneL y900 f900).all (entryOk 200 radix8Schedule 8 (laneL y855 f855) (ghS 200)
    (laneσ y900 f900 w855s.S0) twS (fz 3 false)) = true := by decide +kernel
theorem e855sm : edgeOkF 18 (laneσ y900 f900 w855s.S1) (c855 true) (c900 true) 14 w855s.S1
    [(4, 0, 1384)] = true := by decide +kernel
theorem c855sm : ((c855 true).dirty ++ [(4, 0, 1384)]).all
    (covered (laneσ y900 f900 w855s.S1) [] (c855 true) (c900 true)) = true := by decide +kernel
theorem l855sm : (laneL y900 f900).all (entryOk 200 radix8Schedule 8 (laneL y855 f855) (ghS 200)
    (laneσ y900 f900 w855s.S1) twS (fz 3 true)) = true := by decide +kernel

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

set_option maxHeartbeats 1000000 in
/-- **The second stage's pairs `(4, 6)`, `(5, 7)`, by `a + d` (twiddle `2`), multiplied or skipped.** -/
theorem c776_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c776 s) (PSt y776 f776 [] S a m0 s) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (c855 s)
      (PSt y855 f855 [] S a m0 s) g' st' ∧ μLane 7 a g' < μLane 6 a g) st := by
  have hP := hA.p.1
  cases s with
  | false =>
    exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w776n ⟨trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, ⟨c, _⟩, hpc⟩ => .done _ (st_leaf (YA := y776) (FA := f776)
        (YB := y855) (FB := f855) (zB := []) (kA := 6) (kB := 7) (Sy := w776n.S0) (A := c776 false)
        (B := c855 false) h hS hA rfl hm hpc e776nm c776nm hz_mul l776nm
        (fun _ h => nomatch h) rfl rfl rfl rfl rfl (by decide) (by decide)),
      fun st' ⟨hm, ⟨c, _⟩, hpc⟩ => .done _ (st_leaf (YA := y776) (FA := f776)
        (YB := y855) (FB := f855) (zB := []) (kA := 6) (kB := 7) (Sy := w776n.S1) (A := c776 false)
        (B := c855 false) h hS hA rfl hm hpc e776nk c776nk
        (hz_of h hP (E := (c776 false).envAt k g st.data) (k0 := 2) rfl (by decide) (xor_zero' c)) l776nk
        (fun _ h => nomatch h) rfl rfl rfl rfl rfl (by decide) (by decide)), trivial⟩
  | true =>
    exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w776s ⟨trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, ⟨c, _⟩, hpc⟩ => .done _ (st_leaf (YA := y776) (FA := f776)
        (YB := y855) (FB := f855) (zB := []) (kA := 6) (kB := 7) (Sy := w776s.S0) (A := c776 true)
        (B := c855 true) h hS hA rfl hm hpc e776sm c776sm hz_mul l776sm
        (fun _ h => nomatch h) rfl rfl rfl rfl rfl (by decide) (by decide)),
      fun st' ⟨hm, ⟨c, _⟩, hpc⟩ => .done _ (st_leaf (YA := y776) (FA := f776)
        (YB := y855) (FB := f855) (zB := []) (kA := 6) (kB := 7) (Sy := w776s.S1) (A := c776 true)
        (B := c855 true) h hS hA rfl hm hpc e776sk c776sk
        (hz_of h hP (E := (c776 true).envAt k g st.data) (k0 := 2) rfl (by decide) (xor_zero' c)) l776sk
        (fun _ h => nomatch h) rfl rfl rfl rfl rfl (by decide) (by decide)), trivial⟩

set_option maxHeartbeats 1000000 in
/-- **The third stage's pair `(0, 1)`, by `c` (twiddle `3`), multiplied or skipped.** -/
theorem c855_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c855 s) (PSt y855 f855 [] S a m0 s) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (c900 s)
      (PSt y900 f900 [] S a m0 s) g' st' ∧ μLane 8 a g' < μLane 7 a g) st := by
  have hP := hA.p.1
  cases s with
  | false =>
    exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w855n ⟨trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, ⟨c, _⟩, hpc⟩ => .done _ (st_leaf (YA := y855) (FA := f855)
        (YB := y900) (FB := f900) (zB := []) (kA := 7) (kB := 8) (Sy := w855n.S0) (A := c855 false)
        (B := c900 false) h hS hA rfl hm hpc e855nk c855nk
        (hz_of h hP (E := (c855 false).envAt k g st.data) (k0 := 3) rfl (by decide) ((and_zero _ c).mpr rfl)) l855nk
        (fun _ h => nomatch h) rfl rfl rfl rfl rfl (by decide) (by decide)),
      fun st' ⟨hm, ⟨c, _⟩, hpc⟩ => .done _ (st_leaf (YA := y855) (FA := f855)
        (YB := y900) (FB := f900) (zB := []) (kA := 7) (kB := 8) (Sy := w855n.S1) (A := c855 false)
        (B := c900 false) h hS hA rfl hm hpc e855nm c855nm hz_mul l855nm
        (fun _ h => nomatch h) rfl rfl rfl rfl rfl (by decide) (by decide)), trivial⟩
  | true =>
    exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w855s ⟨trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, ⟨c, _⟩, hpc⟩ => .done _ (st_leaf (YA := y855) (FA := f855)
        (YB := y900) (FB := f900) (zB := []) (kA := 7) (kB := 8) (Sy := w855s.S0) (A := c855 true)
        (B := c900 true) h hS hA rfl hm hpc e855sk c855sk
        (hz_of h hP (E := (c855 true).envAt k g st.data) (k0 := 3) rfl (by decide) ((and_zero _ c).mpr rfl)) l855sk
        (fun _ h => nomatch h) rfl rfl rfl rfl rfl (by decide) (by decide)),
      fun st' ⟨hm, ⟨c, _⟩, hpc⟩ => .done _ (st_leaf (YA := y855) (FA := f855)
        (YB := y900) (FB := f900) (zB := []) (kA := 7) (kB := 8) (Sy := w855s.S1) (A := c855 true)
        (B := c900 true) h hS hA rfl hm hpc e855sm c855sm hz_mul l855sm
        (fun _ h => nomatch h) rfl rfl rfl rfl rfl (by decide) (by decide)), trivial⟩

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
