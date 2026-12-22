module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsSW
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsS0
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsS1
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsS2
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsS3
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsS4
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsS5
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsS6
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsS7
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsS8
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsS9
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsS10
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsS11
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsS12
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsS13
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsS14
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsS15

/-!
# The radix-8 closure: a group's last lanes, the loads with a source

The walks of the loads' cuts, `cW true` (`r ≥ 4`) and `cL true k` (after the `memcpy` of half-row `k`),
each leaf checked refuted or handled (`ldLive`, in `TailLoadsSW` and `TailLoadsS0` to `15`): the next half-row's
`memcpy` into `cL true k'`, or the schedule's inputs `c1982` (`c2937` after half-row `15`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

/-- **The first whole load** (`cW`, `r ≥ 4`). -/
theorem cW_walks (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 1464 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (cW true) (PW S a m0 true) g st) :
    Eventually (step1 Host.exe) (AfterL k S a m0 true 1 (c1982 true) g) st := by
  obtain ⟨-, -, -, -, h1, h2, h3, h4⟩ := sv_ld true
  have hc := kWs
  rw [wWs, Option.getD_some] at hc
  exact cW_step hp hmc hSm h hS hA wWs hc h1 h2 h3 h4

set_option maxHeartbeats 1000000 in
/-- **A load** (`cL true k`): the next half-row's `memcpy`, or the schedule's inputs. -/
theorem cL_walks (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 1464 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {kk : Nat} (hk : kk < 16) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) (cL true kk) (PL S a m0 true kk) g st) :
    Eventually (step1 Host.exe) (AfterL k S a m0 true (nxtL kk) (inC true kk) g) st := by
  obtain ⟨hev, hodd, hwh, hkey, -⟩ := sv_ld true
  match kk, hk with
  | 0, _ =>
    have hc := kL0s
    rw [wL0s, Option.getD_some] at hc
    exact cLe_step hp hmc hSm h hS (kk := 0) rfl (by decide) hA wL0s hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (by decide) (hev 0 (by decide) rfl) (hkey 0 (by decide))
  | 1, _ =>
    have hc := kL1s
    rw [wL1s, Option.getD_some] at hc
    exact cLo_step hp hmc hSm h hS (kk := 1) rfl (by decide) hA wL1s hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => by decide) (fun h => absurd h (by decide)) (hodd 1 (by decide) rfl) (fun _ => hwh 1 (by decide) rfl) (hkey 1 (by decide))
  | 2, _ =>
    have hc := kL2s
    rw [wL2s, Option.getD_some] at hc
    exact cLe_step hp hmc hSm h hS (kk := 2) rfl (by decide) hA wL2s hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (by decide) (hev 2 (by decide) rfl) (hkey 2 (by decide))
  | 3, _ =>
    have hc := kL3s
    rw [wL3s, Option.getD_some] at hc
    exact cLo_step hp hmc hSm h hS (kk := 3) rfl (by decide) hA wL3s hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => by decide) (fun h => absurd h (by decide)) (hodd 3 (by decide) rfl) (fun _ => hwh 3 (by decide) rfl) (hkey 3 (by decide))
  | 4, _ =>
    have hc := kL4s
    rw [wL4s, Option.getD_some] at hc
    exact cLe_step hp hmc hSm h hS (kk := 4) rfl (by decide) hA wL4s hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (by decide) (hev 4 (by decide) rfl) (hkey 4 (by decide))
  | 5, _ =>
    have hc := kL5s
    rw [wL5s, Option.getD_some] at hc
    exact cLo_step hp hmc hSm h hS (kk := 5) rfl (by decide) hA wL5s hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => by decide) (fun h => absurd h (by decide)) (hodd 5 (by decide) rfl) (fun _ => hwh 5 (by decide) rfl) (hkey 5 (by decide))
  | 6, _ =>
    have hc := kL6s
    rw [wL6s, Option.getD_some] at hc
    exact cLe_step hp hmc hSm h hS (kk := 6) rfl (by decide) hA wL6s hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (by decide) (hev 6 (by decide) rfl) (hkey 6 (by decide))
  | 7, _ =>
    have hc := kL7s
    rw [wL7s, Option.getD_some] at hc
    exact cLo_step hp hmc hSm h hS (kk := 7) rfl (by decide) hA wL7s hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => by decide) (fun h => absurd h (by decide)) (hodd 7 (by decide) rfl) (fun _ => hwh 7 (by decide) rfl) (hkey 7 (by decide))
  | 8, _ =>
    have hc := kL8s
    rw [wL8s, Option.getD_some] at hc
    exact cLe_step hp hmc hSm h hS (kk := 8) rfl (by decide) hA wL8s hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (by decide) (hev 8 (by decide) rfl) (hkey 8 (by decide))
  | 9, _ =>
    have hc := kL9s
    rw [wL9s, Option.getD_some] at hc
    exact cLo_step hp hmc hSm h hS (kk := 9) rfl (by decide) hA wL9s hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => by decide) (fun h => absurd h (by decide)) (hodd 9 (by decide) rfl) (fun _ => hwh 9 (by decide) rfl) (hkey 9 (by decide))
  | 10, _ =>
    have hc := kL10s
    rw [wL10s, Option.getD_some] at hc
    exact cLe_step hp hmc hSm h hS (kk := 10) rfl (by decide) hA wL10s hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (by decide) (hev 10 (by decide) rfl) (hkey 10 (by decide))
  | 11, _ =>
    have hc := kL11s
    rw [wL11s, Option.getD_some] at hc
    exact cLo_step hp hmc hSm h hS (kk := 11) rfl (by decide) hA wL11s hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => by decide) (fun h => absurd h (by decide)) (hodd 11 (by decide) rfl) (fun _ => hwh 11 (by decide) rfl) (hkey 11 (by decide))
  | 12, _ =>
    have hc := kL12s
    rw [wL12s, Option.getD_some] at hc
    exact cLe_step hp hmc hSm h hS (kk := 12) rfl (by decide) hA wL12s hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (by decide) (hev 12 (by decide) rfl) (hkey 12 (by decide))
  | 13, _ =>
    have hc := kL13s
    rw [wL13s, Option.getD_some] at hc
    exact cLo_step hp hmc hSm h hS (kk := 13) rfl (by decide) hA wL13s hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => by decide) (fun h => absurd h (by decide)) (hodd 13 (by decide) rfl) (fun _ => hwh 13 (by decide) rfl) (hkey 13 (by decide))
  | 14, _ =>
    have hc := kL14s
    rw [wL14s, Option.getD_some] at hc
    exact cLe_step hp hmc hSm h hS (kk := 14) rfl (by decide) hA wL14s hc
      (fun h => absurd h (by decide)) (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
      (by decide) (hev 14 (by decide) rfl) (hkey 14 (by decide))
  | 15, _ =>
    have hc := kL15s
    rw [wL15s, Option.getD_some] at hc
    exact cLo_step hp hmc hSm h hS (kk := 15) rfl (by decide) hA wL15s hc
      (fun h => absurd h (by decide)) (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
      (fun h => absurd h (by decide)) (fun _ => by decide) (hodd 15 (by decide) rfl) (fun h => absurd h (by decide)) (hkey 15 (by decide))
  | _ + 16, hk => omega

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
