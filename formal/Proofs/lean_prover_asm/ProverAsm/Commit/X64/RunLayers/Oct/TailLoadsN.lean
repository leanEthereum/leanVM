module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsNW
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsN0
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsN1
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsN2
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsN3
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsN4
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsN5
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsN6
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsN7
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsN8
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsN9
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsN10
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsN11
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsN12
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsN13
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsN14
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsN15

/-!
# The radix-8 closure: a group's last lanes, the loads without a source

The walks of the loads' cuts, `cW false` (`r ≥ 4`) and `cL false k` (after the `memcpy` of half-row `k`),
each leaf checked refuted or handled (`ldLive`, in `TailLoadsNW` and `TailLoadsN0` to `15`): the next half-row's
`memcpy` into `cL false k'`, or the schedule's inputs `c1982` (`c2937` after half-row `15`).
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
theorem cW_walkn (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 1464 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (cW false) (PW S a m0 false) g st) :
    Eventually (step1 Host.exe) (AfterL k S a m0 false 1 (c1982 false) g) st := by
  obtain ⟨-, -, -, -, h1, h2, h3, h4⟩ := sv_ld false
  have hc := kWn
  rw [wWn, Option.getD_some] at hc
  exact cW_step hp hmc hSm h hS hA wWn hc h1 h2 h3 h4

set_option maxHeartbeats 1000000 in
/-- **A load** (`cL false k`): the next half-row's `memcpy`, or the schedule's inputs. -/
theorem cL_walkn (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 1464 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {kk : Nat} (hk : kk < 16) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) (cL false kk) (PL S a m0 false kk) g st) :
    Eventually (step1 Host.exe) (AfterL k S a m0 false (nxtL kk) (inC false kk) g) st := by
  obtain ⟨hev, hodd, hwh, hkey, -⟩ := sv_ld false
  match kk, hk with
  | 0, _ =>
    have hc := kL0n
    rw [wL0n, Option.getD_some] at hc
    exact cLe_step hp hmc hSm h hS (kk := 0) rfl (by decide) hA wL0n hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (by decide) (hev 0 (by decide) rfl) (hkey 0 (by decide))
  | 1, _ =>
    have hc := kL1n
    rw [wL1n, Option.getD_some] at hc
    exact cLo_step hp hmc hSm h hS (kk := 1) rfl (by decide) hA wL1n hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => by decide) (fun h => absurd h (by decide)) (hodd 1 (by decide) rfl) (fun _ => hwh 1 (by decide) rfl) (hkey 1 (by decide))
  | 2, _ =>
    have hc := kL2n
    rw [wL2n, Option.getD_some] at hc
    exact cLe_step hp hmc hSm h hS (kk := 2) rfl (by decide) hA wL2n hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (by decide) (hev 2 (by decide) rfl) (hkey 2 (by decide))
  | 3, _ =>
    have hc := kL3n
    rw [wL3n, Option.getD_some] at hc
    exact cLo_step hp hmc hSm h hS (kk := 3) rfl (by decide) hA wL3n hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => by decide) (fun h => absurd h (by decide)) (hodd 3 (by decide) rfl) (fun _ => hwh 3 (by decide) rfl) (hkey 3 (by decide))
  | 4, _ =>
    have hc := kL4n
    rw [wL4n, Option.getD_some] at hc
    exact cLe_step hp hmc hSm h hS (kk := 4) rfl (by decide) hA wL4n hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (by decide) (hev 4 (by decide) rfl) (hkey 4 (by decide))
  | 5, _ =>
    have hc := kL5n
    rw [wL5n, Option.getD_some] at hc
    exact cLo_step hp hmc hSm h hS (kk := 5) rfl (by decide) hA wL5n hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => by decide) (fun h => absurd h (by decide)) (hodd 5 (by decide) rfl) (fun _ => hwh 5 (by decide) rfl) (hkey 5 (by decide))
  | 6, _ =>
    have hc := kL6n
    rw [wL6n, Option.getD_some] at hc
    exact cLe_step hp hmc hSm h hS (kk := 6) rfl (by decide) hA wL6n hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (by decide) (hev 6 (by decide) rfl) (hkey 6 (by decide))
  | 7, _ =>
    have hc := kL7n
    rw [wL7n, Option.getD_some] at hc
    exact cLo_step hp hmc hSm h hS (kk := 7) rfl (by decide) hA wL7n hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => by decide) (fun h => absurd h (by decide)) (hodd 7 (by decide) rfl) (fun _ => hwh 7 (by decide) rfl) (hkey 7 (by decide))
  | 8, _ =>
    have hc := kL8n
    rw [wL8n, Option.getD_some] at hc
    exact cLe_step hp hmc hSm h hS (kk := 8) rfl (by decide) hA wL8n hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (by decide) (hev 8 (by decide) rfl) (hkey 8 (by decide))
  | 9, _ =>
    have hc := kL9n
    rw [wL9n, Option.getD_some] at hc
    exact cLo_step hp hmc hSm h hS (kk := 9) rfl (by decide) hA wL9n hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => by decide) (fun h => absurd h (by decide)) (hodd 9 (by decide) rfl) (fun _ => hwh 9 (by decide) rfl) (hkey 9 (by decide))
  | 10, _ =>
    have hc := kL10n
    rw [wL10n, Option.getD_some] at hc
    exact cLe_step hp hmc hSm h hS (kk := 10) rfl (by decide) hA wL10n hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (by decide) (hev 10 (by decide) rfl) (hkey 10 (by decide))
  | 11, _ =>
    have hc := kL11n
    rw [wL11n, Option.getD_some] at hc
    exact cLo_step hp hmc hSm h hS (kk := 11) rfl (by decide) hA wL11n hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => by decide) (fun h => absurd h (by decide)) (hodd 11 (by decide) rfl) (fun _ => hwh 11 (by decide) rfl) (hkey 11 (by decide))
  | 12, _ =>
    have hc := kL12n
    rw [wL12n, Option.getD_some] at hc
    exact cLe_step hp hmc hSm h hS (kk := 12) rfl (by decide) hA wL12n hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (by decide) (hev 12 (by decide) rfl) (hkey 12 (by decide))
  | 13, _ =>
    have hc := kL13n
    rw [wL13n, Option.getD_some] at hc
    exact cLo_step hp hmc hSm h hS (kk := 13) rfl (by decide) hA wL13n hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => by decide) (fun h => absurd h (by decide)) (hodd 13 (by decide) rfl) (fun _ => hwh 13 (by decide) rfl) (hkey 13 (by decide))
  | 14, _ =>
    have hc := kL14n
    rw [wL14n, Option.getD_some] at hc
    exact cLe_step hp hmc hSm h hS (kk := 14) rfl (by decide) hA wL14n hc
      (fun h => absurd h (by decide)) (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
      (by decide) (hev 14 (by decide) rfl) (hkey 14 (by decide))
  | 15, _ =>
    have hc := kL15n
    rw [wL15n, Option.getD_some] at hc
    exact cLo_step hp hmc hSm h hS (kk := 15) rfl (by decide) hA wL15n hc
      (fun h => absurd h (by decide)) (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
      (fun h => absurd h (by decide)) (fun _ => by decide) (hodd 15 (by decide) rfl) (fun h => absurd h (by decide)) (hkey 15 (by decide))
  | _ + 16, hk => omega

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
