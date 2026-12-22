module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt2454s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt2454Bs
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt0s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt1s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt2s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt3s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt4s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt5s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt6s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt7s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt8s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt9s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt10s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt11s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt12s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt13s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt14s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt15s
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt2454n
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt2454Bn
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt0n
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt1n
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt2n
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt3n
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt4n
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt5n
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt6n
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt7n
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt8n
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt9n
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt10n
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt11n
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt12n
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt13n
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt14n
public import ProverAsm.Commit.X64.RunLayers.Oct.TailSt15n

/-!
# The radix-8 closure: a group's last lanes, the stores' steps

`c2454_walk`, `c2454B_walk`, `cS_walk`: the stores' walks (`TailSt*`), each leaf by `stLive`: the
`memcpy` of the next output half-row into `cS s k'`, or the group's end `c287`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

/-- **The outputs with `r < 4`** (`c2454 s`): the first store's `memcpy`. -/
theorem c2454_walk (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 1464 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c2454 s) (POut false S a m0 s) g st) :
    Eventually (step1 Host.exe) (AfterS k S a m0 s 0 g) st := by
  cases s with
  | true =>
    have hc := kO2454s
    rw [wO2454s, Option.getD_some] at hc
    exact c2454n_step hp hmc hSm h hS hA wO2454s hc
  | false =>
    have hc := kO2454n
    rw [wO2454n, Option.getD_some] at hc
    exact c2454n_step hp hmc hSm h hS hA wO2454n hc

/-- **The outputs with `r ≥ 4`** (`c2454B s`): the first store's `memcpy`, or with `r = 4` the
group's end. -/
theorem c2454B_walk (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 1464 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c2454B s) (POut true S a m0 s) g st) :
    Eventually (step1 Host.exe) (AfterS k S a m0 s 1 g) st := by
  cases s with
  | true =>
    have hc := kOBs
    rw [wOBs, Option.getD_some] at hc
    exact c2454b_step hp hmc hSm h hS hA wOBs hc
  | false =>
    have hc := kOBn
    rw [wOBn, Option.getD_some] at hc
    exact c2454b_step hp hmc hSm h hS hA wOBn hc

/-- **A store** (`cS s k`): the next output half-row's `memcpy`, or the group's end. -/
theorem cS_walk (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 1464 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {kk : Nat} (hk : kk < 16) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) (cS s kk) (PStore S a m0 s kk) g st) :
    Eventually (step1 Host.exe) (AfterS k S a m0 s (kk + 2) g) st := by
  match s, kk, hk with
  | true, 0, _ =>
    have hc := kS0s
    rw [wS0s, Option.getD_some] at hc
    exact cSe_step hp hmc hSm h hS (kk := 0) rfl (by decide) hA wS0s hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => fun ht hE hcn hnc => len2_eval h ht hE hcn hnc)
  | true, 1, _ =>
    have hc := kS1s
    rw [wS1s, Option.getD_some] at hc
    exact cSo_step hp hmc hSm h hS (kk := 1) rfl (by decide) hA wS1s hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | true, 2, _ =>
    have hc := kS2s
    rw [wS2s, Option.getD_some] at hc
    exact cSe_step hp hmc hSm h hS (kk := 2) rfl (by decide) hA wS2s hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => fun ht hE hcn hnc => len2_eval h ht hE hcn hnc)
  | true, 3, _ =>
    have hc := kS3s
    rw [wS3s, Option.getD_some] at hc
    exact cSo_step hp hmc hSm h hS (kk := 3) rfl (by decide) hA wS3s hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | true, 4, _ =>
    have hc := kS4s
    rw [wS4s, Option.getD_some] at hc
    exact cSe_step hp hmc hSm h hS (kk := 4) rfl (by decide) hA wS4s hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => fun ht hE hcn hnc => len2_eval h ht hE hcn hnc)
  | true, 5, _ =>
    have hc := kS5s
    rw [wS5s, Option.getD_some] at hc
    exact cSo_step hp hmc hSm h hS (kk := 5) rfl (by decide) hA wS5s hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | true, 6, _ =>
    have hc := kS6s
    rw [wS6s, Option.getD_some] at hc
    exact cSe_step hp hmc hSm h hS (kk := 6) rfl (by decide) hA wS6s hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => fun ht hE hcn hnc => len2_eval h ht hE hcn hnc)
  | true, 7, _ =>
    have hc := kS7s
    rw [wS7s, Option.getD_some] at hc
    exact cSo_step hp hmc hSm h hS (kk := 7) rfl (by decide) hA wS7s hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | true, 8, _ =>
    have hc := kS8s
    rw [wS8s, Option.getD_some] at hc
    exact cSe_step hp hmc hSm h hS (kk := 8) rfl (by decide) hA wS8s hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => fun ht hE hcn hnc => len2_eval h ht hE hcn hnc)
  | true, 9, _ =>
    have hc := kS9s
    rw [wS9s, Option.getD_some] at hc
    exact cSo_step hp hmc hSm h hS (kk := 9) rfl (by decide) hA wS9s hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | true, 10, _ =>
    have hc := kS10s
    rw [wS10s, Option.getD_some] at hc
    exact cSe_step hp hmc hSm h hS (kk := 10) rfl (by decide) hA wS10s hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => fun ht hE hcn hnc => len2_eval h ht hE hcn hnc)
  | true, 11, _ =>
    have hc := kS11s
    rw [wS11s, Option.getD_some] at hc
    exact cSo_step hp hmc hSm h hS (kk := 11) rfl (by decide) hA wS11s hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | true, 12, _ =>
    have hc := kS12s
    rw [wS12s, Option.getD_some] at hc
    exact cSe_step hp hmc hSm h hS (kk := 12) rfl (by decide) hA wS12s hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => fun ht hE _ hnc => len4_eval ht hE hnc)
  | true, 13, _ =>
    have hc := kS13s
    rw [wS13s, Option.getD_some] at hc
    exact cSo_step hp hmc hSm h hS (kk := 13) rfl (by decide) hA wS13s hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | true, 14, _ =>
    have hc := kS14s
    rw [wS14s, Option.getD_some] at hc
    exact cSe_step hp hmc hSm h hS (kk := 14) rfl (by decide) hA wS14s hc (fun h => absurd h (by decide))
      (fun _ => rfl) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | true, 15, _ =>
    have hc := kS15s
    rw [wS15s, Option.getD_some] at hc
    exact cSo_step hp hmc hSm h hS (kk := 15) rfl (by decide) hA wS15s hc (fun h => absurd h (by decide))
      (fun _ => rfl) (fun h => absurd h (by decide)) (fun _ => rfl)
  | false, 0, _ =>
    have hc := kS0n
    rw [wS0n, Option.getD_some] at hc
    exact cSe_step hp hmc hSm h hS (kk := 0) rfl (by decide) hA wS0n hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => fun ht hE hcn hnc => len2_eval h ht hE hcn hnc)
  | false, 1, _ =>
    have hc := kS1n
    rw [wS1n, Option.getD_some] at hc
    exact cSo_step hp hmc hSm h hS (kk := 1) rfl (by decide) hA wS1n hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | false, 2, _ =>
    have hc := kS2n
    rw [wS2n, Option.getD_some] at hc
    exact cSe_step hp hmc hSm h hS (kk := 2) rfl (by decide) hA wS2n hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => fun ht hE hcn hnc => len2_eval h ht hE hcn hnc)
  | false, 3, _ =>
    have hc := kS3n
    rw [wS3n, Option.getD_some] at hc
    exact cSo_step hp hmc hSm h hS (kk := 3) rfl (by decide) hA wS3n hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | false, 4, _ =>
    have hc := kS4n
    rw [wS4n, Option.getD_some] at hc
    exact cSe_step hp hmc hSm h hS (kk := 4) rfl (by decide) hA wS4n hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => fun ht hE hcn hnc => len2_eval h ht hE hcn hnc)
  | false, 5, _ =>
    have hc := kS5n
    rw [wS5n, Option.getD_some] at hc
    exact cSo_step hp hmc hSm h hS (kk := 5) rfl (by decide) hA wS5n hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | false, 6, _ =>
    have hc := kS6n
    rw [wS6n, Option.getD_some] at hc
    exact cSe_step hp hmc hSm h hS (kk := 6) rfl (by decide) hA wS6n hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => fun ht hE hcn hnc => len2_eval h ht hE hcn hnc)
  | false, 7, _ =>
    have hc := kS7n
    rw [wS7n, Option.getD_some] at hc
    exact cSo_step hp hmc hSm h hS (kk := 7) rfl (by decide) hA wS7n hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | false, 8, _ =>
    have hc := kS8n
    rw [wS8n, Option.getD_some] at hc
    exact cSe_step hp hmc hSm h hS (kk := 8) rfl (by decide) hA wS8n hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => fun ht hE hcn hnc => len2_eval h ht hE hcn hnc)
  | false, 9, _ =>
    have hc := kS9n
    rw [wS9n, Option.getD_some] at hc
    exact cSo_step hp hmc hSm h hS (kk := 9) rfl (by decide) hA wS9n hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | false, 10, _ =>
    have hc := kS10n
    rw [wS10n, Option.getD_some] at hc
    exact cSe_step hp hmc hSm h hS (kk := 10) rfl (by decide) hA wS10n hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => fun ht hE hcn hnc => len2_eval h ht hE hcn hnc)
  | false, 11, _ =>
    have hc := kS11n
    rw [wS11n, Option.getD_some] at hc
    exact cSo_step hp hmc hSm h hS (kk := 11) rfl (by decide) hA wS11n hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | false, 12, _ =>
    have hc := kS12n
    rw [wS12n, Option.getD_some] at hc
    exact cSe_step hp hmc hSm h hS (kk := 12) rfl (by decide) hA wS12n hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => fun ht hE _ hnc => len4_eval ht hE hnc)
  | false, 13, _ =>
    have hc := kS13n
    rw [wS13n, Option.getD_some] at hc
    exact cSo_step hp hmc hSm h hS (kk := 13) rfl (by decide) hA wS13n hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | false, 14, _ =>
    have hc := kS14n
    rw [wS14n, Option.getD_some] at hc
    exact cSe_step hp hmc hSm h hS (kk := 14) rfl (by decide) hA wS14n hc (fun h => absurd h (by decide))
      (fun _ => rfl) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | false, 15, _ =>
    have hc := kS15n
    rw [wS15n, Option.getD_some] at hc
    exact cSo_step hp hmc hSm h hS (kk := 15) rfl (by decide) hA wS15n hc (fun h => absurd h (by decide))
      (fun _ => rfl) (fun h => absurd h (by decide)) (fun _ => rfl)
  | _, _ + 16, hk => exact absurd hk (by omega)

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
