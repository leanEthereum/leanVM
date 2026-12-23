module

public import ProverAsm.Commit.X64.RunLayers.Quad.TailStoresS
public import ProverAsm.Commit.X64.RunLayers.Quad.TailStoresN
public import ProverAsm.Commit.X64.RunLayers.Quad.TailLoads

/-!
# The radix-4 closure: a group's last lanes, the stores' steps

`c1181_walk`, `cS_walk`: the stores' walks (`TailStoresS`, `TailStoresN`), each leaf by `stLive`:
the `memcpy` of the next output half-row into `cS s k'`, or the group's end.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure3

set_option Elab.async false

@[expose] public section

section
variable [Host] {k S : Nat} {a : QuadArgs} {m0 : MachineData}

/-- **The outputs** (`c1181 s big`): the first store's `memcpy`, or with `r = 4` the group's end. -/
theorem c1181_walk (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 800 ≤ S)
    (h : QuadPre S a m0) (hS : 800 ≤ S) {s big : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c1181 s big) (P1181 S a m0 s big) g st) :
    Eventually (step1 Host.exe) (AfterS k S a m0 s (if big then 1 else 0) g) st := by
  match s, big with
  | true, false =>
    have hc := k1181ns
    rw [w1181ns, Option.getD_some] at hc
    exact c1181n_step hp hmc hSm h hS hA w1181ns hc
  | true, true =>
    have hc := k1181bs
    rw [w1181bs, Option.getD_some] at hc
    exact c1181b_step hp hmc hSm h hS hA w1181bs hc
  | false, false =>
    have hc := k1181nn
    rw [w1181nn, Option.getD_some] at hc
    exact c1181n_step hp hmc hSm h hS hA w1181nn hc
  | false, true =>
    have hc := k1181bn
    rw [w1181bn, Option.getD_some] at hc
    exact c1181b_step hp hmc hSm h hS hA w1181bn hc

/-- **A store** (`cS s k`): the next output half-row's `memcpy`, or the group's end. -/
theorem cS_walk (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 800 ≤ S)
    (h : QuadPre S a m0) (hS : 800 ≤ S) {s : Bool} {kk : Nat} (hk : kk < 8) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) (cS s kk) (POut S a m0 s kk) g st) :
    Eventually (step1 Host.exe) (AfterS k S a m0 s (nxtL kk) g) st := by
  match s, kk, hk with
  | true, 0, _ =>
    have hc := kS0s
    rw [wS0s, Option.getD_some] at hc
    exact cSe_step hp hmc hSm h hS (kk := 0) rfl (by decide) hA wS0s hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide)) (fun _ => fun ht hE hcn hnc => (len02_eval h ht hE hcn hnc).2)
  | true, 1, _ =>
    have hc := kS1s
    rw [wS1s, Option.getD_some] at hc
    exact cSo_step hp hmc hSm h hS (kk := 1) rfl (by decide) hA wS1s hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | true, 2, _ =>
    have hc := kS2s
    rw [wS2s, Option.getD_some] at hc
    exact cSe_step hp hmc hSm h hS (kk := 2) rfl (by decide) hA wS2s hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide)) (fun _ => fun ht hE hcn hnc => (len02_eval h ht hE hcn hnc).2)
  | true, 3, _ =>
    have hc := kS3s
    rw [wS3s, Option.getD_some] at hc
    exact cSo_step hp hmc hSm h hS (kk := 3) rfl (by decide) hA wS3s hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | true, 4, _ =>
    have hc := kS4s
    rw [wS4s, Option.getD_some] at hc
    exact cSe_step hp hmc hSm h hS (kk := 4) rfl (by decide) hA wS4s hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide)) (fun _ => fun ht hE _ hnc => len4_eval ht hE hnc)
  | true, 5, _ =>
    have hc := kS5s
    rw [wS5s, Option.getD_some] at hc
    exact cSo_step hp hmc hSm h hS (kk := 5) rfl (by decide) hA wS5s hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | true, 6, _ =>
    have hc := kS6s
    rw [wS6s, Option.getD_some] at hc
    exact cSe_step hp hmc hSm h hS (kk := 6) rfl (by decide) hA wS6s hc (fun h => absurd h (by decide))
      (fun _ => rfl) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | true, 7, _ =>
    have hc := kS7s
    rw [wS7s, Option.getD_some] at hc
    exact cSo_step hp hmc hSm h hS (kk := 7) rfl (by decide) hA wS7s hc (fun h => absurd h (by decide))
      (fun _ => rfl) (fun h => absurd h (by decide)) (fun _ => rfl)
  | false, 0, _ =>
    have hc := kS0n
    rw [wS0n, Option.getD_some] at hc
    exact cSe_step hp hmc hSm h hS (kk := 0) rfl (by decide) hA wS0n hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide)) (fun _ => fun ht hE hcn hnc => (len02_eval h ht hE hcn hnc).2)
  | false, 1, _ =>
    have hc := kS1n
    rw [wS1n, Option.getD_some] at hc
    exact cSo_step hp hmc hSm h hS (kk := 1) rfl (by decide) hA wS1n hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | false, 2, _ =>
    have hc := kS2n
    rw [wS2n, Option.getD_some] at hc
    exact cSe_step hp hmc hSm h hS (kk := 2) rfl (by decide) hA wS2n hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide)) (fun _ => fun ht hE hcn hnc => (len02_eval h ht hE hcn hnc).2)
  | false, 3, _ =>
    have hc := kS3n
    rw [wS3n, Option.getD_some] at hc
    exact cSo_step hp hmc hSm h hS (kk := 3) rfl (by decide) hA wS3n hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | false, 4, _ =>
    have hc := kS4n
    rw [wS4n, Option.getD_some] at hc
    exact cSe_step hp hmc hSm h hS (kk := 4) rfl (by decide) hA wS4n hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide)) (fun _ => fun ht hE _ hnc => len4_eval ht hE hnc)
  | false, 5, _ =>
    have hc := kS5n
    rw [wS5n, Option.getD_some] at hc
    exact cSo_step hp hmc hSm h hS (kk := 5) rfl (by decide) hA wS5n hc (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | false, 6, _ =>
    have hc := kS6n
    rw [wS6n, Option.getD_some] at hc
    exact cSe_step hp hmc hSm h hS (kk := 6) rfl (by decide) hA wS6n hc (fun h => absurd h (by decide))
      (fun _ => rfl) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | false, 7, _ =>
    have hc := kS7n
    rw [wS7n, Option.getD_some] at hc
    exact cSo_step hp hmc hSm h hS (kk := 7) rfl (by decide) hA wS7n hc (fun h => absurd h (by decide))
      (fun _ => rfl) (fun h => absurd h (by decide)) (fun _ => rfl)

end

end

end ProverAsm.Commit.X64.RunLayers.Quad
