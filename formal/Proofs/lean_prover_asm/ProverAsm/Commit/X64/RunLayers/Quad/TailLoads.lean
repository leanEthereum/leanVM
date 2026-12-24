module

public import ProverAsm.Commit.X64.RunLayers.Quad.TailLoadKit
public meta import ProverAsm.Commit.X64.RunLayers.Quad.TailLoadKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3

/-!
# The radix-4 closure: a group's last lanes, the loads

The walks of the loads' cuts, `c269 s` (`r ≥ 4`) and `cL s k` (after the `memcpy` of half-row `k`),
each leaf checked refuted or handled (`ldLive`): the next half-row's `memcpy` into `cL s k'`, or the
schedule's inputs `c1043`. Half-row `k` from the buffer (`σBuf`), with `r < 4` the next half past
`n` (`σZero`), with `r > 4` the next row's first half loaded whole (`σWhole`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure3

set_option Elab.async false

@[expose] public section

/-- The edge from `cL s k`: half-row `k` from the buffer, then the next half. -/
def σLd (s : Bool) (k : Nat) : List (Nat × Sym) := if k = 7 then σBuf 7 else σL s k

/-- The next cut after `cL s k`. -/
def nxtL (k : Nat) : Nat := if k + 2 < 8 then k + 2 else 8

sym_walk w269s := run code (jumpTable code) (cutsFor (c269 true).ret) (c269 true).i (c269 true).S
sym_walk wL0s := run code (jumpTable code) (cutsFor (cL true 0).ret) (cL true 0).i (cL true 0).S
sym_walk wL1s := run code (jumpTable code) (cutsFor (cL true 1).ret) (cL true 1).i (cL true 1).S
sym_walk wL2s := run code (jumpTable code) (cutsFor (cL true 2).ret) (cL true 2).i (cL true 2).S
sym_walk wL3s := run code (jumpTable code) (cutsFor (cL true 3).ret) (cL true 3).i (cL true 3).S
sym_walk wL4s := run code (jumpTable code) (cutsFor (cL true 4).ret) (cL true 4).i (cL true 4).S
sym_walk wL5s := run code (jumpTable code) (cutsFor (cL true 5).ret) (cL true 5).i (cL true 5).S
sym_walk wL6s := run code (jumpTable code) (cutsFor (cL true 6).ret) (cL true 6).i (cL true 6).S
sym_walk wL7s := run code (jumpTable code) (cutsFor (cL true 7).ret) (cL true 7).i (cL true 7).S
sym_walk w269n := run code (jumpTable code) (cutsFor (c269 false).ret) (c269 false).i (c269 false).S
sym_walk wL0n := run code (jumpTable code) (cutsFor (cL false 0).ret) (cL false 0).i (cL false 0).S
sym_walk wL1n := run code (jumpTable code) (cutsFor (cL false 1).ret) (cL false 1).i (cL false 1).S
sym_walk wL2n := run code (jumpTable code) (cutsFor (cL false 2).ret) (cL false 2).i (cL false 2).S
sym_walk wL3n := run code (jumpTable code) (cutsFor (cL false 3).ret) (cL false 3).i (cL false 3).S
sym_walk wL4n := run code (jumpTable code) (cutsFor (cL false 4).ret) (cL false 4).i (cL false 4).S
sym_walk wL5n := run code (jumpTable code) (cutsFor (cL false 5).ret) (cL false 5).i (cL false 5).S
sym_walk wL6n := run code (jumpTable code) (cutsFor (cL false 6).ret) (cL false 6).i (cL false 6).S
sym_walk wL7n := run code (jumpTable code) (cutsFor (cL false 7).ret) (cL false 7).i (cL false 7).S

theorem k269s : ((run code (jumpTable code) (cutsFor (c269 true).ret) (c269 true).i (c269 true).S).getD []).all
    (fun lf => retB (c269 true) lf.stop && (Dead true [4, 5, 6, 7] lf.conds ||
      ldLive true (c269 true) 1 (σWhole true 0) (σ269_1043 true) (a84 (rowV true 0)) (.var 78) [0, 1, 2, 3, 4]
        [0, 1, 2, 3, 5, 6, 7] lf)) = true := by
  rw [w269s]
  decide +kernel
theorem kL0s : ((run code (jumpTable code) (cutsFor (cL true 0).ret) (cL true 0).i (cL true 0).S).getD []).all
    (fun lf => retB (cL true 0) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      ldLive true (cL true 0) 2 (σLd true 0) (σLd true 0) (a8 (rowV true 1)) (.var 76) [] (List.range 8) lf)) = true := by
  rw [wL0s]
  decide +kernel
theorem kL1s : ((run code (jumpTable code) (cutsFor (cL true 1).ret) (cL true 1).i (cL true 1).S).getD []).all
    (fun lf => retB (cL true 1) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      ldLive true (cL true 1) 3 (σLd true 1) (σLd true 1) (a84 (rowV true 1)) (.var 78) [] (List.range 8) lf)) = true := by
  rw [wL1s]
  decide +kernel
theorem kL2s : ((run code (jumpTable code) (cutsFor (cL true 2).ret) (cL true 2).i (cL true 2).S).getD []).all
    (fun lf => retB (cL true 2) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      ldLive true (cL true 2) 4 (σLd true 2) (σLd true 2) (a8 (rowV true 2)) (.var 76) [] (List.range 8) lf)) = true := by
  rw [wL2s]
  decide +kernel
theorem kL3s : ((run code (jumpTable code) (cutsFor (cL true 3).ret) (cL true 3).i (cL true 3).S).getD []).all
    (fun lf => retB (cL true 3) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      ldLive true (cL true 3) 5 (σLd true 3) (σLd true 3) (a84 (rowV true 2)) (.var 78) [] (List.range 8) lf)) = true := by
  rw [wL3s]
  decide +kernel
theorem kL4s : ((run code (jumpTable code) (cutsFor (cL true 4).ret) (cL true 4).i (cL true 4).S).getD []).all
    (fun lf => retB (cL true 4) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      ldLive true (cL true 4) 6 (σLd true 4) (σLd true 4) (a8 (rowV true 3)) (.var 76) [] (List.range 8) lf)) = true := by
  rw [wL4s]
  decide +kernel
theorem kL5s : ((run code (jumpTable code) (cutsFor (cL true 5).ret) (cL true 5).i (cL true 5).S).getD []).all
    (fun lf => retB (cL true 5) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      ldLive true (cL true 5) 7 (σLd true 5) (σLd true 5) (a84 (rowV true 3)) (.var 78) [] (List.range 8) lf)) = true := by
  rw [wL5s]
  decide +kernel
theorem kL6s : ((run code (jumpTable code) (cutsFor (cL true 6).ret) (cL true 6).i (cL true 6).S).getD []).all
    (fun lf => retB (cL true 6) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      ldLive true (cL true 6) 8 (σLd true 6) (σLd true 6) (a8 (rowV true 4)) (.var 76) (List.range 8) [] lf)) = true := by
  rw [wL6s]
  decide +kernel
theorem kL7s : ((run code (jumpTable code) (cutsFor (cL true 7).ret) (cL true 7).i (cL true 7).S).getD []).all
    (fun lf => retB (cL true 7) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      ldLive true (cL true 7) 8 (σLd true 7) (σLd true 7) (a84 (rowV true 4)) (.var 78) (List.range 8) [] lf)) = true := by
  rw [wL7s]
  decide +kernel
theorem k269n : ((run code (jumpTable code) (cutsFor (c269 false).ret) (c269 false).i (c269 false).S).getD []).all
    (fun lf => retB (c269 false) lf.stop && (Dead false [4, 5, 6, 7] lf.conds ||
      ldLive false (c269 false) 1 (σWhole false 0) (σ269_1043 false) (a84 (rowV false 0)) (.var 78) [0, 1, 2, 3, 4]
        [0, 1, 2, 3, 5, 6, 7] lf)) = true := by
  rw [w269n]
  decide +kernel
theorem kL0n : ((run code (jumpTable code) (cutsFor (cL false 0).ret) (cL false 0).i (cL false 0).S).getD []).all
    (fun lf => retB (cL false 0) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      ldLive false (cL false 0) 2 (σLd false 0) (σLd false 0) (a8 (rowV false 1)) (.var 76) [] (List.range 8) lf)) = true := by
  rw [wL0n]
  decide +kernel
theorem kL1n : ((run code (jumpTable code) (cutsFor (cL false 1).ret) (cL false 1).i (cL false 1).S).getD []).all
    (fun lf => retB (cL false 1) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      ldLive false (cL false 1) 3 (σLd false 1) (σLd false 1) (a84 (rowV false 1)) (.var 78) [] (List.range 8) lf)) = true := by
  rw [wL1n]
  decide +kernel
theorem kL2n : ((run code (jumpTable code) (cutsFor (cL false 2).ret) (cL false 2).i (cL false 2).S).getD []).all
    (fun lf => retB (cL false 2) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      ldLive false (cL false 2) 4 (σLd false 2) (σLd false 2) (a8 (rowV false 2)) (.var 76) [] (List.range 8) lf)) = true := by
  rw [wL2n]
  decide +kernel
theorem kL3n : ((run code (jumpTable code) (cutsFor (cL false 3).ret) (cL false 3).i (cL false 3).S).getD []).all
    (fun lf => retB (cL false 3) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      ldLive false (cL false 3) 5 (σLd false 3) (σLd false 3) (a84 (rowV false 2)) (.var 78) [] (List.range 8) lf)) = true := by
  rw [wL3n]
  decide +kernel
theorem kL4n : ((run code (jumpTable code) (cutsFor (cL false 4).ret) (cL false 4).i (cL false 4).S).getD []).all
    (fun lf => retB (cL false 4) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      ldLive false (cL false 4) 6 (σLd false 4) (σLd false 4) (a8 (rowV false 3)) (.var 76) [] (List.range 8) lf)) = true := by
  rw [wL4n]
  decide +kernel
theorem kL5n : ((run code (jumpTable code) (cutsFor (cL false 5).ret) (cL false 5).i (cL false 5).S).getD []).all
    (fun lf => retB (cL false 5) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      ldLive false (cL false 5) 7 (σLd false 5) (σLd false 5) (a84 (rowV false 3)) (.var 78) [] (List.range 8) lf)) = true := by
  rw [wL5n]
  decide +kernel
theorem kL6n : ((run code (jumpTable code) (cutsFor (cL false 6).ret) (cL false 6).i (cL false 6).S).getD []).all
    (fun lf => retB (cL false 6) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      ldLive false (cL false 6) 8 (σLd false 6) (σLd false 6) (a8 (rowV false 4)) (.var 76) (List.range 8) [] lf)) = true := by
  rw [wL6n]
  decide +kernel
theorem kL7n : ((run code (jumpTable code) (cutsFor (cL false 7).ret) (cL false 7).i (cL false 7).S).getD []).all
    (fun lf => retB (cL false 7) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      ldLive false (cL false 7) 8 (σLd false 7) (σLd false 7) (a84 (rowV false 4)) (.var 78) (List.range 8) [] lf)) = true := by
  rw [wL7n]
  decide +kernel

/-- What the loads' edges set. -/
theorem sv_ld (s : Bool) :
    (∀ k < 7, k % 2 = 0 → ∀ t < 4, sv (σLd s k) (gh 120 0 (k / 2) 0 t) = .load 4 (40 + 8 * t) 8) ∧
    (∀ k < 8, k % 2 = 1 → ∀ t < 4, sv (σLd s k) (gh 120 0 (k / 2) 1 t) = .load 4 (40 + 8 * t) 8) ∧
    (∀ k < 7, k % 2 = 1 → ∀ t < 4,
      sv (σLd s k) (gh 120 0 (k / 2 + 1) 0 t) = .load (ldReg s (k / 2 + 1)) (8 * t) 8) ∧
    (∀ k < 8, ∀ q ∈ σLd s k, 120 + 4 * k ≤ q.1) ∧
    (∀ t < 4, sv (σWhole s 0) (gh 120 0 0 0 t) = .load (ldReg s 0) (8 * t) 8) ∧
    (∀ j < 4, ∀ t < 4, sv (σ269_1043 s) (gh 120 0 j 0 t) = .load (ldReg s j) (8 * t) 8) ∧
    (∀ q ∈ σWhole s 0, 120 ≤ q.1) ∧ (∀ q ∈ σ269_1043 s, 120 ≤ q.1) := by
  cases s <;> decide

section
variable [Host] {k S : Nat} {a : QuadArgs} {m0 : MachineData}

/-- **The first whole load** (`c269`, `r ≥ 4`). -/
theorem c269_walk (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpec Sm) (hSm : Sm + 800 ≤ S)
    (h : QuadPre S a m0) (hS : 800 ≤ S) {s : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c269 s) (P269 S a m0 s) g st) :
    Eventually (step1 Host.exe) (AfterL k S a m0 s 1 g) st := by
  obtain ⟨-, -, -, -, h1, h2, h3, h4⟩ := sv_ld s
  cases s with
  | true =>
    have hc := k269s
    rw [w269s, Option.getD_some] at hc
    exact c269_step hp hmc hSm h hS hA w269s hc h1 h2 h3 h4
  | false =>
    have hc := k269n
    rw [w269n, Option.getD_some] at hc
    exact c269_step hp hmc hSm h hS hA w269n hc h1 h2 h3 h4

/-- **A load** (`cL s k`): the next half-row's `memcpy`, or the schedule's inputs. -/
theorem cL_walk (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpec Sm) (hSm : Sm + 800 ≤ S)
    (h : QuadPre S a m0) (hS : 800 ≤ S) {s : Bool} {kk : Nat} (hk : kk < 8) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) (cL s kk) (PL S a m0 s kk) g st) :
    Eventually (step1 Host.exe) (AfterL k S a m0 s (nxtL kk) g) st := by
  obtain ⟨hev, hodd, hwh, hkey, -⟩ := sv_ld s
  match s, kk, hk with
  | true, 0, _ =>
    have hc := kL0s
    rw [wL0s, Option.getD_some] at hc
    exact cLe_step hp hmc hSm h hS (kk := 0) rfl (by decide) hA wL0s hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (by decide) (hev 0 (by decide) rfl) (hkey 0 (by decide))
  | true, 1, _ =>
    have hc := kL1s
    rw [wL1s, Option.getD_some] at hc
    exact cLo_step hp hmc hSm h hS (kk := 1) rfl (by decide) hA wL1s hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => by decide) (fun h => absurd h (by decide)) (hodd 1 (by decide) rfl) (fun _ => hwh 1 (by decide) rfl) (hkey 1 (by decide))
  | true, 2, _ =>
    have hc := kL2s
    rw [wL2s, Option.getD_some] at hc
    exact cLe_step hp hmc hSm h hS (kk := 2) rfl (by decide) hA wL2s hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (by decide) (hev 2 (by decide) rfl) (hkey 2 (by decide))
  | true, 3, _ =>
    have hc := kL3s
    rw [wL3s, Option.getD_some] at hc
    exact cLo_step hp hmc hSm h hS (kk := 3) rfl (by decide) hA wL3s hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => by decide) (fun h => absurd h (by decide)) (hodd 3 (by decide) rfl) (fun _ => hwh 3 (by decide) rfl) (hkey 3 (by decide))
  | true, 4, _ =>
    have hc := kL4s
    rw [wL4s, Option.getD_some] at hc
    exact cLe_step hp hmc hSm h hS (kk := 4) rfl (by decide) hA wL4s hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (by decide) (hev 4 (by decide) rfl) (hkey 4 (by decide))
  | true, 5, _ =>
    have hc := kL5s
    rw [wL5s, Option.getD_some] at hc
    exact cLo_step hp hmc hSm h hS (kk := 5) rfl (by decide) hA wL5s hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => by decide) (fun h => absurd h (by decide)) (hodd 5 (by decide) rfl) (fun _ => hwh 5 (by decide) rfl) (hkey 5 (by decide))
  | true, 6, _ =>
    have hc := kL6s
    rw [wL6s, Option.getD_some] at hc
    exact cLe_step hp hmc hSm h hS (kk := 6) rfl (by decide) hA wL6s hc
      (fun h => absurd h (by decide)) (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
      (by decide) (hev 6 (by decide) rfl) (hkey 6 (by decide))
  | true, 7, _ =>
    have hc := kL7s
    rw [wL7s, Option.getD_some] at hc
    exact cLo_step hp hmc hSm h hS (kk := 7) rfl (by decide) hA wL7s hc
      (fun h => absurd h (by decide)) (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
      (fun h => absurd h (by decide)) (fun _ => by decide) (hodd 7 (by decide) rfl) (fun h => absurd h (by decide)) (hkey 7 (by decide))
  | false, 0, _ =>
    have hc := kL0n
    rw [wL0n, Option.getD_some] at hc
    exact cLe_step hp hmc hSm h hS (kk := 0) rfl (by decide) hA wL0n hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (by decide) (hev 0 (by decide) rfl) (hkey 0 (by decide))
  | false, 1, _ =>
    have hc := kL1n
    rw [wL1n, Option.getD_some] at hc
    exact cLo_step hp hmc hSm h hS (kk := 1) rfl (by decide) hA wL1n hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => by decide) (fun h => absurd h (by decide)) (hodd 1 (by decide) rfl) (fun _ => hwh 1 (by decide) rfl) (hkey 1 (by decide))
  | false, 2, _ =>
    have hc := kL2n
    rw [wL2n, Option.getD_some] at hc
    exact cLe_step hp hmc hSm h hS (kk := 2) rfl (by decide) hA wL2n hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (by decide) (hev 2 (by decide) rfl) (hkey 2 (by decide))
  | false, 3, _ =>
    have hc := kL3n
    rw [wL3n, Option.getD_some] at hc
    exact cLo_step hp hmc hSm h hS (kk := 3) rfl (by decide) hA wL3n hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => by decide) (fun h => absurd h (by decide)) (hodd 3 (by decide) rfl) (fun _ => hwh 3 (by decide) rfl) (hkey 3 (by decide))
  | false, 4, _ =>
    have hc := kL4n
    rw [wL4n, Option.getD_some] at hc
    exact cLe_step hp hmc hSm h hS (kk := 4) rfl (by decide) hA wL4n hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (by decide) (hev 4 (by decide) rfl) (hkey 4 (by decide))
  | false, 5, _ =>
    have hc := kL5n
    rw [wL5n, Option.getD_some] at hc
    exact cLo_step hp hmc hSm h hS (kk := 5) rfl (by decide) hA wL5n hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun _ => by decide) (fun h => absurd h (by decide)) (hodd 5 (by decide) rfl) (fun _ => hwh 5 (by decide) rfl) (hkey 5 (by decide))
  | false, 6, _ =>
    have hc := kL6n
    rw [wL6n, Option.getD_some] at hc
    exact cLe_step hp hmc hSm h hS (kk := 6) rfl (by decide) hA wL6n hc
      (fun h => absurd h (by decide)) (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
      (by decide) (hev 6 (by decide) rfl) (hkey 6 (by decide))
  | false, 7, _ =>
    have hc := kL7n
    rw [wL7n, Option.getD_some] at hc
    exact cLo_step hp hmc hSm h hS (kk := 7) rfl (by decide) hA wL7n hc
      (fun h => absurd h (by decide)) (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
      (fun h => absurd h (by decide)) (fun _ => by decide) (hodd 7 (by decide) rfl) (fun h => absurd h (by decide)) (hkey 7 (by decide))

end

end

end ProverAsm.Commit.X64.RunLayers.Quad
