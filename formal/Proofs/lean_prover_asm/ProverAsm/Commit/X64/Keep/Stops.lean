module

public import ProverAsm.Commit.X64.Keep.Cuts
public import Elf.X64.Sym.Cfg.Rt
public import ProverAsm.Runtime.Fragment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Rt
public meta import ProverAsm.Commit.X64.Keep.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `commit_keeping`'s calls of stop entries

The calls of stop entries (`stopSites`) are cuts of the main walks, since their return addresses are not
the cuts' `ret`. From a state at one of them whose 8 bytes below RSP are data memory, the call's own walk
from `stopS` (`stop_call`) reaches the stop entry (`stop_site`); from a walk's leaf there with RSP 8 into the
frame region, so from any cut of the fragment (`stop_leaf`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk wStop3487 := run code jt [] 3487 stopS
sym_walk wStop6873 := run code jt [] 6873 stopS
sym_walk wStop7014 := run code jt [] 7014 stopS
sym_walk wStop7024 := run code jt [] 7024 stopS
sym_walk wStop7032 := run code jt [] 7032 stopS
sym_walk wStop7211 := run code jt [] 7211 stopS
sym_walk wStop7219 := run code jt [] 7219 stopS
sym_walk wStop7851 := run code jt [] 7851 stopS
sym_walk wStop7856 := run code jt [] 7856 stopS

end

public section

variable [Host] {k : Nat}

/-- **A stop call's cut**: from a state at one of `stopSites` whose 8 bytes below RSP are data memory, the
run is at a stop. -/
theorem stop_site (hp : Placed code k) {d : Nat} (hd : d ∈ stopSites) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop st := by
  simp only [stopSites, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stop_call hp wStop3487 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop6873 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop7014 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop7024 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop7032 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop7211 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop7219 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop7851 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop7856 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap

/-- **A leaf at a stop call's cut**, RSP 8 into the frame region (a cut of the fragment entered with
`fsz = 8`, region 0 the frame): the run is at a stop. -/
theorem stop_leaf (hp : Placed code k) {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m0 8 Out H A P g st rel)
    (hrs : A.rs[0]? = some (17, 2896)) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {d : Nat} (hd : d ∈ stopSites) (hpc : st'.pc = Host.addrOf (k + d)) :
    Eventually (step1 Host.exe) AtStop st' :=
  hA.stop_leaf (Fragment.region0 (size := 2888) hA hrs st.data) (by decide) hm hrsp (fun _ => stop_site hp hd) hpc

end

end ProverAsm.Commit.X64.Keep
