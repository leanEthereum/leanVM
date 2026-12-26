module

public import ProverAsm.Commit.X64.Ood.Cuts
public import Elf.X64.Sym.Cfg.Rt
public import ProverAsm.Runtime.Fragment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Rt
public meta import ProverAsm.Commit.X64.Ood.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `ood_sample`'s calls of stop entries

The calls of stop entries (`stopSites`: `panic_fmt` at 7225, `slice_index_fail` at 7038) are cuts of the main walks,
since their return addresses are not the cuts' `ret`. From a state at one of them whose 8 bytes below RSP are data
memory, the call's own walk from `stopS` reaches the stop entry (`stop_site`); from a walk's leaf there with RSP 8
into the frame region, so from any cut of the fragment (`stop_leaf`).
-/

namespace ProverAsm.Commit.X64.Ood

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk wStop7225 := run code jt [] 7225 stopS
sym_walk wStop7038 := run code jt [] 7038 stopS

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
  rcases hd with rfl | rfl
  · exact stop_call hp wStop7225 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop7038 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap

/-- **A leaf at a stop call's cut**, RSP 8 into the frame region (a cut of the fragment entered with
`fsz = 8`, region 0 the frame): the run is at a stop. -/
theorem stop_leaf (hp : Placed code k) {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel)
    (hrs : A.rs[0]? = some (17, 2896)) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {d : Nat} (hd : d ∈ stopSites) (hpc : st'.pc = Host.addrOf (k + d)) :
    Eventually (step1 Host.exe) AtStop st' :=
  hA.stop_leaf (Fragment.region0 (size := 2888) hA hrs st.data) (by decide) hm hrsp (fun _ => stop_site hp hd) hpc

end

end ProverAsm.Commit.X64.Ood
