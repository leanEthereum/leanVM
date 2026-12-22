module

public import ProverAsm.Bus.X64.Products.Step
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Rt
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`'s calls of stop entries

The panics' calls of stop entries (`panicSites`) are stops of the walks of `R`, `BIN`, `CH` and
`BL`, since their return addresses are not the cuts' `ret`: `slice_index_fail` (8792, 8740, 8823,
8925; `BL`'s 8676, 8712), `assert_failed` (8809), `panic_fmt` (8816, 8749, 8771; 8684, 8778),
`panic_bounds_check` (9061, 8938; 8857, 8869), `handle_alloc_error` (8785, 8930), and `BL`'s
`result::unwrap_failed` (8704, 8722), `handle_error` (8862, 8916, 8943) and `resume_unwind` (8911).
From a state at one of them whose 8 bytes below RSP are data memory, the call's own walk from `stopS`
reaches the stop entry (`panic_site`); so does a walk's leaf there, RSP the local area's base
(`stop_leaf`, `panic_leaf`).
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

/-- The panics' calls of stop entries in `R`, `BIN`, `CH` and `BL`. -/
def panicSites : List Nat := [8792, 8809, 8816, 9061, 8740, 8749, 8771, 8785, 8938, 8823, 8925, 8930,
  8676, 8684, 8704, 8712, 8722, 8778, 8857, 8862, 8869, 8911, 8916, 8943]

sym_walk wStop8792 := run code jumpTargets [] 8792 stopS
sym_walk wStop8809 := run code jumpTargets [] 8809 stopS
sym_walk wStop8816 := run code jumpTargets [] 8816 stopS
sym_walk wStop9061 := run code jumpTargets [] 9061 stopS
sym_walk wStop8740 := run code jumpTargets [] 8740 stopS
sym_walk wStop8749 := run code jumpTargets [] 8749 stopS
sym_walk wStop8771 := run code jumpTargets [] 8771 stopS
sym_walk wStop8785 := run code jumpTargets [] 8785 stopS
sym_walk wStop8938 := run code jumpTargets [] 8938 stopS
sym_walk wStop8823 := run code jumpTargets [] 8823 stopS
sym_walk wStop8925 := run code jumpTargets [] 8925 stopS
sym_walk wStop8930 := run code jumpTargets [] 8930 stopS
sym_walk wStop8676 := run code jumpTargets [] 8676 stopS
sym_walk wStop8684 := run code jumpTargets [] 8684 stopS
sym_walk wStop8704 := run code jumpTargets [] 8704 stopS
sym_walk wStop8712 := run code jumpTargets [] 8712 stopS
sym_walk wStop8722 := run code jumpTargets [] 8722 stopS
sym_walk wStop8778 := run code jumpTargets [] 8778 stopS
sym_walk wStop8857 := run code jumpTargets [] 8857 stopS
sym_walk wStop8862 := run code jumpTargets [] 8862 stopS
sym_walk wStop8869 := run code jumpTargets [] 8869 stopS
sym_walk wStop8911 := run code jumpTargets [] 8911 stopS
sym_walk wStop8916 := run code jumpTargets [] 8916 stopS
sym_walk wStop8943 := run code jumpTargets [] 8943 stopS

end

public section

variable [Host] {k : Nat}

/-- **A panic's call**: from a state at one of `panicSites` whose 8 bytes below RSP are data memory,
the run is at a stop. -/
theorem panic_site (hp : Placed code k) {d : Nat} (hd : d ∈ panicSites) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop st := by
  simp only [panicSites, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stop_call hp wStop8792 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop8809 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop8816 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop9061 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop8740 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop8749 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop8771 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop8785 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop8938 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop8823 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop8925 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop8930 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop8676 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop8684 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop8704 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop8712 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop8722 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop8778 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop8857 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop8862 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop8869 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop8911 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop8916 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop8943 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap

/-- **A leaf at a stop**, RSP the local area's base: from a site whose state reaches a stop when the 8
bytes below RSP are data memory (`hs`), the run reaches it (the return slot is data memory). -/
theorem stop_leaf {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tlsIndex dtpoff : BitVec 64}
    {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}
    (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} (hAs : Std A)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 Out H A (fun g d => Base m0 g d ∧ Q g d) g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hrsp : Sy.reg .rsp = some (.ptr 8 0))
    (hs : 8 ≤ (rspOf st'.data).toNat → Mapped st'.data.dmem (rspOf st'.data - 8#64) 8 →
      Eventually (step1 Host.exe) AtStop st') :
    Eventually (step1 Host.exe) AtStop st' := by
  obtain ⟨-, -, hl2⟩ := hA.p.1.loc
  have hr : rspOf st'.data = g 24 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 8 + BitVec.ofInt 64 0 = _
    rw [hAs.base (by omega)]
    exact BitVec.add_zero _
  have h9 : (A.envAt k g st.data).regions[9]? = some (g 25, 8) := hAs.region g (by omega)
  refine hs (by have := (pre_stack hpre).1; rw [hr]; omega) fun i hi => ?_
  rw [hr, show g 24 - 8#64 = g 25 from hA.p.1.ret.symm]
  exact hm.kept_ro hA.wf _ (hA.wf.mapped 9 _ _ h9 i hi)

/-- **A leaf at a panic's call**, RSP the local area's base: the run reaches the stop. -/
theorem panic_leaf (hp : Placed code k) {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
    {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}
    (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} (hAs : Std A)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 Out H A (fun g d => Base m0 g d ∧ Q g d) g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hrsp : Sy.reg .rsp = some (.ptr 8 0)) {d : Nat}
    (hd : d ∈ panicSites) (hpc : st'.pc = Host.addrOf (k + d)) :
    Eventually (step1 Host.exe) AtStop st' :=
  stop_leaf hpre hS hAs hA hm hrsp (panic_site hp hd hpc)

end

end ProverAsm.Bus.X64.Products
