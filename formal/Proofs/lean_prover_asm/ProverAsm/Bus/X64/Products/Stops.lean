module

public import ProverAsm.Bus.X64.Products.Cuts
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Rt
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`'s calls of stop entries

The panics' calls of stop entries (`panicSites`) are stops of the walks of `R`, `BIN` and `CH`,
since their return addresses are not the cuts' `ret`: `slice_index_fail` (8792, 8740, 8823, 8925),
`assert_failed` (8809), `panic_fmt` (8816, 8749, 8771), `panic_bounds_check` (9061, 8938) and
`handle_alloc_error` (8785, 8930). From a state at one of them whose 8 bytes below RSP are data
memory, the call's own walk from `stopS` reaches the stop entry (`panic_site`).
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

/-- The panics' calls of stop entries in `R`, `BIN` and `CH`. -/
def panicSites : List Nat := [8792, 8809, 8816, 9061, 8740, 8749, 8771, 8785, 8938, 8823, 8925, 8930]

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
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end

end ProverAsm.Bus.X64.Products
