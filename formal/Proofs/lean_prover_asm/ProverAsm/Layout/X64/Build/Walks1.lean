module

public import ProverAsm.Layout.X64.Build.Cuts
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The build fragment's first segment (S1): its walks

- `w0` from `c0`: `log_mem`'s check (a memory length that is not a power of two: `panic`, 1289), `g_powers`' length
  `n` and the buffer's size `8 n` (too large: `capacity_overflow`, 177), then `malloc` (`8 n > 0`) or the dangling
  buffer `8` (`n = 0`, to `cZ`);
- `wM` from `cM`: a null block (`handle_error`, 7571), else to `cZ`;
- `wZ` from `cZ`: the job's words, `__tls_get_addr`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk w0 := run code jt cuts1 c0.i c0.S
sym_walk wM := run code jt cuts1 cM.i cM.S
sym_walk wZ := run code jt cuts1 cZ.i cZ.S

/-! ## The edge checks, each in the module of its walk -/

/-- The stop calls' leaves (`panic` at 1289, `capacity_overflow` at 177, `handle_error` at 7571): RSP as at the
start. -/
theorem stops1_rsp : w0.S0.reg .rsp = some (.ptr 0 8) ∧ w0.S3.reg .rsp = some (.ptr 0 8) ∧
    wM.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- **`n = 0` to `cZ`**: the dangling buffer `8` (ghost 22), the words loaded (`σ0`); the walk's writes in `dirtyB`. -/
theorem w0_z_ok : edgeOk2 ((22, .lit 8) :: σ0) c0 cZ 19 w0.S1 dirtyB = true ∧
    dirtyB.all (covered ((22, .lit 8) :: σ0) [] c0 cZ) = true := by
  decide +kernel

/-- `malloc`'s call leaf of `w0`: its size `8 n` (RDI), RSP the callees' return slot. -/
theorem w0_malloc_regs : w0.S2.reg .rdi = some (.bin .mul .W64 nS (.lit 8)) ∧ w0.S2.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- **`malloc`'s call to `cM`**: RAX the block (ghost 22), the words loaded (`σ0`); the walk's writes in `dirtyB`. -/
theorem w0_malloc_ok : callOk2 σ0 [(.rax, 22)] [] c0 cM 19 w0.S2 dirtyB [] [] = true ∧
    dirtyB.all (covered σ0 [22] c0 cM) = true := by
  decide +kernel

/-- **A block to `cZ`**: no write. -/
theorem wM_z_ok : edgeOk2 [] cM cZ 19 wM.S1 [] = true ∧ cM.dirty.all (covered [] [] cM cZ) = true := by
  decide +kernel

/-- `__tls_get_addr`'s call leaf of `wZ`: its argument `IN_TASK`'s `tls_index` (RDI), RSP the callees' return
slot. -/
theorem wZ_tls_regs : wZ.S0.reg .rdi = some (.label ProverAsm.Runtime.inTaskTlsIndexLabel) ∧ wZ.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- **`__tls_get_addr`'s call to `cT`**: RAX the thread's block of thread-local storage (ghost 23); the walk's
writes in `dirtyB`. -/
theorem wZ_tls_ok : callOk2 [] [(.rax, 23)] [] cZ cT 19 wZ.S0 dirtyB [] [] = true ∧
    (cZ.dirty ++ dirtyB).all (covered [] [23] cZ cT) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
