module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueZeroCuts
public import ProverX64V3Clmul.Runtime.Join
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueZeroCuts
public meta import ProverX64V3Clmul.Runtime.Join
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `AtInstance::value`'s dispatch: the accumulators' tags zeroed, the walks (x86-64)

The walks of `Mid.ValueZeroCuts`, with the checks of their leaves. A walk's leaves, in order:

- `w1309`: `posix_memalign` failed, the buffer null (both `handle_error`, `1296`), `T = 0` (to
  `1394`), four slots or more (to `1372`), fewer (to `1389`);
- `w1372`: the next four (to `1372`), none left (to `1394`), the rest (to `1389`);
- `w1389`: the next slot (to `1389`), none left (to `1394`).

A loop's edges drop the turn's region (born, so outer memory or unmapped at the entry: `At2.nextFO`);
their `covered` checks run over the dirty ranges but that region's.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessProve
open ProverX64V3Clmul.Runtime (wroteAt)

set_option Elab.async false

public section

/-- The cuts of the stretch. -/
@[expose] def zeroCuts : List Nat := [1372, 1389, 1394, 1406]

sym_walk w1309 := run code jt (zeroCuts ++ stopSites) c1309.i c1309.S
sym_walk w1372 := run code jt (zeroCuts ++ stopSites) c1372.i c1372.S
sym_walk w1389 := run code jt (zeroCuts ++ stopSites) c1389.i c1389.S

end

public section

/-- The writes' range of a turn of four: the turn's slots. -/
@[expose] def lim1372 : List (Nat × Nat × Nat) := [(10, 0, 512)]

/-- The writes' range of a turn of one. -/
@[expose] def lim1389 : List (Nat × Nat × Nat) := [(10, 0, 128)]

/-- Into the turns of four: RAX `T & 3`, RCX `0`, RDX the buffer plus `384`, R13 `T & ~3`, the
turn's slots at the buffer. -/
@[expose] def σ1372a : List (Nat × Sym) :=
  [(132, regOf w1309.S3 .rax), (133, regOf w1309.S3 .rcx), (134, regOf w1309.S3 .rdx),
    (135, regOf w1309.S3 .r13), (136, .var 131)]

/-- The next turn of four: `4` slots, `512` bytes on. -/
@[expose] def σ1372b : List (Nat × Sym) :=
  [(133, regOf w1372.S0 .rcx), (134, regOf w1372.S0 .rdx), (136, .bin .add .W64 (.lit 512) (.var 136))]

/-- Into the turns of one, from `S`: RAX `128 (T & 3)`, RCX the rest's first slot, RDX `0`. -/
@[expose] def σRest (S : SState) : List (Nat × Sym) :=
  [(137, regOf S .rcx), (138, regOf S .rax), (139, regOf S .rdx),
    (140, .bin .add .W64 (regOf S .rcx) (regOf S .rdx))]

/-- The next turn of one: `128` bytes on. -/
@[expose] def σ1389c : List (Nat × Sym) :=
  [(139, regOf w1389.S0 .rdx), (140, .bin .add .W64 (.lit 128) (.var 140))]

theorem e1372a : edgeOkF 18 σ1372a c1309 c1372 10 w1309.S3 lim0 = true := by decide +kernel
theorem e1372a_cov : (c1309.dirty ++ lim0).all (covered σ1372a [] c1309 c1372) = true := by
  decide +kernel
theorem e1389a : edgeOkF 18 (σRest w1309.S4) c1309 c1389 10 w1309.S4 lim0 = true := by decide +kernel
theorem e1389a_cov : (c1309.dirty ++ lim0).all (covered (σRest w1309.S4) [] c1309 c1389) = true := by
  decide +kernel
theorem e1372b : edgeOkF 18 σ1372b c1372 c1372 10 w1372.S0 lim1372 = true := by decide +kernel
theorem e1372b_cov : (c1309.dirty ++ lim0).all (covered σ1372b [] c1372 c1372) = true := by
  decide +kernel
theorem e1394b : edgeOkF 18 [] c1372 c1394 10 w1372.S1 lim1372 = true := by decide +kernel
theorem e1394b_cov : (c1309.dirty ++ lim0).all (covered [] [] c1372 c1394) = true := by
  decide +kernel
theorem e1389b : edgeOkF 18 (σRest w1372.S2) c1372 c1389 10 w1372.S2 lim1372 = true := by
  decide +kernel
theorem e1389b_cov : (c1309.dirty ++ lim0).all (covered (σRest w1372.S2) [] c1372 c1389) = true := by
  decide +kernel
theorem e1389c : edgeOkF 18 σ1389c c1389 c1389 10 w1389.S0 lim1389 = true := by decide +kernel
theorem e1389c_cov : (c1309.dirty ++ lim0).all (covered σ1389c [] c1389 c1389) = true := by
  decide +kernel
theorem e1394c : edgeOkF 18 [] c1389 c1394 10 w1389.S0 lim1389 = true := by decide +kernel
theorem e1394c_cov : (c1309.dirty ++ lim0).all (covered [] [] c1389 c1394) = true := by
  decide +kernel

/-- `w1309`'s leaves: the stops' RSP; no write. -/
theorem w1309_ok : w1309.S0.reg .rsp = some (.ptr 0 16) ∧ w1309.S1.reg .rsp = some (.ptr 0 16) ∧
    writesWithin w1309.S3 [(0, 8, 1576)] = true ∧ writesWithin w1309.S4 [(0, 8, 1576)] = true ∧
    writesWithin w1309.S3 lim0 = true ∧ writesWithin w1309.S4 lim0 = true := by
  decide +kernel

/-- The registers the edges' ghosts read. -/
theorem w1309_regs :
    regOf w1309.S3 .rax = .bin .and .W32 (.un .trunc .W32 (.var 127)) (.lit 3) ∧
    regOf w1309.S3 .rcx = .lit 0 ∧ regOf w1309.S3 .rdx = .bin .add .W64 (.var 131) (.lit 384) ∧
    regOf w1309.S3 .r13 = .bin .and .W64 (.lit 144115188075855868) (.var 127) ∧
    regOf w1309.S4 .rax = .bin .shl .W32 (.bin .and .W32 (.un .trunc .W32 (.var 127)) (.lit 3))
      (.lit 7) ∧
    regOf w1309.S4 .rcx = .var 131 ∧ regOf w1309.S4 .rdx = .lit 0 := by
  decide +kernel

theorem w1372_regs :
    regOf w1372.S0 .rcx = .bin .add .W64 (.lit 4) (.var 133) ∧
    regOf w1372.S0 .rdx = .bin .add .W64 (.lit 512) (.var 134) ∧
    regOf w1372.S2 .rax = .bin .shl .W32 (.var 132) (.lit 7) ∧
    regOf w1372.S2 .rcx =
      .bin .add .W64 (.var 131) (.bin .shl .W64 (.bin .add .W64 (.lit 4) (.var 133)) (.lit 7)) ∧
    regOf w1372.S2 .rdx = .lit 0 := by
  decide +kernel

theorem w1389_regs : regOf w1389.S0 .rdx = .bin .sub .W64 (.var 139) (.lit 18446744073709551488) := by
  decide +kernel

/-- A turn of four's writes: the four tags. -/
@[expose] def zero4 (S : SState) : Bool :=
  wroteAt 10 0 8 (.lit 0) S.mem && wroteAt 10 128 8 (.lit 0) S.mem &&
    wroteAt 10 256 8 (.lit 0) S.mem && wroteAt 10 384 8 (.lit 0) S.mem

theorem w1372_ok : zero4 w1372.S0 = true ∧ zero4 w1372.S1 = true ∧ zero4 w1372.S2 = true ∧
    writesWithin w1372.S0 lim1372 = true ∧ writesWithin w1372.S1 lim1372 = true ∧
    writesWithin w1372.S2 lim1372 = true := by
  decide +kernel

theorem w1389_ok : wroteAt 10 0 8 (.lit 0) w1389.S0.mem = true ∧
    writesWithin w1389.S0 lim1389 = true := by
  decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.Prove
