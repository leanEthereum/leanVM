module

public import ProverAsm.Runtime.LibcWitness.Common
meta import ProverAsm.Runtime.LibcWitness.Common

/-!
# `memmove`'s, `bcmp`'s and the stubs' blocks, run by the symbolic executor

The blocks without memory accesses from `init []`; a loop body with the byte it reads and the
byte it writes (or the two it reads) as regions reached by aliases (`sBwd`, `sFwd`, `sCmp`);
`__tls_get_addr`'s load with the `tls_index` a region (`sTls`); a `retq` from `sRet`.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem

@[expose] public section

set_option Elab.async false

/-- The backward loop's body: the byte at `rax + rcx - 1` (region 0) and at `rsi + rcx - 1`
(region 1). -/
def sBwd : SState := init [1, 1] [] [] [] [(ix .rax .rcx, (0, 1)), (ix .rsi .rcx, (1, 1))]

/-- The forward loop's body: the byte at `rax + rcx` (region 0) and at `rsi + rcx` (region 1). -/
def sFwd : SState := init [1, 1] [] [] [] [(ix .rax .rcx, (0, 0)), (ix .rsi .rcx, (1, 0))]

/-- `bcmp`'s body: the byte at `rdi + rcx` (region 0) and at `rsi + rcx` (region 1). -/
def sCmp : SState := init [1, 1] [] [] [] [(ix .rdi .rcx, (0, 0)), (ix .rsi .rcx, (1, 0))]

/-- `__tls_get_addr`: the `tls_index`'s 16 bytes at RDI. -/
def sTls : SState := init [16] [(.rdi, .ptr 0 0)]

sym_block e_mm0 := exec mm0 (init [])
sym_block e_mm1 := exec mm1 (init [])
sym_block e_mm2 := exec mm2 (init [])
sym_block e_mm3 := exec mm3 (init [])
sym_block e_mm4 := exec mm4 sBwd
sym_block e_mm5 := exec mm5 (init [])
sym_block e_mm6 := exec mm6 (init [])
sym_block e_mm7 := exec mm7 sFwd
sym_block e_mm8 := exec mm8 sRet
sym_block e_bc0 := exec bc0 (init [])
sym_block e_bc1 := exec bc1 (init [])
sym_block e_bc2 := exec bc2 (init [])
sym_block e_bc3 := exec bc3 sCmp
sym_block e_bc4 := exec bc4 (init [])
sym_block e_bc5 := exec bc5 (init [])
sym_block e_bc6 := exec bc6 sRet
sym_block e_sysc := exec sysc sRet
sym_block e_lg := exec lg sRet
sym_block e_tls := exec tls sTls
sym_block e_tlsr := exec tlsr sRet

end

end ProverAsm.Runtime.LibcWitness
