module

public import ProverAsm.Runtime.LibcWitness.Common
meta import ProverAsm.Runtime.LibcWitness.Common

/-!
# The allocator's and `TOPOLOGY`'s blocks, run by the symbolic executor

The blocks without memory accesses from `init []`; the bump word's load from `sBump` (the word a
region at its literal address); the allocation's two stores from `sCo2` (the bump word, and the
16 bytes from the old bump value, which hold the new block's header); `realloc`'s header load from
`sHdr`; `posix_memalign`'s store from `sOut`; `TOPOLOGY`'s stores from `sTopo`; a `retq` from
`sRet`.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem

@[expose] public section

set_option Elab.async false

/-- The bump word, region 0 at its address. -/
def sBump : SState := init [8] [] [] [] [(.lit bumpAddr, (0, 0))]

/-- The bump word (region 0, at RCX) and the 16 bytes from the old bump value (region 1, at
RAX). -/
def sCo2 : SState := init [8, 16] [(.rcx, .ptr 0 0), (.rax, .ptr 1 0)]

/-- A block's header, the 8 bytes below RDI. -/
def sHdr : SState := init [8] [(.rdi, .ptr 0 8)]

/-- `posix_memalign`'s `out`, the 8 bytes at R9. -/
def sOut : SState := init [8] [(.r9, .ptr 0 0)]

/-- `TOPOLOGY`'s 24 bytes. -/
def sTopo : SState := init [24] [] [("_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 0)]

/-- The word that lists worker `1`'s record, region 0 at its address. -/
def sThr : SState := init [8] [] [] [] [(.lit 0x10000008, (0, 0))]

/-- Worker `1`'s `CURRENT`, 216 bytes above RDX. -/
def sCur : SState := init [8] [(.rdx, .ptr 0 (-216))]

/-- The header of its start block, 328 bytes above RDX. -/
def sSb : SState := init [8] [(.rdx, .ptr 0 (-328))]

sym_block e_mb0 := exec mb0 sThr
sym_block e_mb1 := exec mb1 (init [])
sym_block e_mb2 := exec mb2 sCur
sym_block e_mb3 := exec mb3 sSb
sym_block e_mb4 := exec mb4 sSb
sym_block e_mb5 := exec mb5 sRet
sym_block e_topo := exec topo sTopo
sym_block e_topor := exec topor sRet
sym_block e_ma0 := exec ma0 (init [])
sym_block e_co0 := exec co0 sBump
sym_block e_co1 := exec co1 (init [])
sym_block e_co2 := exec co2 sCo2
sym_block e_di0 := exec di0 (init [])
sym_block e_di1 := exec di1 (init [])
sym_block e_di2 := exec di2 (init [])
sym_block e_di3 := exec di3 sRet
sym_block e_fa0 := exec fa0 (init [])
sym_block e_ca0 := exec ca0 (init [])
sym_block e_ca1 := exec ca1 (init [])
sym_block e_ca2 := exec ca2 (init [])
sym_block e_ca3 := exec ca3 (init [])
sym_block e_ca4 := exec ca4 (init [])
sym_block e_ca5 := exec ca5 sRet
sym_block e_re0 := exec re0 sHdr
sym_block e_re1 := exec re1 (init [])
sym_block e_re2 := exec re2 (init [])
sym_block e_re3 := exec re3 sRet
sym_block e_pm0 := exec pm0 (init [])
sym_block e_pm1 := exec pm1 (init [])
sym_block e_pm2 := exec pm2 (init [])
sym_block e_pm3 := exec pm3 sOut
sym_block e_pm4 := exec pm4 (init [])
sym_block e_pm5 := exec pm5 sRet
sym_block e_fr := exec fr sRet
sym_block e_cxa := exec cxa sRet

end

end ProverAsm.Runtime.LibcWitness
