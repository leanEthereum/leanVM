module

public import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Bus.X64.LayoutTables.Contract
public meta import ProverAsm.Bus.X64.LayoutTables.Contract
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutTables
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutTables
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `verifier::layout::tables`' cuts

`tables() -> Vec<Table>` of the pinned assembly (`ProverX64V3Clmul.Verifier.LayoutTables.code`, 5324 directives).
The frame (region 0) is the six pushes, 2008 bytes and a callee's return slot: 2064 bytes below the return
address. Region 1 is the
result's 24 bytes at RDI.

The function runs in eight phases (directive ranges):

- A (0 to 250): `keccak_columns`: `KECCAK_HEAD`'s names copied, the `in_`, `out_`, `inw_` and `cnt_` names
  formatted, `cnt_bc`;
- B (250 to 1340): `flushes_keccak`;
- C (1290 to 1390): KECCAK's padding row, `keccak_f` of zeros;
- D (1540 to 1670): the XOR and MUL tables (`flushes_arith`);
- E (1680 to 2240): SET (`flushes_set`, inlined);
- F (2240 to 2830): DEREF (`flushes_deref`, inlined);
- G (2850 to 3530): JUMP (`flushes_jump`, inlined; `Flushes::pair`);
- H (3530 to 3680): the six `Table`s into the result's buffer, the temporaries freed, `ret`.

Cuts are at each phase's borders, at each loop's head and after each call.

Ghosts: 5 the entry's RDI (the result).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- The runtime functions `tables` calls through their GOT slots. -/
def gotSyms : List Label := ["malloc", "free", "memcpy", "memset"]

/-- The entry: the frame, the result (RDI, 24 bytes), the GOT slots; the first `malloc` returns to 11. -/
def entry : Cut2 := Cut2.entryGot 2064 [(5, 24)] gotSyms 11

/-- The cuts' directives. -/
def cuts : List Nat := [11]

end

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

end ProverAsm.Bus.X64.LayoutTables.Tables
