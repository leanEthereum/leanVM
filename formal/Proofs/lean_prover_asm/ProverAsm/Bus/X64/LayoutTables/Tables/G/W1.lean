module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Leaf

/-!
# `tables`' phase G: the walks from `gF` to `gP`

`named(JUMP_COLUMNS)`, the two `cols`, `Flushes::default()`, `prod(b, v_pc, 0)` built inline (a key's buffer and a
leaf from `malloc`) and the call `prod(b, pc, 1)`: each walk's leaves and their checks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wGF := run code jt cutsG gF.i gF.S

sym_walk wGN := run code jt cutsG gN.i gN.S

sym_walk wGC9 := run code jt cutsG gC9.i gC9.S

sym_walk wGC5 := run code jt cutsG gC5.i gC5.S

sym_walk wGM1 := run code jt cutsG gM1.i gM1.S

sym_walk wGB1 := run code jt cutsG gB1.i gB1.S

sym_walk wGM2 := run code jt cutsG gM2.i gM2.S

sym_walk wGB2 := run code jt cutsG gB2.i gB2.S

/-- The five `Table`s G keeps on the frame (offset, bytes): XOR, MUL, SET, DEREF, KECCAK. -/
def recsT : List (Nat × Nat) := [(1176, 104), (1032, 104), (920, 104), (88, 104), (1832, 104)]

/-! ## `named` -/

/-- `named`'s arguments: RDI JUMP's columns' header (the frame's 872), RSI and RDX `JUMP_COLUMNS`. -/
theorem gF_regs : wGF.S0.reg .rsp = some (.ptr 0 0) ∧ wGF.S0.reg .rdi = some (.ptr 0 872) ∧
    wGF.S0.reg .rsi = some (.label jumpColumnsLabel) ∧ wGF.S0.reg .rdx = some (.lit 14) := by
  decide +kernel

/-- **`named`**, from `gF` to `gN`. -/
theorem gF_call : callOk2 [] [] [] gF gN 10 wGF.S0 [(0, 0, 2064)] [(0, 872, 896)] [] = true := by decide +kernel

/-- **`named`'s leaf leaves the tables alone.** -/
theorem gF_writes : (recsT.all fun q => untouched wGF.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## The two `cols` -/

/-- The first `cols`' names, as the leaf writes them at the frame's 408 (label, length). -/
def names9 : List (Label × Nat) :=
  [(".Lanon.94652743c5a109e45c8ff487e7f2c5e1.217", 2), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.218", 2),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.225", 3), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.226", 3),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.227", 3), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.228", 6),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.229", 4), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.230", 4),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.231", 1)]

/-- The second `cols`' names. -/
def names5 : List (Label × Nat) :=
  [(".Lanon.94652743c5a109e45c8ff487e7f2c5e1.232", 5), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.233", 5),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.234", 5), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.220", 6),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.235", 1)]

/-- A leaf's `&str`s `ns` at the frame's 408. -/
def strsOk (S : SState) (ns : List (Label × Nat)) : Bool :=
  (List.range ns.length).all fun i =>
    wrote S 0 (408 + 16 * i) (.label (ns.getD i ("", 0)).1) && wrote S 0 (416 + 16 * i) (.lit (ns.getD i ("", 0)).2)

/-- A key's words in region `r`: the columns `ks`, from offset `0`. -/
def keyW (r : Nat) (ks : List Sym) : List Write := ks.zipIdx.map fun (s, i) => ⟨r, 8 * i, 8, s⟩

/-- The word `w` (of 8 bytes) after a leaf from the cut `c`: the leaf wrote it, or the cut knows it and the leaf
left it alone. -/
def hasWord (c : Cut2) (Sy : SState) (w : Write) : Bool :=
  w.n == 8 && (wrote Sy w.r w.off w.v || (c.words.contains w && untouched Sy w.r w.off 8))

/-- A leaf's 2-byte write `1` at offset 538 of region `r`: the node's length. -/
def wroteLen (Sy : SState) (r : Nat) : Bool :=
  (List.range 2).all fun t => findWrite r (538 + t) Sy.mem == some (.lit 1, t)

/-- `cols`' memory results: the `n` words from the frame's 200, ghosts from `j`. -/
def colsRes (n j : Nat) : List (Nat × Nat × Nat) := (List.range n).map fun i => (0, 200 + 8 * i, j + i)

/-- The first `cols`' arguments: RDI the frame's 200, RSI the names at 408, RDX and RCX `JUMP_COLUMNS`. -/
theorem gN_regs : wGN.S0.reg .rsp = some (.ptr 0 0) ∧ wGN.S0.reg .rdi = some (.ptr 0 200) ∧
    wGN.S0.reg .rsi = some (.ptr 0 408) ∧ wGN.S0.reg .rdx = some (.label jumpColumnsLabel) ∧
    wGN.S0.reg .rcx = some (.lit 14) ∧ strsOk wGN.S0 names9 = true := by
  decide +kernel

/-- **The first `cols`**, from `gN` to `gC9`: its nine words the ghosts 31 to 39. -/
theorem gN_call : callOk2 [] [] (colsRes 9 31) gN gC9 10 wGN.S0 [(0, 0, 2064)] [(0, 200, 272)] [] = true := by
  decide +kernel

theorem gN_writes : ((recsT ++ [(872, 24)]).all fun q => untouched wGN.S0 0 q.1 q.2) = true := by decide +kernel

/-- The second `cols`' arguments. -/
theorem gC9_regs : wGC9.S0.reg .rsp = some (.ptr 0 0) ∧ wGC9.S0.reg .rdi = some (.ptr 0 200) ∧
    wGC9.S0.reg .rsi = some (.ptr 0 408) ∧ wGC9.S0.reg .rdx = some (.label jumpColumnsLabel) ∧
    wGC9.S0.reg .rcx = some (.lit 14) ∧ strsOk wGC9.S0 names5 = true := by
  decide +kernel

/-- **The second `cols`**, from `gC9` to `gC5`: its five words the ghosts 40 to 44. -/
theorem gC9_call : callOk2 [] [] (colsRes 5 40) gC9 gC5 10 wGC9.S0 [(0, 0, 2064)] [(0, 200, 240)] [] = true := by
  decide +kernel

theorem gC9_writes : ((recsT ++ [(872, 24)]).all fun q => untouched wGC9.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## `prod(b, v_pc, 0)`, inline -/

/-- `malloc(16)` for the key's buffer. -/
theorem gC5_regs : wGC5.S0.reg .rsp = some (.ptr 0 0) ∧ wGC5.S0.reg .rdi = some (.lit 16) := by decide +kernel

/-- A leaf's writes of the words `ws`. -/
def wroteAll (S : SState) (ws : List Write) : Bool := ws.all fun w => wrote S w.r w.off w.v

/-- `Flushes::default()`: the leaf from `gC5` writes its six words at the frame's 280. -/
theorem gC5_fl : wroteAll wGC5.S0 flW = true := by decide +kernel

/-- **`malloc(16)`**, from `gC5` to `gM1`. -/
theorem gC5_call : callOk2 [] [(.rax, 48)] [] gC5 gM1 10 wGC5.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem gC5_writes : ((recsT ++ [(872, 24)]).all fun q => untouched wGC5.S0 0 q.1 q.2) = true := by
  decide +kernel

/-- **A block**, from `gM1` to `gB1`: region 10. -/
theorem gM1_edge : edgeOk2 [] gM1 gB1 10 wGM1.S1 [] = true := by decide +kernel

theorem gM1_within : writesWithin wGM1.S1 [] = true := by decide +kernel

/-- A two-column key's columns, sorted: `min(x, y)` and `max(x, y)` of the ghosts `x`, `y`, as the code's `cmov`s
compute them. -/
def minV (x y : Nat) : Sym := .ite (.cmp .ult .W64 (.var x) (.var y)) (.var x) (.var y)

def maxV (x y : Nat) : Sym :=
  .ite (.and (.not (.cmp .ult .W64 (.var x) (.var y))) (.not (.cmp .eq .W64 (.var x) (.var y)))) (.var x) (.var y)

/-- `malloc(544)` for the leaf. -/
theorem gB1_regs : wGB1.S0.reg .rsp = some (.ptr 0 0) ∧ wGB1.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `gB1` to `gM2`: the key's words the ghosts 50, 51. -/
theorem gB1_call :
    callOk2 [(50, minV 37 39), (51, maxV 37 39)] [(.rax, 49)] [] gB1 gM2 11 wGB1.S0 [(0, 0, 2064), (10, 0, 16)] [] [] = true := by
  decide +kernel

theorem gB1_writes : ((recsT ++ [(872, 24), (280, 48)]).all fun q => untouched wGB1.S0 0 q.1 q.2) = true := by
  decide +kernel

/-- **A block**, from `gM2` to `gB2`: region 11. -/
theorem gM2_edge : edgeOk2 [] gM2 gB2 11 wGM2.S1 [] = true := by decide +kernel

theorem gM2_within : writesWithin wGM2.S1 [] = true := by decide +kernel

/-- `prod(b, pc, 1)`'s arguments: RDI the frame's 408, RSI `b`, RDX `pc`, RCX `1`. -/
theorem gB2_regs : wGB2.S0.reg .rsp = some (.ptr 0 0) ∧ wGB2.S0.reg .rdi = some (.ptr 0 408) ∧
    wGB2.S0.reg .rsi = some (.var 39) ∧ wGB2.S0.reg .rdx = some (.var 31) ∧ wGB2.S0.reg .rcx = some (.lit 1) := by
  decide +kernel

/-- **`prod(b, pc, 1)`**, from `gB2` to `gP`, which drops the inline form's two regions. -/
theorem gB2_call : callOk2 [] [] [] gB2 gP 10 wGB2.S0 [(0, 0, 2064), (11, 0, 544)] [(0, 408, 432)] [] = true := by
  decide +kernel

/-- `prod(b, v_pc, 0)`, inline: its `Form` at the frame's 200, its leaf (region 11) and its key (region 10). -/
theorem gB2_inline :
    (formW 200 11 ++ (leafW 11 10 2).take 7 ++ keyW 10 [.var 50, .var 51]).all (hasWord gB2 wGB2.S0) = true := by
  decide +kernel

theorem gB2_len : wroteLen wGB2.S0 11 = true := by decide +kernel

theorem gB2_writes : ((recsT ++ [(872, 24), (280, 48)]).all fun q => untouched wGB2.S0 0 q.1 q.2) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
