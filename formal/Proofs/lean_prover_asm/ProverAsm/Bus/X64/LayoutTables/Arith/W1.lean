module

public import ProverAsm.Bus.X64.LayoutTables.Arith.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Arith.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cols
public import Elf.X64.Sym.WalkCmd

/-!
# `flushes_arith`'s walks: the three `cols`

The jump table (`jt`, a literal), the cut directives (`cutsA`), and the walks from the entry, `c1` and `c2`, each to
a call of `cols`, with their checks: the arguments (the names' `&str`s on the frame, `ARITH_COLUMNS`), the call's
results (the columns' words, ghosts from 31) and the leaf's writes, on the frame only.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutFlushesArith ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (colsResAt)

set_option Elab.async false

@[expose] public section

/-- The jump table the walks use: `jumpTable code`, as a literal, so that the kernel does not compute it for each
walk. A hint only: the walk checks each target it takes. -/
def jt : List (Nat × Nat) :=
  [(99, 865), (106, 870), (128, 860), (133, 875), (139, 880), (154, 885), (160, 890), (175, 895), (182, 900),
    (197, 905), (211, 910), (251, 860), (263, 915), (285, 860), (297, 920), (316, 611), (320, 337), (336, 783),
    (342, 322), (348, 363), (362, 325), (368, 1001), (371, 1004), (382, 842), (393, 847), (418, 357), (424, 561),
    (428, 449), (435, 444), (448, 591), (451, 460), (454, 505), (458, 515), (462, 479), (466, 482), (473, 469),
    (477, 487), (478, 498), (481, 498), (485, 498), (497, 487), (503, 455), (508, 855), (514, 505), (517, 430),
    (522, 555), (530, 525), (534, 548), (547, 536), (552, 436), (553, 444), (558, 536), (559, 548), (563, 591),
    (566, 606), (573, 569), (577, 591), (589, 579), (594, 350), (604, 598), (605, 354), (609, 579), (610, 591),
    (616, 935), (622, 941), (638, 946), (644, 952), (671, 957), (677, 963), (693, 968), (699, 974), (726, 979),
    (732, 985), (748, 990), (754, 996), (782, 790), (796, 925), (808, 930), (846, 1010), (854, 1010), (859, 1010),
    (864, 1010), (869, 1010), (874, 1010), (879, 1010), (884, 1010), (889, 1010), (894, 1010), (899, 1010),
    (904, 1010), (909, 1010), (914, 1010), (919, 1010), (924, 1010), (929, 1010), (934, 1010), (940, 1010),
    (945, 1010), (951, 1010), (956, 1010), (962, 1010), (967, 1010), (973, 1010), (978, 1010), (984, 1010),
    (989, 1010), (995, 1010), (1000, 1010), (1003, 1007)]

/-- The cut directives: the main line's, the branches'. -/
def cutsA : List Nat := cutsM ++ cutsB ++ cutsL ++ [790]

sym_walk wEntry := run code jt cutsA entry.i entry.S

sym_walk wC1 := run code jt cutsA c1.i c1.S

sym_walk wC2 := run code jt cutsA c2.i c2.S

/-- A leaf's `&str`s `ns` (label, length) on the frame from `on`. -/
def strsAt (Sy : SState) (on : Nat) (ns : List (Label × Nat)) : Bool :=
  (List.range ns.length).all fun i =>
    wrote Sy 0 (on + 16 * i) (.label (ns.getD i ("", 0)).1) && wrote Sy 0 (on + 8 + 16 * i) (.lit (ns.getD i ("", 0)).2)

/-- The first `cols`' names (label, length): `pc`, `fp`, `o_a`, `o_b`, `o_c`, `cnt_a`, `cnt_b`, `cnt_c`, `cnt_bc`. -/
def names9 : List (Label × Nat) :=
  [(".Lanon.94652743c5a109e45c8ff487e7f2c5e1.217", 2), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.218", 2),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.239", 3), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.240", 3),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.225", 3), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.241", 5),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.242", 5), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.232", 5),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.220", 6)]

/-- `va`'s names. -/
def namesA : List (Label × Nat) :=
  [(".Lanon.94652743c5a109e45c8ff487e7f2c5e1.243", 4), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.244", 4),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.245", 4)]

/-- `vb`'s names. -/
def namesB : List (Label × Nat) :=
  [(".Lanon.94652743c5a109e45c8ff487e7f2c5e1.246", 4), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.247", 4),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.248", 4)]

/-- `cols`' arguments: RDI the frame's `o`, RSI the names at the frame's 216, RDX and RCX `ARITH_COLUMNS`. -/
def colsRegs (Sy : SState) (o : Nat) (ns : List (Label × Nat)) : Bool :=
  Sy.reg .rsp == some (.ptr 0 0) && Sy.reg .rdi == some (.ptr 0 o) && Sy.reg .rsi == some (.ptr 0 216) &&
    Sy.reg .rdx == some (.label arithColumnsLabel) && Sy.reg .rcx == some (.lit 15) && strsAt Sy 216 ns

theorem entry_regs : colsRegs wEntry.S0 144 names9 = true := by decide +kernel

/-- **The first `cols`**, from the entry to `c1`: its nine words the ghosts 31 to 39. -/
theorem entry_call :
    callOk2 [] [] (colsResAt 144 9 31) entry c1 9 wEntry.S0 [(0, 0, 688)] [(0, 144, 216)] [] = true := by
  decide +kernel

theorem c1_regs : colsRegs wC1.S0 512 namesA = true := by decide +kernel

/-- **`cols(.., va)`**, from `c1` to `c2`: the ghosts 40 to 42. -/
theorem c1_call : callOk2 [] [] (colsResAt 512 3 40) c1 c2 9 wC1.S0 [(0, 0, 688)] [(0, 512, 536)] [] = true := by
  decide +kernel

theorem c2_regs : colsRegs wC2.S0 536 namesB = true := by decide +kernel

/-- **`cols(.., vb)`**, from `c2` to `c3`: the ghosts 43 to 45. -/
theorem c2_call : callOk2 [] [] (colsResAt 536 3 43) c2 c3 9 wC2.S0 [(0, 0, 688)] [(0, 536, 560)] [] = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Arith
