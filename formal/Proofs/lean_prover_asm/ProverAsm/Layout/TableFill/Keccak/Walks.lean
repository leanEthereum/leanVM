module

public import ProverAsm.Layout.TableFill.Keccak.Loops
public meta import ProverAsm.Layout.TableFill.Keccak.Loops
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill4
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableFill4
public import ProverAsm.Layout.TableFill.Set.Cuts

/-!
# `KeccakTable::fill`: the walks between the loops (`Layout.TableFill.Keccak.Cuts`)

The entry's walk through the stack probe to the head (`wE`), the head's to the windows' checks' first turn (`wH`),
the checks' last turn to the array's copy (`wK`), the copy's return to the padding block's first turn (`wM1`), the
block's last turn to its copy (`wP`), the copy's return to `__tls_get_addr` (`wM2`), the dispatch's end to the return
(`wD`).
-/

namespace ProverAsm.Layout.TableFill.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.TableFill4 (code)
open ProverAsm.Bus.X64.LayoutTables (wrote)

set_option Elab.async false

@[expose] public section

/-- The head's new ghosts: the height, the table's rows' count. -/
def σH : List (Nat × Sym) := [(60, .load 1 88 8), (61, .load 8 0 8)]

/-- The padding block's new ghost: the padding row's length. -/
def σM1 : List (Nat × Sym) := [(62, .load 1 16 8)]

/-- `__tls_get_addr`'s call's new ghost: the tasks' count. -/
def σT : List (Nat × Sym) := [(64, Set.tasksS)]

/-- The frame and `filled`. -/
def frF : List (Nat × Nat × Nat) := [(0, 0, O.fsz), (10, 0, 8)]

/-- The frame. -/
def fr : List (Nat × Nat × Nat) := [(0, 0, O.fsz)]

sym_walk wE := run code jt cuts entry.i entry.S
theorem wE_0 : edgeOk2 (σ1 O ++ []) entry head 8 wE.S0 fr = true := by decide +kernel
theorem wE_cov : fr.all (covered (σ1 O ++ []) [] entry head) = true := by decide +kernel

/-- Whether the column count (RCX at the entry) is `137`. -/
def rcxE : SBool := .cmp .eq .W64 (.var 2) (.lit 137)

/-- Whether the table's rows exceed the height. -/
def rowsS : SBool :=
  .and (.not (.cmp .ult .W64 (.load 8 0 8) (.load 1 88 8))) (.not (.cmp .eq .W64 (.load 8 0 8) (.load 1 88 8)))

/-- **A leaf of the head's walk**: the column count's `assert_failed` (290) under RCX not `137`, the rows' `panic_fmt`
(295) under the rows exceeding the height; or the checks' first turn. -/
def hLeafOk (lf : Leaf) : Bool :=
  (lf.stop == .at 290 && WinSite.condOk lf.conds rcxE false) ||
    (lf.stop == .at 295 && WinSite.condOk lf.conds rowsS true) ||
    (lf.stop == .at 43 && edgeOk2 σH head (cK 0) 11 lf.S fr && (head.dirty ++ fr).all (covered σH [] head (cK 0)))

sym_walk wH := run code jt cuts head.i head.S
theorem wH_ok : (match run code jt cuts head.i head.S with
    | some lv => lv.all hLeafOk
    | none => false) = true := by
  rw [wH]; decide +kernel

/-- The array's copy: `2192` bytes from `2272` to `80`. -/
def climK : List (Nat × Nat × Nat) := [(0, 80, 2272)]

/-- **A leaf of the checks' last turn**: the window's `assert_failed` under its tests; or `memcpy`'s call (RDI the
array's copy, RSI the array, RDX its bytes, RSP the frame's base), window `136`'s entry written as a turn's, its edge
to `cM1`. -/
def kLastOk (lf : Leaf) : Bool :=
  (lf.stop == .at 283 && WinSite.condOk lf.conds (cmpE 136) false && WinSite.condOk lf.conds (cmpZ 136) false) ||
    (lf.stop == .call "memcpy" 60 && callOk2 [] [] [] (cK 136) cM1 11 lf.S fr climK [] &&
      lf.S.reg .rdi == some (.ptr 0 80) && lf.S.reg .rsi == some (.ptr 0 2272) &&
      lf.S.reg .rdx == some (.lit 2192) && lf.S.reg .rsp == some (.ptr 0 0) &&
      writesWithin lf.S (limK 136 ++ [(0, 0, 8)]) &&
      ((WinSite.condOk lf.conds (cmpZ 136) true && wrote lf.S 0 (2272 + 16 * 136) (.lit 0)) ||
        (WinSite.condOk lf.conds (cmpZ 136) false && WinSite.condOk lf.conds (cmpE 136) true &&
          wrote lf.S 0 (2272 + 16 * 136) (.lit 1) && wrote lf.S 0 (2280 + 16 * 136) (.load 2 (16 * 136) 8))))

sym_walk wK := run code jt cuts (cK 136).i (cK 136).S
theorem wK_ok : (match run code jt cuts (cK 136).i (cK 136).S with
    | some lv => lv.all kLastOk
    | none => false) = true := by
  rw [wK]; decide +kernel
theorem wK_cov : ((cK 136).dirty ++ fr ++ climK).all (covered [] [] (cK 136) cM1) = true := by decide +kernel

sym_walk wM1 := run code jt cuts cM1.i cM1.S
theorem wM1_0 : edgeOk2 σM1 cM1 (cP 0) 11 wM1.S0 frF = true := by decide +kernel
theorem wM1_lim : writesWithin wM1.S0 [(10, 0, 8)] = true := by decide +kernel
theorem wM1_cov : (cM1.dirty ++ frF).all (covered σM1 [] cM1 (cP 0)) = true := by decide +kernel

/-- The padding block's copy: `35072` bytes from `2272` to `37344`. -/
def climP : List (Nat × Nat × Nat) := [(0, 37344, 72416)]

/-- **A leaf of the padding block's last turn**: the padding row's `panic_bounds_check` under its test; or `memcpy`'s
call (RDI the block's copy, RSI the block, RDX its bytes, RSP the frame's base), column `136` written as a turn's, its
edge to `cM2`. -/
def pLastOk (lf : Leaf) : Bool :=
  (lf.stop == .at 399 && WinSite.condOk lf.conds (padE 136) true) ||
    (lf.stop == .call "memcpy" 89 && callOk2 [] [] [] (cP 136) cM2 11 lf.S fr climP [] &&
      lf.S.reg .rdi == some (.ptr 0 37344) && lf.S.reg .rsi == some (.ptr 0 2272) &&
      lf.S.reg .rdx == some (.lit 35072) && lf.S.reg .rsp == some (.ptr 0 0) &&
      writesWithin lf.S (limP 136 ++ [(0, 0, 8)]) &&
      (List.range 32).all (fun t => wrote lf.S 0 (2272 + 256 * 136 + 8 * t) (.load 9 (8 * 136) 8)))

sym_walk wP := run code jt cuts (cP 136).i (cP 136).S
theorem wP_ok : (match run code jt cuts (cP 136).i (cP 136).S with
    | some lv => lv.all pLastOk
    | none => false) = true := by
  rw [wP]; decide +kernel
theorem wP_cov : ((cP 136).dirty ++ fr ++ climP).all (covered [] [] (cP 136) cM2) = true := by decide +kernel

sym_walk wM2 := run code jt cuts cM2.i cM2.S
theorem wM2_1 : callOk2 σT [(.rax, 63)] [] cM2 cT 11 wM2.S0 fr [] [] = true := by decide +kernel
theorem wM2_cov : (cM2.dirty ++ fr).all (covered σT [63] cM2 cT) = true := by decide +kernel
theorem wM2_lim : writesWithin wM2.S0 [(0, 0, 8), (0, 2272, 2312)] = true := by decide +kernel
theorem wM2_regs : wM2.S0.reg .rdi = some (.label ProverAsm.Runtime.inTaskTlsIndexLabel) ∧
    wM2.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

sym_walk wD := run code jt cuts cD.i cD.S
theorem wD_exit : exitOk O.fsz cD.toCut wD.S0 (.var 16) [] = true := by decide +kernel

end

end ProverAsm.Layout.TableFill.Keccak
