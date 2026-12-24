module

public import ProverAsm.Commit.X64.RunLayers.Driver.Cuts
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.RunLayers.Driver.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64RunLayers

/-!
# `run_layers`' driver: the walks to the layers' loop and from its head

`wE` the prologue to `c8`; `w8` the copy of `src` when no layer runs (`memcpy`, or the length check's panic)
to `c27`; `w27` to the loop head `c44` or the return; `w44` from the head to each sweep's loop, or, with no
live row, on to the next head or the return.
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers

set_option Elab.async false

@[expose] public section

sym_walk wE := run code jt cuts entry.i entry.S
sym_walk w8 := run code jt cuts c8.i c8.S
sym_walk w27 := run code jt cuts c27.i c27.S
sym_walk w44 := run code jt cuts c44.i c44.S

theorem eE : edgeOkF 19 [(19, .ptr 0 232)] entry c8 2 wE.S0 [(0, 0, 224)] = true := by decide +kernel
theorem e8 : edgeOkF 20 [(20, .load 2 8 8)] c8 c27 3 w8.S0 [(0, 0, 224)] = true := by decide +kernel
theorem e8c : callOk2 [(20, .load 2 8 8)] [] [] c8 c27 3 w8.S2 [(0, 0, 224)] [] [] = true := by decide +kernel
/-- `w8`'s call of `memcpy`: the buffer from the source, `8 len` bytes, RSP at the frame's base. -/
theorem r8c : w8.S2.reg .rsp = some (.ptr 0 0) ∧ w8.S2.reg .rdi = some (.var 4) ∧ w8.S2.reg .rsi = some (.var 2) ∧
    w8.S2.reg .rdx = some (.bin .mul .W64 (.var 3) (.lit 8)) := by decide +kernel
theorem x27 : exitOk 224 c27.toCut w27.S0 (.var 16) [(0, 0, 224)] = true := by decide +kernel
theorem e27 : edgeOkF 21 [(21, .var 2)] c27 c44 3 w27.S1 [(0, 0, 224)] = true := by
  decide +kernel

/-- `w44`'s leaves, in order: radix 4 every block (`c261`); radix 4, no live row: the return, the head;
radix 4 live (`c173`); a lone layer every block (`c275`); no live row: the return, the head; live
(`c229`); radix 8 every block (`c250`); no live row: the return, the head; live (`c117`). -/
theorem x44a : exitOk 224 c44.toCut w44.S1 (.var 16) [(0, 0, 224)] = true := by decide +kernel
theorem x44b : exitOk 224 c44.toCut w44.S5 (.var 16) [(0, 0, 224)] = true := by decide +kernel
theorem x44c : exitOk 224 c44.toCut w44.S9 (.var 16) [(0, 0, 224)] = true := by decide +kernel
theorem e44a : edgeOkF 20 (σAll 2) c44 c261 3 w44.S0 [(0, 0, 224)] = true := by decide +kernel
theorem e44b : edgeOkF 20 (σNext 2) c44 c44 3 w44.S2 [(0, 0, 224)] = true := by decide +kernel
theorem e44c : edgeOkF 20 (σLive 2) c44 c173 3 w44.S3 [(0, 0, 224)] = true := by decide +kernel
theorem e44d : edgeOkF 20 (σAll 1) c44 c275 3 w44.S4 [(0, 0, 224)] = true := by decide +kernel
theorem e44e : edgeOkF 20 (σNext 1) c44 c44 3 w44.S6 [(0, 0, 224)] = true := by decide +kernel
theorem e44f : edgeOkF 20 (σLive 1) c44 c229 3 w44.S7 [(0, 0, 224)] = true := by decide +kernel
theorem e44g : edgeOkF 20 (σAll 3) c44 c250 3 w44.S8 [(0, 0, 224)] = true := by decide +kernel
theorem e44h : edgeOkF 20 (σNext 3) c44 c44 3 w44.S10 [(0, 0, 224)] = true := by decide +kernel
theorem e44i : edgeOkF 20 (σLive 3) c44 c117 3 w44.S11 [(0, 0, 224)] = true := by decide +kernel

/-- The edges' dirty ranges, covered. -/
theorem v44a : (c44.dirty ++ [(0, 0, 224)]).all (covered (σAll 2) [] c44 c261) = true := by decide +kernel
theorem v44b : (c44.dirty ++ [(0, 0, 224)]).all (covered (σNext 2) [] c44 c44) = true := by decide +kernel
theorem v44c : (c44.dirty ++ [(0, 0, 224)]).all (covered (σLive 2) [] c44 c173) = true := by decide +kernel
theorem v44d : (c44.dirty ++ [(0, 0, 224)]).all (covered (σAll 1) [] c44 c275) = true := by decide +kernel
theorem v44e : (c44.dirty ++ [(0, 0, 224)]).all (covered (σNext 1) [] c44 c44) = true := by decide +kernel
theorem v44f : (c44.dirty ++ [(0, 0, 224)]).all (covered (σLive 1) [] c44 c229) = true := by decide +kernel
theorem v44g : (c44.dirty ++ [(0, 0, 224)]).all (covered (σAll 3) [] c44 c250) = true := by decide +kernel
theorem v44h : (c44.dirty ++ [(0, 0, 224)]).all (covered (σNext 3) [] c44 c44) = true := by decide +kernel
theorem v44i : (c44.dirty ++ [(0, 0, 224)]).all (covered (σLive 3) [] c44 c117) = true := by decide +kernel

end

end ProverAsm.Commit.X64.RunLayers.Driver
