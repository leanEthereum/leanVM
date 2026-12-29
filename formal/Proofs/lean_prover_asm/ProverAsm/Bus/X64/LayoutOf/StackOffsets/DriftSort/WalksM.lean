module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Div
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.StackOffsetsClosure0Closure05

/-!
# `drift::sort`'s walks: the merges, the push and the return

From the merge loop's head (`mh`, `mh2`) to a merge (`m51`) or the push (`ps`); a merge's `quicksort`s
of its unsorted runs (`qa`, `ql`, `qb`, `qr`) and the physical merge (`cp`): `memcpy` of the shorter
run into the scratch (`mc`), the merge from the end (`md`, `md1`) or from the start (`mu`, `mu1`) and
the last `memcpy` (`mf`); the push to the next run, the merge loop, the final `quicksort` or the
return (`x`). Every edge check is its own theorem, by the kernel on the walk's states.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05

set_option Elab.async false

@[expose] public section

sym_walk wMh := run code (jumpTable code) cuts mh.i mh.S

sym_walk wMh2 := run code (jumpTable code) cuts mh2.i mh2.S

sym_walk wM51 := run code (jumpTable code) cuts m51.i m51.S

sym_walk wQa := run code (jumpTable code) cuts qa.i qa.S

sym_walk wQl := run code (jumpTable code) cuts ql.i ql.S

sym_walk wQb := run code (jumpTable code) cuts qb.i qb.S

sym_walk wQr := run code (jumpTable code) cuts qr.i qr.S

sym_walk wCp := run code (jumpTable code) cuts cp.i cp.S

sym_walk wMc := run code (jumpTable code) cuts mc.i mc.S

sym_walk wMd := run code (jumpTable code) cuts md.i md.S

sym_walk wMd1 := run code (jumpTable code) cuts md1.i md1.S

sym_walk wMu := run code (jumpTable code) cuts mu.i mu.S

sym_walk wMu1 := run code (jumpTable code) cuts mu1.i mu1.S

sym_walk wMf := run code (jumpTable code) cuts mf.i mf.S

sym_walk wPs := run code (jumpTable code) cuts ps.i ps.S

sym_walk wX := run code (jumpTable code) cuts x.i x.S

/-- The physical merge's leaves may write the merge's three words (regions 4 to 6). -/
def clim3 : List (Nat × Nat × Nat) := [(4, 0, 8), (5, 0, 8), (6, 0, 8)]

/-- The push's depth byte `i`: the depth (49) at the stack's length (26), else as it was. -/
def pushB (i : Nat) : Sym :=
  .ite (.cmp .eq .W64 (.var 26) (.lit i)) (.un .trunc .W8 (.var 49)) (.load 0 (174 + i) 1)

/-- The push's run word `i`: the run (25) at the stack's length, else as it was. -/
def pushE (i : Nat) : Sym := .ite (.cmp .eq .W64 (.var 26) (.lit i)) (.var 25) (.load 0 (240 + 8 * i) 8)

/-- A leaf's writes to the run stack are the push's, on each of its `66` slots. -/
def PushW (Sy : SState) : Bool :=
  (List.range 66).all fun i => findWrite 0 (174 + i) Sy.mem == some (pushB i, 0) &&
    (List.range 8).all fun t => findWrite 0 (240 + 8 * i + t) Sy.mem == some (pushE i, t)

/-! ## The edges' checks -/

theorem okMhPs : edgeOkF 18 [] mh ps 4 wMh.S0 (writable mh) = true := by
  decide +kernel

theorem okMhMh2 : edgeOkF 18 σMh2 mh mh2 4 wMh.S1 (writable mh) = true := by
  decide +kernel

theorem okMh2M : edgeOkF 18 σM51 mh2 m51 4 wMh2.S0 (writable mh2) = true := by
  decide +kernel

theorem okMh2M1 : edgeOkF 18 σM51 mh2 m51 4 wMh2.S1 (writable mh2) = true := by
  decide +kernel

theorem okMh2Mh : edgeOkF 18 (σJoin (.var 50)) mh2 mh 4 wMh2.S2 (writable mh2) = true := by
  decide +kernel

theorem okMh2Ps : edgeOkF 18 (σJoin (.lit 1)) mh2 ps 4 wMh2.S3 (writable mh2) = true := by
  decide +kernel

theorem okM51Qa : edgeOkF 18 σStart m51 qa 4 wM51.S0 (writable m51) = true := by
  decide +kernel

theorem okM51Qb : edgeOkF 18 σStart m51 qb 4 wM51.S1 (writable m51) = true := by
  decide +kernel

theorem okM51Cp : edgeOkF 18 σStart m51 cp 4 wM51.S2 (writable m51) = true := by
  decide +kernel

theorem okM51Ps : edgeOkF 18 (σMerged (.lit 1)) m51 ps 4 wM51.S3 (writable m51) = true := by
  decide +kernel

theorem okM51Mh : edgeOkF 18 (σMerged (.var 50)) m51 mh 4 wM51.S4 (writable m51) = true := by
  decide +kernel

theorem okQaQl : callOk2 [] [] [] qa ql 4 wQa.S0 (writable qa) [] [] = true := by
  decide +kernel

theorem okQbQr : callOk2 [] [] [] qb qr 4 wQb.S0 (writable qb) [] [] = true := by
  decide +kernel

theorem okQlCp : edgeOkF 18 [] ql cp 4 wQl.S0 (writable ql) = true := by
  decide +kernel

theorem okQlPs : edgeOkF 18 (σMerged (.lit 1)) ql ps 4 wQl.S1 (writable ql) = true := by
  decide +kernel

theorem okQlMh : edgeOkF 18 (σMerged (.var 50)) ql mh 4 wQl.S2 (writable ql) = true := by
  decide +kernel

theorem okQlQb : edgeOkF 18 [] ql qb 4 wQl.S3 (writable ql) = true := by
  decide +kernel

theorem okQrPs : edgeOkF 18 (σMerged (.lit 1)) qr ps 4 wQr.S0 (writable qr) = true := by
  decide +kernel

theorem okQrMh : edgeOkF 18 (σMerged (.var 50)) qr mh 4 wQr.S1 (writable qr) = true := by
  decide +kernel

theorem okQrCp : edgeOkF 18 [] qr cp 4 wQr.S2 (writable qr) = true := by
  decide +kernel

theorem okCpPs : edgeOkF 18 (σMerged (.lit 1)) cp ps 4 wCp.S0 (writable cp) = true := by
  decide +kernel

theorem okCpMh : edgeOkF 18 (σMerged (.var 50)) cp mh 4 wCp.S1 (writable cp) = true := by
  decide +kernel

theorem okCpMc : callOk2 σMc [] [] cp mc 4 wCp.S2 (writable cp) [] [] = true := by
  decide +kernel

theorem okMcMu : edgeOkF 18 σMu mc mu 4 wMc.S0 (writable mc) = true := by
  decide +kernel

theorem okMcMd : edgeOkF 18 σMd mc md 4 wMc.S1 (writable mc) = true := by
  decide +kernel

theorem okMdMd1 : edgeOkF 18 σMd1 md md1 7 wMd.S1 (writable md) = true := by
  decide +kernel

theorem okMd1Mf : callOk2 [] [] [] md1 mf 4 wMd1.S0 (writable md1) clim3 [] = true := by
  decide +kernel

theorem okMd1Md : edgeOkF 18 σMdN md1 md 4 wMd1.S1 (writable md1) = true := by
  decide +kernel

theorem okMd1Mf2 : callOk2 [] [] [] md1 mf 4 wMd1.S2 (writable md1) clim3 [] = true := by
  decide +kernel

theorem okMuMu1 : edgeOkF 18 σMu1 mu mu1 7 wMu.S1 (writable mu) = true := by
  decide +kernel

theorem okMu1Mf : callOk2 [] [] [] mu1 mf 4 wMu1.S0 (writable mu1) clim3 [] = true := by
  decide +kernel

theorem okMu1Mu : edgeOkF 18 σMuN mu1 mu 4 wMu1.S1 (writable mu1) = true := by
  decide +kernel

theorem okMu1Mf2 : callOk2 [] [] [] mu1 mf 4 wMu1.S2 (writable mu1) clim3 [] = true := by
  decide +kernel

theorem okMfPs : edgeOkF 18 (σMerged (.lit 1)) mf ps 4 wMf.S0 (writable mf) = true := by
  decide +kernel

theorem okMfMh : edgeOkF 18 (σMerged (.var 50)) mf mh 4 wMf.S1 (writable mf) = true := by
  decide +kernel

theorem okPsHd : edgeOkF 18 σPsHd ps hd 4 wPs.S0 (writable ps) = true := by
  decide +kernel

theorem okPsMh : edgeOkF 18 σPsEnd ps mh 4 wPs.S1 (writable ps) = true := by
  decide +kernel

theorem okPsPs : edgeOkF 18 σPsEnd ps ps 4 wPs.S2 (writable ps) = true := by
  decide +kernel

theorem okPsX : edgeOkF 18 [] ps x 1 wPs.S3 (writable ps) = true := by
  decide +kernel

theorem okPsQX : callOk2 [] [] [] ps x 1 wPs.S4 (writable ps) [] [] = true := by
  decide +kernel

theorem okXR : exitOk 816 x.toCut wX.S0 (.var 16) [] = true := by decide +kernel

/-- Every leaf of the push writes the run stack as the push. -/
theorem wPs_push : PushW wPs.S0 = true ∧ PushW wPs.S1 = true ∧ PushW wPs.S2 = true ∧
    PushW wPs.S3 = true ∧ PushW wPs.S4 = true := by
  decide +kernel

/-- `ilog2 (n | 1) xor 63` of the length `n` (ghost `j`), as the code computes it. -/
def lz63S (j : Nat) : Sym := .bin .xor .W32 (bsrS (.bin .or .W64 (.var j) (.lit 1)) (.reg .r8)) (.lit 63)

/-- A `quicksort`'s limit, `2 ilog2 (n | 1)`, as the code computes it: the final one's of `len`
(ghost 4), a merge's of a run's length (ghosts 52, 53). -/
def limS (j : Nat) : Sym := .bin .xor .W32 (.bin .add .W32 (lz63S j) (lz63S j)) (.lit 126)

/-- The final `quicksort`'s call: the closure `e` (R9 at the entry) in the frame's word 8, the stack
argument; RSP the frame's base; the limit; `v`, its length, the scratch, its length, no ancestor. -/
theorem wPs_call : (∀ t < 8, findWrite 0 (8 + t) wPs.S4.mem = some (.var 9, t)) ∧
    wPs.S4.reg .rsp = some (.ptr 0 0) ∧ wPs.S4.reg .r8 = some (limS 4) ∧ wPs.S4.reg .rdi = some (.var 5) ∧
    wPs.S4.reg .rsi = some (.var 4) ∧ wPs.S4.reg .rdx = some (.var 3) ∧ wPs.S4.reg .rcx = some (.var 2) ∧
    wPs.S4.reg .r9 = some (.lit 0) := by
  decide +kernel

/-- The merge loop's walks keep the run stack. -/
theorem wMerge_stack : StackKept wMh.S0 = true ∧ StackKept wMh.S1 = true ∧ StackKept wMh2.S0 = true ∧
    StackKept wMh2.S1 = true ∧ StackKept wMh2.S2 = true ∧ StackKept wMh2.S3 = true ∧
    StackKept wM51.S0 = true ∧ StackKept wM51.S1 = true ∧ StackKept wM51.S2 = true ∧
    StackKept wM51.S3 = true ∧ StackKept wM51.S4 = true ∧ StackKept wQa.S0 = true ∧
    StackKept wQb.S0 = true ∧ StackKept wQl.S0 = true ∧ StackKept wQl.S1 = true ∧
    StackKept wQl.S2 = true ∧ StackKept wQl.S3 = true ∧ StackKept wQr.S0 = true ∧
    StackKept wQr.S1 = true ∧ StackKept wQr.S2 = true ∧ StackKept wCp.S0 = true ∧
    StackKept wCp.S1 = true ∧ StackKept wCp.S2 = true ∧ StackKept wMc.S0 = true ∧
    StackKept wMc.S1 = true ∧ StackKept wMd.S1 = true ∧ StackKept wMd1.S0 = true ∧
    StackKept wMd1.S1 = true ∧ StackKept wMd1.S2 = true ∧ StackKept wMu.S1 = true ∧
    StackKept wMu1.S0 = true ∧ StackKept wMu1.S1 = true ∧ StackKept wMu1.S2 = true ∧
    StackKept wMf.S0 = true ∧ StackKept wMf.S1 = true := by
  decide +kernel

/-- The `quicksort` of a merge's left run: the closure `e` in the frame's word 8; RSP the frame's base;
the limit; the run, its length, the scratch, its length, no ancestor. -/
theorem wQa_call : (∀ t < 8, findWrite 0 (8 + t) wQa.S0.mem = some (.var 9, t)) ∧
    wQa.S0.reg .rsp = some (.ptr 0 0) ∧ wQa.S0.reg .r8 = some (limS 52) ∧ wQa.S0.reg .rdi = some (.var 55) ∧
    wQa.S0.reg .rsi = some (.var 52) ∧ wQa.S0.reg .rdx = some (.var 3) ∧ wQa.S0.reg .rcx = some (.var 2) ∧
    wQa.S0.reg .r9 = some (.lit 0) := by
  decide +kernel

/-- The `quicksort` of a merge's right run. -/
theorem wQb_call : (∀ t < 8, findWrite 0 (8 + t) wQb.S0.mem = some (.var 9, t)) ∧
    wQb.S0.reg .rsp = some (.ptr 0 0) ∧ wQb.S0.reg .r8 = some (limS 53) ∧
    wQb.S0.reg .rdi = some (add64 (.var 55) (.bin .mul .W64 (.var 52) (.lit 8))) ∧
    wQb.S0.reg .rsi = some (.var 53) ∧ wQb.S0.reg .rdx = some (.var 3) ∧ wQb.S0.reg .rcx = some (.var 2) ∧
    wQb.S0.reg .r9 = some (.lit 0) := by
  decide +kernel

/-- The `memcpy` of the shorter run into the scratch: RSP the frame's base; the scratch, the shorter
run's start, its bytes. -/
theorem wCp_call : wCp.S2.reg .rsp = some (.ptr 0 0) ∧ wCp.S2.reg .rdi = some (.var 3) ∧
    wCp.S2.reg .rsi = some (.ite (.and (.not (.cmp .ult .W64 (.var 52) (.var 53)))
      (.not (.cmp .eq .W64 (.var 52) (.var 53)))) (add64 (.var 55) (.bin .mul .W64 (.var 52) (.lit 8))) (.var 55)) ∧
    wCp.S2.reg .rdx = some (.bin .mul .W64 shortS (.lit 8)) := by
  decide +kernel


/-- The merge from the end's output word: the left run's (63) when `is_less` of the scratch's and the
left run's, else the scratch's (62). -/
def mdOut : Sym := .ite (.not (.cmp .eq .W8 (.bin .and .W8 mdFlag mdFlag) (.lit 0))) (.var 63) (.var 62)

/-- The merge from the start's output word: the right run's (62) when `is_less` of it and the
scratch's, else the scratch's (63). -/
def muOut : Sym := .ite (.not (.cmp .eq .W8 (.bin .and .W8 muFlag muFlag) (.lit 0))) (.var 62) (.var 63)

/-- The merge from the start's next scratch word and right run word. -/
def muR59 : Sym := add64 (.var 59) (.bin .mul .W64 (zx8 (notB (t32 muFlag))) (.lit 8))
def muR57 : Sym := add64 (.var 57) (.bin .mul .W64 (zx8 muFlag) (.lit 8))

/-- A merge step writes the frame and its output word (region 6). -/
def lim6 : List (Nat × Nat × Nat) := [(0, 0, 816), (6, 0, 8)]

/-- The merge from the end's steps: the output word, the writes within the frame and it. -/
theorem wMd1_out : (∀ t < 8, findWrite 6 t wMd1.S0.mem = some (mdOut, t)) ∧
    (∀ t < 8, findWrite 6 t wMd1.S1.mem = some (mdOut, t)) ∧ (∀ t < 8, findWrite 6 t wMd1.S2.mem = some (mdOut, t)) ∧
    writesWithin wMd1.S0 lim6 = true ∧ writesWithin wMd1.S1 lim6 = true ∧ writesWithin wMd1.S2 lim6 = true := by
  decide +kernel

/-- The merge from the start's steps. -/
theorem wMu1_out : (∀ t < 8, findWrite 6 t wMu1.S0.mem = some (muOut, t)) ∧
    (∀ t < 8, findWrite 6 t wMu1.S1.mem = some (muOut, t)) ∧ (∀ t < 8, findWrite 6 t wMu1.S2.mem = some (muOut, t)) ∧
    writesWithin wMu1.S0 lim6 = true ∧ writesWithin wMu1.S1 lim6 = true ∧ writesWithin wMu1.S2 lim6 = true := by
  decide +kernel

/-- The merge from the end's last `memcpy`: the scratch's rest to the left run's end. -/
theorem wMd1_call : wMd1.S0.reg .rsp = some (.ptr 0 0) ∧ wMd1.S0.reg .rdi = some mdRbp ∧
    wMd1.S0.reg .rsi = some (.var 3) ∧ wMd1.S0.reg .rdx = some (.bin .sub .W64 mdR13 (.var 3)) ∧
    wMd1.S2.reg .rsp = some (.ptr 0 0) ∧ wMd1.S2.reg .rdi = some mdRbp ∧
    wMd1.S2.reg .rsi = some (.var 3) ∧ wMd1.S2.reg .rdx = some (.bin .sub .W64 mdR13 (.var 3)) := by
  decide +kernel

/-- The merge from the start's last `memcpy`: the scratch's rest to the output. -/
theorem wMu1_call : wMu1.S0.reg .rsp = some (.ptr 0 0) ∧ wMu1.S0.reg .rdi = some (add64 (.lit 8) (.var 58)) ∧
    wMu1.S0.reg .rsi = some muR59 ∧ wMu1.S0.reg .rdx = some (.bin .sub .W64 (.var 60) muR59) ∧
    wMu1.S2.reg .rsp = some (.ptr 0 0) ∧ wMu1.S2.reg .rdi = some (add64 (.lit 8) (.var 58)) ∧
    wMu1.S2.reg .rsi = some muR59 ∧ wMu1.S2.reg .rdx = some (.bin .sub .W64 (.var 60) muR59) := by
  decide +kernel

/-- The merge's walks into a merge step write only the frame. -/
theorem wMerge_frame : writesWithin wMc.S0 [(0, 0, 816)] = true ∧ writesWithin wMc.S1 [(0, 0, 816)] = true ∧
    writesWithin wMd.S1 [(0, 0, 816)] = true ∧ writesWithin wMu.S1 [(0, 0, 816)] = true ∧
    writesWithin wMf.S0 [(0, 0, 816)] = true ∧ writesWithin wMf.S1 [(0, 0, 816)] = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
