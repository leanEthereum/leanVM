module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W8
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cuts

/-!
# `tables`' phase G: the walks from `gK`

The rest of `constraints` and `pair`: `zeros`' vector (the clone and the constant copied into its buffer), each
`[constant(SEP_CONSTRAINT)]` (a buffer from `malloc(24)` and a leaf, the edge after the leaf making it a record and
moving a header on the frame), the two `concat`s and `Flushes::pair`: each walk's leaves and their checks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wGK := run code jt cutsG gK.i gK.S

sym_walk wGV3 := run code jt cutsG gV3.i gV3.S

sym_walk wGM35 := run code jt cutsG gM35.i gM35.S

sym_walk wGB35 := run code jt cutsG gB35.i gB35.S

sym_walk wGM36 := run code jt cutsG gM36.i gM36.S

sym_walk wGB36 := run code jt cutsG gB36.i gB36.S

sym_walk wGV4 := run code jt cutsG gV4.i gV4.S

sym_walk wGC1 := run code jt cutsG gC1.i gC1.S

sym_walk wGM37 := run code jt cutsG gM37.i gM37.S

sym_walk wGB37 := run code jt cutsG gB37.i gB37.S

sym_walk wGM38 := run code jt cutsG gM38.i gM38.S

sym_walk wGB38 := run code jt cutsG gB38.i gB38.S

sym_walk wGV5 := run code jt cutsG gV5.i gV5.S

sym_walk wGC2 := run code jt cutsG gC2.i gC2.S

/-! ## `zeros` -/

/-- The ranges the leaf from `gK` writes: the frame and `zeros`' buffer. -/
def limZ : List (Nat × Nat × Nat) := [(0, 0, 2064), (10, 0, 48)]

/-- **`zeros` a record at the frame's 824**, from `gK` to `gV3`, which drops region 10. -/
theorem gK_edge : edgeOk2 [] gK gV3 10 wGK.S0 limZ = true := by decide +kernel

theorem gK_within : writesWithin wGK.S0 limZ = true := by decide +kernel

theorem gK_cov : (gK.dirty ++ limZ).all (coveredP [] [] gK gV3 10) = true := by decide +kernel

/-- `zeros`' header at the frame's 824: capacity `2`, the buffer, length `2`. -/
theorem gK_words :
    ([(⟨0, 824, 8, .lit 2⟩ : Write), ⟨0, 832, 8, .ptr 10 0⟩, ⟨0, 840, 8, .lit 2⟩]).all (hasWord gK wGK.S0) =
      true := by
  decide +kernel

/-- The clone (the frame's 408) and the constant (56) copied into the buffer, in that order. -/
theorem gK_copies : (copied wGK.S0 10 0 0 408 3 && copied wGK.S0 10 24 0 56 3) = true := by decide +kernel

theorem gK_writes :
    ((recsBC ++ [(56, 24), (408, 24), (848, 24)]).all fun q => untouched wGK.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## The first `[constant(SEP_CONSTRAINT)]` -/

theorem gV3_regs : wGV3.S0.reg .rsp = some (.ptr 0 0) ∧ wGV3.S0.reg .rdi = some (.lit 24) := by decide +kernel

theorem gV3_call : callOk2 [] [(.rax, 28)] [] gV3 gM35 10 wGV3.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem gV3_writes :
    ((recsBC ++ [(848, 24), (824, 24)]).all fun q => untouched wGV3.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem gM35_edge : edgeOk2 [] gM35 gB35 10 wGM35.S1 [] = true := by decide +kernel

theorem gM35_within : writesWithin wGM35.S1 [] = true := by decide +kernel

theorem gB35_regs : wGB35.S0.reg .rsp = some (.ptr 0 0) ∧ wGB35.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem gB35_call : callOk2 [] [(.rax, 49)] [] gB35 gM36 11 wGB35.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem gB35_writes :
    ((recsBC ++ [(848, 24), (824, 24)]).all fun q => untouched wGB35.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem gM36_edge : edgeOk2 [] gM36 gB36 11 wGM36.S1 [] = true := by decide +kernel

theorem gM36_within : writesWithin wGM36.S1 [] = true := by decide +kernel

/-- The ranges the leaf from `gB36` writes: the frame, the buffer and the leaf. -/
def limS : List (Nat × Nat × Nat) := [(0, 0, 2064), (10, 0, 24), (11, 0, 544)]

/-- The buffer's base, region 10's, the ghost 28 past the edge (R14 at `gV4`). -/
def σ28 : List (Nat × Sym) := [(28, .ptr 10 0)]

/-- The buffer's base, region 10's, the ghost 27 past the edge (R12 at `gV5`). -/
def σ27 : List (Nat × Sym) := [(27, .ptr 10 0)]

/-- `SEP_CONSTRAINT`'s limbs, `8`, `0`, `0`. -/
def sepL : Nat × Nat × Nat := (8, 0, 0)

/-- **`[constant(SEP_CONSTRAINT)]` a record at the frame's 200**, from `gB36` to `gV4`, which drops regions 10
and 11. -/
theorem gB36_edge : edgeOk2 σ28 gB36 gV4 10 wGB36.S0 limS = true := by decide +kernel

theorem gB36_within : writesWithin wGB36.S0 limS = true := by decide +kernel

theorem gB36_cov : (gB36.dirty ++ limS).all (coveredP σ28 [] gB36 gV4 10) = true := by decide +kernel

/-- The constant's leaf (region 11), its form the buffer's, the vector's header at the frame's 200. -/
theorem gB36_words :
    (formWr 10 0 11 ++ constW 11 sepL ++
      [(⟨0, 200, 8, .lit 1⟩ : Write), ⟨0, 208, 8, .ptr 10 0⟩, ⟨0, 216, 8, .lit 1⟩]).all
      (hasWord gB36 wGB36.S0) = true := by
  decide +kernel

theorem gB36_len : wroteLen wGB36.S0 11 = true := by decide +kernel

/-- The two forms' header moved from the frame's 848 to 224. -/
theorem gB36_moved : copied wGB36.S0 0 224 0 848 3 = true := by decide +kernel

theorem gB36_writes :
    ((recsBC ++ [(848, 24), (824, 24)]).all fun q => untouched wGB36.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## The first `concat` -/

/-- `concat`'s arguments: RDI the frame's 56, RSI the two vectors at the frame's 200. -/
theorem gV4_regs : wGV4.S0.reg .rsp = some (.ptr 0 0) ∧ wGV4.S0.reg .rdi = some (.ptr 0 56) ∧
    wGV4.S0.reg .rsi = some (.ptr 0 200) := by
  decide +kernel

/-- **`concat`**, from `gV4` to `gC1`. -/
theorem gV4_call : callOk2 [] [] [] gV4 gC1 10 wGV4.S0 [(0, 0, 2064)]
    ([(56, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem gV4_writes :
    ((recsBC ++ [(824, 24), (200, 24), (224, 24)]).all fun q => untouched wGV4.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## The second `[constant(SEP_CONSTRAINT)]` -/

theorem gC1_regs : wGC1.S0.reg .rsp = some (.ptr 0 0) ∧ wGC1.S0.reg .rdi = some (.lit 24) := by decide +kernel

theorem gC1_call : callOk2 [] [(.rax, 27)] [] gC1 gM37 10 wGC1.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem gC1_writes :
    ((recsBC ++ [(824, 24), (200, 24), (224, 24), (56, 24)]).all fun q => untouched wGC1.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem gM37_edge : edgeOk2 [] gM37 gB37 10 wGM37.S1 [] = true := by decide +kernel

theorem gM37_within : writesWithin wGM37.S1 [] = true := by decide +kernel

theorem gB37_regs : wGB37.S0.reg .rsp = some (.ptr 0 0) ∧ wGB37.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem gB37_call : callOk2 [] [(.rax, 49)] [] gB37 gM38 11 wGB37.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem gB37_writes :
    ((recsBC ++ [(824, 24), (200, 24), (224, 24), (56, 24)]).all fun q => untouched wGB37.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem gM38_edge : edgeOk2 [] gM38 gB38 11 wGM38.S1 [] = true := by decide +kernel

theorem gM38_within : writesWithin wGM38.S1 [] = true := by decide +kernel

/-- **`[constant(SEP_CONSTRAINT)]` a record at the frame's 408**, from `gB38` to `gV5`, which drops regions 10
and 11. -/
theorem gB38_edge : edgeOk2 σ27 gB38 gV5 10 wGB38.S0 limS = true := by decide +kernel

theorem gB38_within : writesWithin wGB38.S0 limS = true := by decide +kernel

theorem gB38_cov : (gB38.dirty ++ limS).all (coveredP σ27 [] gB38 gV5 10) = true := by decide +kernel

/-- The constant's leaf (region 11), its form the buffer's, the vector's header at the frame's 408. -/
theorem gB38_words :
    (formWr 10 0 11 ++ constW 11 sepL ++
      [(⟨0, 408, 8, .lit 1⟩ : Write), ⟨0, 416, 8, .ptr 10 0⟩, ⟨0, 424, 8, .lit 1⟩]).all
      (hasWord gB38 wGB38.S0) = true := by
  decide +kernel

theorem gB38_len : wroteLen wGB38.S0 11 = true := by decide +kernel

/-- `zeros`' header moved from the frame's 824 to 432. -/
theorem gB38_moved : copied wGB38.S0 0 432 0 824 3 = true := by decide +kernel

theorem gB38_writes :
    ((recsBC ++ [(824, 24), (200, 24), (224, 24), (56, 24)]).all fun q => untouched wGB38.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## The second `concat` and `pair` -/

/-- `concat`'s arguments: RDI the frame's 24, RSI the two vectors at the frame's 408. -/
theorem gV5_regs : wGV5.S0.reg .rsp = some (.ptr 0 0) ∧ wGV5.S0.reg .rdi = some (.ptr 0 24) ∧
    wGV5.S0.reg .rsi = some (.ptr 0 408) := by
  decide +kernel

/-- **`concat`**, from `gV5` to `gC2`. -/
theorem gV5_call : callOk2 [] [] [] gV5 gC2 10 wGV5.S0 [(0, 0, 2064)]
    ([(24, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem gV5_writes :
    ((recsBC ++ [(200, 24), (224, 24), (56, 24), (408, 24), (432, 24)]).all fun q =>
      untouched wGV5.S0 0 q.1 q.2) = true := by
  decide +kernel

/-- `pair`'s arguments: RDI JUMP's `Flushes` (the frame's 280), RSI and RDX the two concatenations (56, 24). -/
theorem gC2_regs : wGC2.S0.reg .rsp = some (.ptr 0 0) ∧ wGC2.S0.reg .rdi = some (.ptr 0 280) ∧
    wGC2.S0.reg .rsi = some (.ptr 0 56) ∧ wGC2.S0.reg .rdx = some (.ptr 0 24) := by
  decide +kernel

/-- **`Flushes::pair`**, from `gC2` to `gPr`. -/
theorem gC2_call : callOk2 [] [] [] gC2 gPr 10 wGC2.S0 [(0, 0, 2064)]
    ([(280, 48)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem gC2_writes :
    ((recsBC ++ [(200, 24), (224, 24), (56, 24), (408, 24), (432, 24), (24, 24)]).all fun q =>
      untouched wGC2.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## `gPr` as `dPair` -/

/-- **`gPr` is `dPair`**, the drops' entry: the same directive, G's label regions dropped. -/
theorem gPr_edge : edgeOk2 [] gPr dPair 7 gPr.S [] = true := by decide +kernel

theorem gPr_cov : (gPr.dirty ++ []).all (coveredP [] [] gPr dPair 10) = true := by decide +kernel

/-- The two `[constant(SEP_CONSTRAINT)]`s' buffers in their headers (ghosts 28 and 27). -/
theorem gPr_sep : sepW.all (hasWord gPr gPr.S) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
