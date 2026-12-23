module

public import ProverX64V3Clmul.Field.Powers.Contract
public import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Field.FieldPowers
public meta import Bridge.ProverX64V3Clmul.Code.Field.FieldPowers

namespace ProverX64V3Clmul.Field.Powers

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Field.FieldPowers

set_option Elab.async false

@[expose] public section

def gSpillLo : Nat := 0x6c77415a362d1b00
def gSpillHi : Nat := 0xc3d8eef59982b4af

def labs : List (Label × Nat) := gotLabs ["malloc"] ++ [(oneLabel, 4), (spillLabel, 16)]
def labWords : List Write :=
  gotWords 2 ["malloc"] ++ [⟨4, 0, 4, .lit 1⟩, ⟨5, 0, 8, .lit gSpillLo⟩, ⟨5, 8, 8, .lit gSpillHi⟩]

def entryC : Cut2 :=
  Cut2.entry 160 [(Reg64.rdi.idx, 24), (Reg64.rsi.idx, 24)] labs labWords 12 [2, 3, 4, 5]

def baseRs : List (Nat × Nat) :=
  [(17, 168), (Reg64.rdi.idx, 24), (Reg64.rsi.idx, 24), (18, 8), (19, 4), (20, 16)]

def keep : List (Reg64 × Sym) := [.rbp, .r12, .r13, .r15].map fun r => (r, .var r.idx)

def frameWords : List Write :=
  [⟨0, 160, 8, .var 16⟩, ⟨0, 112, 8, .var Reg64.rbx.idx⟩, ⟨0, 120, 8, .var Reg64.r12.idx⟩,
    ⟨0, 128, 8, .var Reg64.r13.idx⟩, ⟨0, 136, 8, .var Reg64.r14.idx⟩,
    ⟨0, 144, 8, .var Reg64.r15.idx⟩, ⟨0, 152, 8, .var Reg64.rbp.idx⟩]

def nS : Sym := .var Reg64.rdx.idx
def bufS : Sym := .var 21

def frameBounds : List (Sym × Nat) :=
  [alignFactAt 0 40 16, alignFactAt 0 56 16, alignFactAt 0 72 16, alignFactAt 0 88 16, alignFact 5 16]

def n24S : Sym :=
  .bin .add .W64 (.bin .mul .W64 nS (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 nS (.lit 8)) (.lit 2))

def labelWords : List Write :=
  gotWords 2 ["malloc"] ++ [⟨4, 0, 4, .lit 1⟩, ⟨5, 0, 8, .lit gSpillLo⟩, ⟨5, 8, 8, .lit gSpillHi⟩]

/-- Past the length check, before the allocation: the call returns to directive 22. -/
def pC : Cut2 where
  i := 12
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0), (.rdx, nS)] ++
    [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].map fun r ↦ (r, .var r.idx)
  words := frameWords ++ labelWords
  dirty := [(0, 0, 160)]
  labels := [(gotLabel "malloc", 3), (oneLabel, 4), (spillLabel, 5)]
  ro := [2, 3, 4, 5]
  ret := 22

def mC : Cut2 where
  i := 22
  ret := 134
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.rax, bufS), (.rbx, .ptr 1 0), (.r12, .ptr 2 0), (.r14, nS),
    (.r15, n24S), (.rbp, .var Reg64.rbp.idx), (.r13, .var Reg64.r13.idx)]
  words := frameWords ++ labelWords
  dirty := [(0, 0, 160)]
  labels := [(gotLabel "malloc", 3), (oneLabel, 4), (spillLabel, 5)]
  ro := [2, 3, 4, 5]

def xC : Cut2 where
  i := 36
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.rax, bufS), (.rbx, .ptr 1 0), (.r14, nS), (.rsi, .ptr 2 0)]
  words := [⟨0, 16, 8, nS⟩, ⟨0, 24, 8, bufS⟩, ⟨0, 32, 8, .lit 0⟩] ++ frameWords ++ gotWords 2 ["malloc"] ++
    [⟨4, 0, 4, .lit 1⟩, ⟨5, 0, 8, .lit gSpillLo⟩, ⟨5, 8, 8, .lit gSpillHi⟩]
  bounds := frameBounds
  dirty := [(0, 0, 160)]
  labels := [(gotLabel "malloc", 3), (oneLabel, 4), (spillLabel, 5)]
  ro := [2, 3, 4, 5]

/-- The x limbs: ghosts 22, 23, 24; p: 25, 26, 27; i: 28; 24 i: 29; element base 30. -/
def xw : List Write :=
  [⟨0, 88, 8, .var 22⟩, ⟨0, 96, 8, .var 23⟩, ⟨0, 72, 8, .var 24⟩,
    ⟨0, 80, 8, .bin .xor .W64 (.var 23) (.var 22)⟩,
    ⟨0, 56, 8, .bin .xor .W64 (.var 24) (.var 22)⟩, ⟨0, 64, 8, .bin .xor .W64 (.var 24) (.var 23)⟩]

def hC : Cut2 where
  i := 108
  ret := 113
  rs := baseRs ++ [(30, 24)]
  born := [6]
  regs := [(.rsp, .ptr 0 8), (.rax, bufS), (.rbx, .ptr 1 0), (.r14, nS), (.r15, .ptr 0 16),
    (.rbp, .var 27), (.r12, .var 29), (.r13, .var 28)]
  words := [⟨0, 16, 8, nS⟩, ⟨0, 24, 8, bufS⟩, ⟨0, 32, 8, .var 28⟩, ⟨0, 40, 8, .var 25⟩,
    ⟨0, 48, 8, .var 26⟩] ++ xw ++ frameWords ++ gotWords 2 ["malloc"] ++
    [⟨4, 0, 4, .lit 1⟩, ⟨5, 0, 8, .lit gSpillLo⟩, ⟨5, 8, 8, .lit gSpillHi⟩]
  bounds := frameBounds
  aliases := [(.bin .add .W64 bufS (.var 29), 6, 0)]
  dirty := [(0, 0, 160)]
  labels := [(gotLabel "malloc", 3), (oneLabel, 4), (spillLabel, 5)]
  ro := [2, 3, 4, 5]

/-- The carry-less products of the body, low (`.clmul`) or high (`.clmulhi`) qword, of `a` and `b`. -/
def cl (op : BinOp) (a b : Sym) : Sym := .bin op .W64 a b

def xr (a b : Sym) : Sym := .bin .xor .W64 a b

/-- `d0`'s qword (`op`), `d1`'s, `d2`'s, as the executor leaves them in XMM3/XMM0, XMM2. -/
def d0T (op : BinOp) : Sym :=
  xr (xr (cl op (.var 27) (.var 24)) (cl op (.var 26) (.var 23)))
    (xr (cl op (xr (.var 27) (.var 26)) (xr (.var 24) (.var 23))) (cl op (.var 25) (.var 22)))
def d1T (op : BinOp) : Sym :=
  xr (cl op (xr (.var 25) (.var 26)) (xr (.var 23) (.var 22)))
    (xr (cl op (xr (.var 27) (.var 26)) (xr (.var 24) (.var 23))) (cl op (.var 25) (.var 22)))
def d2T (op : BinOp) : Sym :=
  xr (xr (cl op (.var 25) (.var 22)) (cl op (.var 26) (.var 23)))
    (cl op (xr (.var 27) (.var 25)) (xr (.var 24) (.var 22)))

def tableLanes : List Sym := [.lit gSpillLo, .lit gSpillHi]

def bodyRegs (r13 r12 : Sym) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rax, bufS), (.rbx, .ptr 1 0), (.r14, nS), (.r15, .ptr 0 16),
    (.rbp, .var 27), (.r12, r12), (.r13, r13)]

def sp (j : Nat) : Sym := shufLaneSym tableLanes [.bin .shr .W64 (.var 33) (.lit 60), .bin .shr .W64 (.var 34) (.lit 60)] j
def maskB : Sym := .bin .or .W64 (.un .trunc .W32 (.bin .shr .W64 (.var 36) (.lit 60)))
  (.bin .shl .W64 (.bin .shr .W64 (.bin .shr .W64 (.var 36) (.lit 60)) (.lit 32)) (.lit 32))
def tq (j : Nat) : Sym := shufLaneSym tableLanes [maskB, maskB] j

def i1S : Sym := .bin .add .W64 (.var 28) (.lit 1)

def aC : Cut2 :=
  { hC with
    i := 85
    regs := bodyRegs i1S (.var 29)
    vregs := [(.mm1, [.bin .shr .W64 (.var 33) (.lit 60), .bin .shr .W64 (.var 34) (.lit 60)]),
      (.mm3, [.var 31, .var 32]), (.mm0, [.var 33, .var 34]), (.mm2, [.var 35, .var 36]),
      (.mm4, tableLanes)]
    words := [⟨0, 16, 8, nS⟩, ⟨0, 24, 8, bufS⟩, ⟨0, 32, 8, i1S⟩, ⟨0, 40, 8, .var 25⟩,
      ⟨0, 48, 8, .var 26⟩] ++ xw ++ frameWords ++ gotWords 2 ["malloc"] ++
      [⟨4, 0, 4, .lit 1⟩, ⟨5, 0, 8, .lit gSpillLo⟩, ⟨5, 8, 8, .lit gSpillHi⟩] }

def bC : Cut2 :=
  { aC with
    i := 95
    vregs := [(.mm0, [maskB, maskB]), (.mm2, [.var 35, .var 36]), (.mm4, tableLanes)]
    words := [⟨0, 16, 8, nS⟩, ⟨0, 24, 8, bufS⟩, ⟨0, 32, 8, i1S⟩, ⟨0, 40, 8, .var 37⟩,
      ⟨0, 48, 8, .var 38⟩] ++ xw ++ frameWords ++ gotWords 2 ["malloc"] ++
      [⟨4, 0, 4, .lit 1⟩, ⟨5, 0, 8, .lit gSpillLo⟩, ⟨5, 8, 8, .lit gSpillHi⟩] }

def zS (h : Sym) : Sym := .bin .xor .W64 (.bin .add .W64 h h) h
def cT (j : Nat) (lo hi : Sym) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 lo (sp j)) (.bin .shl .W64 (zS hi) (.lit 3))) (zS hi)
def c2T : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.var 35) (tq 0)) (.bin .mul .W64 (zS (.var 36)) (.lit 8)))
    (zS (.var 36))

end

sym_walk wEntry := run code (jumpTable code) [12] entryC.i entryC.S
sym_walk wP := run code (jumpTable code) [36] pC.i pC.S
sym_walk wM := run code (jumpTable code) [36] mC.i mC.S
sym_walk wX := run code (jumpTable code) [108] xC.i xC.S
sym_walk wH := run code (jumpTable code) [85, 108] hC.i hC.S
sym_walk wA := run code (jumpTable code) [95] aC.i aC.S
sym_walk wB := run code (jumpTable code) [108] bC.i bC.S

@[expose] public section

def lim0 : List (Nat × Nat × Nat) := [(0, 0, 160)]
def limE : List (Nat × Nat × Nat) := [(0, 0, 160), (6, 0, 24)]
def limO : List (Nat × Nat × Nat) := [(0, 0, 160), (1, 0, 24)]

def σX : List (Nat × Sym) :=
  [(22, .load 2 0 8), (23, .load 2 8 8), (24, .load 2 16 8), (25, .lit 1), (26, .lit 0), (27, .lit 0),
    (28, .lit 0), (29, .lit 0), (30, bufS)]
def σA : List (Nat × Sym) :=
  [(31, d0T .clmul), (32, d1T .clmul), (33, d0T .clmulhi), (34, d1T .clmulhi), (35, d2T .clmul),
    (36, d2T .clmulhi)]
def σB : List (Nat × Sym) := [(37, cT 0 (.var 31) (.var 33)), (38, cT 1 (.var 32) (.var 34))]
def i24S : Sym := .bin .add .W64 (.lit 24) (.var 29)
def σH : List (Nat × Sym) :=
  [(25, .var 37), (26, .var 38), (27, c2T), (28, i1S), (29, i24S), (30, .bin .add .W64 bufS i24S)]

end

/-! ## The walks' leaves at the next cut

The leaf states are definitions of this module (`sym_walk`), so the checks on them are here. -/

public section

theorem ok_wEntry : edgeOkF 18 [] entryC pC 6 wEntry.S0 lim0 = true ∧
    (entryC.dirty ++ lim0).all (covered [] [] entryC pC) = true := by heavy_decide

theorem ok_wP_malloc : callOk2 [] [(.rax, 21)] [] pC mC 6 wP.S2 lim0 [] [] = true ∧
    writesWithin wP.S2 lim0 = true ∧
    (pC.dirty ++ lim0 ++ []).all (covered [] (exOf [(.rax, 21)] []) pC mC) = true ∧
    wP.S2.reg .rdi = some n24S ∧ wP.S2.reg .rsp = some (.ptr 0 0) := by heavy_decide

theorem ok_wP_ret : exitOk 160 pC.toCut wP.S0 (.var 16) limO = true ∧
    wP.S0.mem = [⟨1, 8, 8, .lit 8⟩, ⟨1, 0, 8, .lit 0⟩, ⟨1, 16, 8, .lit 0⟩, ⟨0, 32, 8, .lit 0⟩,
      ⟨0, 24, 8, .lit 8⟩, ⟨0, 16, 8, .lit 0⟩] := by
  heavy_decide


theorem ok_wM : edgeOkF 18 [] mC xC 6 wM.S2 lim0 = true ∧
    (mC.dirty ++ lim0).all (covered [] [] mC xC) = true := by heavy_decide

theorem ok_wX : edgeOkF 18 σX xC hC 6 wX.S0 lim0 = true ∧
    (xC.dirty ++ lim0).all (covered σX [] xC hC) = true := by heavy_decide

theorem ok_wH : edgeOkF 18 σA hC aC 7 wH.S0 limE = true ∧
    (hC.dirty ++ lim0).all (covered σA [] hC aC) = true ∧
    wH.S0.mem = [⟨0, 32, 8, i1S⟩, ⟨6, 16, 8, .var 27⟩, ⟨6, 8, 8, .var 26⟩, ⟨6, 0, 8, .var 25⟩] := by
  heavy_decide

theorem ok_wA : edgeOkF 18 σB aC bC 7 wA.S0 lim0 = true ∧
    (aC.dirty ++ lim0).all (covered σB [] aC bC) = true := by heavy_decide

theorem ok_wB : edgeOkF 18 σH bC hC 6 wB.S1 lim0 = true ∧
    (bC.dirty ++ lim0).all (covered σH [] bC hC) = true ∧
    exitOk 160 bC.toCut wB.S0 (.var 16) limO = true ∧
    wB.S0.mem = [⟨1, 8, 8, bufS⟩, ⟨1, 0, 8, nS⟩, ⟨1, 16, 8, i1S⟩] := by heavy_decide

end

end ProverX64V3Clmul.Field.Powers
