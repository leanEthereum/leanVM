module

public import X86.Auto.WrCutsP824
public import X86.Auto.WrRules
public meta import X86.Auto.WrCutsP824
public meta import X86.Sym

/-!
# `Source::write` (frame `824`): the walks

Each walk starts with the frame's base 32-byte aligned (`alS 5`); its leaves are folded (`alFold`) where the frame
pointer was masked (the entry's).
-/

namespace X86.Auto.Wr824

open X86 X86.Sym X86.Cfg X86.Code.F.Write_125463c8

@[expose] public section

auto_walk wE := run code jumps stops 0 (alS 5 cE.toCut2.S)
auto_walk wF := run code jumps stops cF.i (alS 5 cF.toCut2.S)
auto_walk wT := run code jumps stops cT.i (alS 5 cT.toCut2.S)
auto_walk wO := run code jumps stops cO.i (alS 5 cO.toCut2.S)
auto_walk wIL := run code jumps stops cIL.i (alS 5 cIL.toCut2.S)
auto_walk wMu := run code jumps stops cMu.i (alS 5 cMu.toCut2.S)
auto_walk wRC := run code jumps stops cRC.i (alS 5 cRC.toCut2.S)
auto_walk wLC := run code jumps stops cLC.i (alS 5 cLC.toCut2.S)
auto_walk wHC := run code jumps stops cHC.i (alS 5 cHC.toCut2.S)
auto_walk wMs := run code jumps stops cMs.i (alS 5 cMs.toCut2.S)
auto_walk wSC := run code jumps stops cSC.i (alS 5 cSC.toCut2.S)
auto_walk wSt := run code jumps stops cSt.i (alS 5 cSt.toCut2.S)
auto_walk wRw := run code jumps stops cRw.i (alS 5 cRw.toCut2.S)
auto_walk wPC := run code jumps stops cPC.i (alS 5 cPC.toCut2.S)
auto_walk wMcC := run code jumps stops cMcC.i (alS 5 cMcC.toCut2.S)

/-- The state of a walk's leaf stopping at `s` (the `n`th such). -/
def leafS (lv : List Leaf) (s : Stop) (n : Nat := 0) : SState :=
  ((lv.filter (·.stop == s))[n]?.map (·.S)).getD (init [] [])

/-- An edge's substitution into the head or stop `j` (skeleton index) from cut `s`, defining (`init` too) or not. -/
def σH (j s : Nat) (A : Cut2H) (d : Bool) : List (Nat × Sym) := (if d then skP.initOf j else []) ++ skP.keepσ j s A

/-- What `mul_unreduced`, `reduce`, and the other callees write in the frame: their output, the return slot, the
red zone of `memset`/`memcpy` and the stacks of `PackFold::rows` (frame bytes below 32). -/
def climMu : List (Nat × Nat × Nat) := [(0, 480, 736), (0, 24, 32)]
def climRd : List (Nat × Nat × Nat) := [(0, 224, 352), (0, 24, 32)]
def climLow : List (Nat × Nat × Nat) := [(0, 0, 32)]

theorem eOk : nextOkH skP.named cE cF (alFold (leafS wE.lv (.at 10))) = true := by decide +kernel
theorem bOk : nextOkH (σH 1 1 cF true) cF cB (leafS wF.lv (.at cB.i)) = true := by decide +kernel
theorem lOk0 : nextOkH (σH 9 1 cF true) cF cL (leafS wF.lv (.at cL.i)) = true := by decide +kernel
theorem tOk : nextOkH (σH 3 3 cT true) cT cO (leafS wT.lv (.at cO.i)) = true := by decide +kernel
theorem tRet : retOkW fsz cT (leafS wT.lv (.ret (.var 16))) (.var 16) [1] = true := by decide +kernel
theorem oOk : nextOkH (σH 4 4 cO true) cO cI (leafS wO.lv (.at cI.i)) = true := by decide +kernel
theorem iCarve : carveOk cI cIL 28 25728 1 loX = true := by decide +kernel
theorem muOk : callOkNV fsz cIL cMu wIL.S0 climMu = true := by decide +kernel
theorem rdOk : callOkNV fsz cMu cRd wMu.S0 climRd = true := by decide +kernel
theorem rCarve : carveOk cRd cRC 30 128 0 rwX = true := by decide +kernel
theorem backI : nextOkH (σH 4 9 cRC false) cRC cI (leafS wRC.lv (.at cI.i)) = true := by decide +kernel
theorem backO : nextOkH (σH 3 9 cRC false) cRC cO (leafS wRC.lv (.at cO.i)) = true := by decide +kernel
theorem rRet0 : retOkW fsz cRC (leafS wRC.lv (.ret (.var 16))) (.var 16) [1] = true := by decide +kernel
theorem rRet1 : retOkW fsz cRC (leafS wRC.lv (.ret (.var 16)) 1) (.var 16) [1] = true := by decide +kernel
theorem lCarve : carveOk cLA cLC 32 16 0 (.var 31) = true := by decide +kernel
theorem lOk : nextOkH (σH 13 13 cLC true) cLC cH (leafS wLC.lv (.at cH.i)) = true := by decide +kernel
theorem hCarve : carveOk cHA cHC 34 56 1 (.var 33) = true := by decide +kernel
theorem hRet : retOkW fsz cHC (leafS wHC.lv (.ret (.var 16))) (.var 16) [1] = true := by decide +kernel
theorem msOk : callOkNV fsz cHC cMs (leafS wHC.lv (.call "memset" cMs.i)) climLow = true := by decide +kernel
theorem msRet : retOkW fsz cMs (leafS wMs.lv (.ret (.var 16))) (.var 16) [1] = true := by decide +kernel
theorem sOk : nextOkH (σH 17 16 cHC true) cHC cS (leafS wHC.lv (.at cS.i)) = true := by decide +kernel
theorem sCarve : carveOk cS cSC 35 16 0 (.var 31) = true := by decide +kernel
theorem stOk : callOkNV fsz cSC cSt wSC.S0 climLow [(.rax, 36)] = true := by decide +kernel
theorem rwOk : callOkNV fsz cSt cRw wSt.S0 climLow = true := by decide +kernel
theorem rwRet : retOkW fsz cRw (leafS wRw.lv (.ret (.var 16))) (.var 16) [1] = true := by decide +kernel
theorem pOk : nextOkH (σH 21 16 cHC true) cHC cP (leafS wHC.lv (.at cP.i)) = true := by decide +kernel
theorem pCarve : carveOk cPA cPC 41 56 2 peX = true := by decide +kernel
theorem mcOk : callOkNV fsz cPC cMc (leafS wPC.lv (.call "memcpy" cMc.i)) climLow = true := by decide +kernel
theorem mcCarve : carveOk cMc cMcC 42 56 2 peX = true := by decide +kernel
theorem mcRet : retOkW fsz cMcC (leafS wMcC.lv (.ret (.var 16))) (.var 16) [1] = true := by decide +kernel

end

end X86.Auto.Wr824
