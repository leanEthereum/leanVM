module

public import X86.Auto.WrCuts824
public meta import X86.Auto.WrCuts824

/-!
# `Source::write` (frame `824`): the padding block's cuts

At the padding's element read (`iP`), RAX is `56 segment` as the binary computes it (`rax40`, the walk's own term,
ghost 40): the padding a heap range, its element `padding + 56 segment` carved (41), back from `memcpy`, the element
carved again (42) for the values.
-/

namespace X86.Auto.Wr824

open X86 X86.Sym X86.Cfg X86.Code.F.Write_125463c8

@[expose] public section

/-- RAX at the padding's element read, from the header's carve. -/
def rax40 : Sym := ((((runU code jumps stops cHC.i (alS 5 cHC.toCut2.S)).getD []).find? (·.stop == .at iP)).bind
  (·.S.reg .rax)).getD (.lit 0)

def peX : Sym := add (.var 38) (.var 40)

def skP : Skel := { sk with cuts := sk.cuts ++ [.stop iP (some [layH, hdrH]) [(40, rax40), (38, .load 2 32 8)],
  .heapAdd 22 padH,
  .carve 23 41 peX 56 2,
  .call 24 [],
  .carve 25 42 peX 56 2] }

auto_cuts_from [cP, cPA, cPC, cMc, cMcC] :=
    ((X86.Auto.autoCutsW skP [cF, cB, cT, cO, cI, cIL, cMu, cRd, cRC, cL, cW, cLA, cLC, cH, cHA, cHC, cMs, cS, cSC,
      cSt, cRw]).drop 21)

end

end X86.Auto.Wr824
