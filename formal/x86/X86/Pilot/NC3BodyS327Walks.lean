module

public import X86.Pilot.NC3Walks
public meta import X86.Pilot.NC3Walks
public meta import X86.Code.F.New_call_b312df2e
public meta import X86.Sym

/-!
# `product::polynomial`'s pool task (`New_call_3`): the walks of a sums chunk

Chunk `g`'s head (327, R12 `128 g` bounded) to `mul_unreduced` (`wC`): `block[8 g ..]` (frame `10984 + 128 g`, read
indexed) copied to frame 544, the weight (frame 224) four times to frame 320. Back from it (346, `wD`): the product
(frame 736) XORed into the sums' chunk `g` (region 2, at R15 plus `2 R12`, 32-byte aligned), on to the next chunk
(327) or, after the last, to the next task (67) or the fold's end (385).
-/

namespace X86.Pilot.NC3BodyS327Walks

open X86.Sym X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks

@[expose] public section

def SC : SState := (fr []).withBound (.reg .r12) 24449
/-- The chunk's address as the binary forms it. -/
def chS : Sym := mkAdd64 (.reg .r15) (mkBin .mul .W64 (.reg .r12) (.lit 2))

def SD : SState := ((fr [256]).withAlias chS 2 0).withAlign 2 5
/-- `R12 + 128`, as the binary forms it. -/
def r12S : Sym := .bin .sub .W64 (.reg .r12) (.lit 18446744073709551488)
def cG : SBool := .not (.cmp .eq .W64 r12S (.lit 24576))
def cJ : SBool := .not (.cmp .eq .W64 (.load 0 152 8) (.load 0 144 8))

/-- Each leaf: the chunk XORed with the product, the frame unchanged. -/
def dOk (S : SState) : Bool :=
  frOk S && kp S [.rbx, .r13, .r14] && S.reg .r12 == some r12S &&
    (List.range 32).all (fun t =>
      loadSym S.mem 2 (8 * t) 8 == .bin .xor .W64 (.load 0 (736 + 8 * t) 8) (.load 2 (8 * t) 8)) &&
    writesWithin S [(2, 0, 256)] && S.regions == [35584, 56, 256]

end

end X86.Pilot.NC3BodyS327Walks
