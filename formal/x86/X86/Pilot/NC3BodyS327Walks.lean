module

public import X86.Pilot.NC3Walks
public meta import X86.Pilot.NC3Walks
public meta import X86.Code.F.New_call_3
public meta import X86.Sym

/-!
# `product::polynomial`'s pool task (`New_call_3`): the walks of a sums chunk

Chunk `g`'s head (327, R12 `128 g` bounded) to `mul_unreduced` (`wC`): `block[8 g ..]` (frame `10984 + 128 g`, read
indexed) copied to frame 544, the weight (frame 224) four times to frame 320. Back from it (346, `wD`): the product
(frame 736) XORed into the sums' chunk `g` (region 2, at R15 plus `2 R12`, 32-byte aligned), on to the next chunk
(327) or, after the last, to the next task (67) or the fold's end (385).
-/

namespace X86.Pilot.NC3BodyS327Walks

open X86.Sym X86.Code.F.New_call_3 X86.Pilot.NC3Walks

@[expose] public section

def SC : SState := (fr []).withBound (.reg .r12) 24449
sym_walk wC := run code jumps [] 327 SC

theorem wC_ok : (callOk wC.S0 && wC.S0.reg .rdi == some (.ptr 0 736) && wC.S0.reg .rsi == some (.reg .r13) &&
    wC.S0.reg .rdx == some (.ptr 0 320) && kp wC.S0 [.rbx, .r12, .r13, .r14, .r15] &&
    (List.range 16).all (fun t => loadSym wC.S0.mem 0 (544 + 8 * t) 8 == .loadx 0 (10984 + 8 * t) (.reg .r12) 8) &&
    (List.range 16).all (fun t => loadSym wC.S0.mem 0 (320 + 8 * t) 8 == .load 0 (224 + 8 * (t % 4)) 8) &&
    writesWithin wC.S0 [(0, 24, 32), (0, 320, 448), (0, 544, 672)] && wC.S0.regions == [35584, 56]) = true := by
  decide +kernel

/-- The chunk's address as the binary forms it. -/
def chS : Sym := mkAdd64 (.reg .r15) (mkBin .mul .W64 (.reg .r12) (.lit 2))

def SD : SState := ((fr [256]).withAlias chS 2 0).withAlign 2 5
sym_walk wD := run code jumps [327, 67, 385] 346 SD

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

theorem wD_ok : (dOk wD.S0 && wD.S0.reg .r15 == some (.reg .r15) && dOk wD.S1 &&
    wD.S1.reg .rcx == some (.load 0 152 8) && wD.S1.reg .r15 == some (.load 0 160 8)) = true := by decide +kernel

end

end X86.Pilot.NC3BodyS327Walks
