module

public import X86.Pilot.NC3Walks
public meta import X86.Pilot.NC3Walks
public meta import X86.Code.F.New_call_b312df2e
public meta import X86.Sym

/-!
# `product::polynomial`'s pool task (`New_call_3`): the walks of the `map_sums`

`map_sums` number `v`'s head (298) to the call (`wA`: the maps from frame 184 and 176, the bits from RDX, `38400 -
8 v` words, stride 192, `block[64 v ..]` at frame `10984 + R12`); a `ud2` leaf on `RCX - 8 = -16` (`cA`). Back from
it (312, `wB`, the closure region 2 at frame word 88, `tasks[j]` region 3 at its address): on to the next (298) or,
after the last, `j < tasks.len` checked (a `ud2` leaf, `cT`), `splat(tasks[j])` stored at frame 224 (327).
-/

namespace X86.Pilot.NC3BodyS298Walks

open X86.Sym X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks

@[expose] public section

def SA0 : SState := fr []
def r15S : Sym := .bin .add .W64 (.reg .rcx) (.lit 18446744073709551608)
def cA : SBool := .cmp .eq .W64 r15S (.lit 18446744073709551600)

/-- `tasks[j]`'s address as the binary forms it. -/
def tkS : Sym := mkAdd64 (.load 2 16 8) (mkBin .mul .W64 (.bin .shl .W64 (.load 0 96 8) (.lit 4)) (.lit 1))

def SB0 : SState := ((fr [32, 16]).withAlias (.load 0 88 8) 2 0).withAlias tkS 3 0
/-- `splat(tasks[j])`. -/
def bcV : VSym := .un .low .W256 (.un .broadcast128 .W256 (.lanes4 (.load 3 0 8) (.load 3 8 8) (.lit 0) (.lit 0)))

def cV : SBool := .not (.cmp .eq .W64 (.reg .r12) (.lit 24576))
def cT : SBool := .not (.cmp .ult .W64 (.load 0 96 8) (.load 2 24 8))

end

end X86.Pilot.NC3BodyS298Walks
