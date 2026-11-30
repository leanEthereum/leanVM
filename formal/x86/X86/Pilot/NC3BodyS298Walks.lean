module

public import X86.Pilot.NC3Walks
public meta import X86.Pilot.NC3Walks
public meta import X86.Code.F.New_call_3
public meta import X86.Sym

/-!
# `product::polynomial`'s pool task (`New_call_3`): the walks of the `map_sums`

`map_sums` number `v`'s head (298) to the call (`wA`: the maps from frame 184 and 176, the bits from RDX, `38400 -
8 v` words, stride 192, `block[64 v ..]` at frame `10984 + R12`); a `ud2` leaf on `RCX - 8 = -16` (`cA`). Back from
it (312, `wB`, the closure region 2 at frame word 88, `tasks[j]` region 3 at its address): on to the next (298) or,
after the last, `j < tasks.len` checked (a `ud2` leaf, `cT`), `splat(tasks[j])` stored at frame 224 (327).
-/

namespace X86.Pilot.NC3BodyS298Walks

open X86.Sym X86.Code.F.New_call_3 X86.Pilot.NC3Walks

@[expose] public section

def SA0 : SState := fr []
sym_walk wA := run code jumps [] 298 SA0

def r15S : Sym := .bin .add .W64 (.reg .rcx) (.lit 18446744073709551608)
def cA : SBool := .cmp .eq .W64 r15S (.lit 18446744073709551600)

theorem wA_ok : (wA.S0.reg .r15 == some r15S && callOk wA.S1 && wA.S1.reg .rdi == some (.load 0 184 8) &&
    wA.S1.reg .rsi == some (.load 0 176 8) && wA.S1.reg .r8 == some (.lit 192) &&
    wA.S1.reg .r9 == some (.bin .add .W64 (.lit 10952) (.bin .add .W64 (.ptr 0 32) (.reg .r12))) &&
    wA.S1.reg .r12 == some (.bin .add .W64 (.lit 1024) (.reg .r12)) && wA.S1.reg .r15 == some r15S &&
    kp wA.S1 [.rbx, .r13, .r14, .rdx, .rcx] &&
    loadSym wA.S1.mem 0 224 8 == .bin .add .W64 (.reg .rdx) (.lit 64) &&
    writesWithin wA.S1 [(0, 24, 32), (0, 224, 232)] && wA.S1.regions == [35584, 56]) = true := by decide +kernel

/-- `tasks[j]`'s address as the binary forms it. -/
def tkS : Sym := mkAdd64 (.load 2 16 8) (mkBin .mul .W64 (.bin .shl .W64 (.load 0 96 8) (.lit 4)) (.lit 1))

def SB0 : SState := ((fr [32, 16]).withAlias (.load 0 88 8) 2 0).withAlias tkS 3 0
sym_walk wB := run code jumps [298, 327] 312 SB0

/-- `splat(tasks[j])`. -/
def bcV : VSym := .un .low .W256 (.un .broadcast128 .W256 (.lanes4 (.load 3 0 8) (.load 3 8 8) (.lit 0) (.lit 0)))

def cV : SBool := .not (.cmp .eq .W64 (.reg .r12) (.lit 24576))
def cT : SBool := .not (.cmp .ult .W64 (.load 0 96 8) (.load 2 24 8))

theorem wB_ok : (frOk wB.S0 && wB.S0.reg .rcx == some (.reg .r15) && wB.S0.reg .rdx == some (.load 0 224 8) &&
    kp wB.S0 [.rbx, .r12, .r13, .r14] && writesWithin wB.S0 [] && wB.S0.regions == [35584, 56, 32, 16] &&
    frOk wB.S2 && wB.S2.reg .r12 == some (.lit 0) && wB.S2.reg .r15 == some (.load 0 80 8) &&
    kp wB.S2 [.rbx, .r13, .r14] &&
    (List.range 4).all (fun t => loadSym wB.S2.mem 0 (224 + 8 * t) 8 == .vlane bcV t) &&
    writesWithin wB.S2 [(0, 224, 256)] && wB.S2.regions == [35584, 56, 32, 16]) = true := by decide +kernel

end

end X86.Pilot.NC3BodyS298Walks
