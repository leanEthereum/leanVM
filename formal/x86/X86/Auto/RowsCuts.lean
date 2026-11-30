module

public import X86.Auto.Cuts
public import X86.Code.F.Rows_f717d37b
public meta import X86.Code.F.Rows_f717d37b
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `PackFold::rows` (`Rows_f717d37b`): the cuts

The binary keeps `bytes` (`[[u64; 8]; 64]`) and `transpose_bytes`' output in its frame and indexes both by loop
counters, so the walks unroll the zeroing and copy loops (their heads are no cuts, `rowStops`) and the cuts sit where
every frame access is at a literal offset: the round's head `cH` (position `j`), back from `transpose_bytes` for chunk
`k` (`cT k`, `k < 4`), back from `map_sums` for each half (`cM 0`, `cM 1`); `out`'s chunk carved before each
`map_sums`. Named values: `self` (18), `block` (19), `out` (20) and its length (21), `j` (22), the rounds left (23),
`block + 64 j` (24), RBP's value at `cM 0` (25), `j + 64` (26), `out`'s chunk (27). The frame is 5288 bytes, its base
16-byte aligned and the calls' return address at 8: `bytes` at 64, `transpose_bytes`' output at 4192, the words at 24
(rounds left), 32, 40, 48 (`block`, `out`, its length), 56. The templates are written by hand: `auto_cuts` with
these stops (`Skel.stopList`, `align := 4`) locates neither the words 24 to 56 nor RBP and the `map_sums` cuts' RBX and
R14.
-/

namespace X86.Auto.Rows

open X86 X86.Sym X86.Cfg X86.Code.F.Rows_f717d37b

@[expose] public section

/-- The directives walks stop at: the round's head, back from each call. -/
def rowStops : List Nat := [20, 46, 90]

def fsz : Nat := 5288

/-- The saves and the return address. -/
def saves : List Write := [⟨0, 5240, 8, .var 1⟩, ⟨0, 5248, 8, .var 12⟩, ⟨0, 5256, 8, .var 13⟩, ⟨0, 5264, 8, .var 14⟩,
  ⟨0, 5272, 8, .var 15⟩, ⟨0, 5280, 8, .var 7⟩, ⟨0, 5288, 8, .var 16⟩]

/-- The frame's words: the rounds left, `block`, `out`, its length. -/
def args : List Write := [⟨0, 24, 8, .var 23⟩, ⟨0, 32, 8, .var 19⟩, ⟨0, 40, 8, .var 20⟩, ⟨0, 48, 8, .var 21⟩]

/-- `out`: `16 len` bytes. -/
def outH : Sym × Sym := (.var 20, .bin .shl .W64 (.var 21) (.lit 4))

def named : List (Nat × Sym) := [(18, .var 5), (19, .var 4), (20, .var 3), (21, .var 2)]

def cut (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (r : Nat) : Cut2H :=
  ⟨⟨⟨i, [(17, fsz + 8)], (.rsp, .ptr 0 16) :: regs, words ++ saves, [], r⟩, [(0, 0, fsz)], [], []⟩, [outH], []⟩

def cE : Cut2H := { toCut2 := Cut2.entry fsz [] [] [] }

/-- The round's head. -/
def cH : Cut2H := cut 20 [(.r12, .var 18), (.r13, .ptr 0 4192), (.r15, .var 22)] args 46

/-- Back from `transpose_bytes` for chunk `k`. -/
def cT (k : Nat) : Cut2H := cut 46 [(.rbx, .ptr 0 (72 + 16 * k)), (.rbp, .var 24), (.r12, .var 18),
  (.r13, .ptr 0 4192), (.r14, .lit (1024 * k)), (.r15, .var 22)] args (if k < 3 then 46 else 90)

/-- Back from `map_sums` for half `0` (`cM 0`) and `1` (`cM 1`). -/
def cM (h : Nat) : Cut2H := cut 90 [(.rbx, .var 21), (.rbp, if h = 0 then .var 25 else .lit 0), (.r12, .var 18),
  (.r13, .ptr 0 4192), (.r14, .var 20), (.r15, .var 22)] (args ++ [⟨0, 56, 8, .var 26⟩]) (if h = 0 then 90 else 0)

/-- `out`'s chunk for half `h`: `out + 16 (1600 h + j)`. -/
def chunkX (h : Nat) : Sym :=
  .bin .add .W64 (.var 20) (.bin .mul .W64 (.bin .add .W64 (.var 22) (.lit (1600 * h))) (.lit 16))

/-- `c` with `out`'s chunk carved: region 1, 1024 bytes, base ghost 27. -/
def carved (c : Cut2H) : Cut2H := { c with rs := c.rs ++ [(27, 1024)], hregs := [(1, 0)] }

end

end X86.Auto.Rows
