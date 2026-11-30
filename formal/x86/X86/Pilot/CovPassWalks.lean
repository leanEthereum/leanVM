module

public import X86.Pilot.CovFill2Walks
public meta import X86.Sym
public meta import X86.Cfg.Sim2Heap
public meta import X86.Pilot.CovFillWalks
public meta import X86.Pilot.CovFill2Walks

/-!
# `coverage::sorted_firsts`: the merge passes' cuts

The heap of every pass cut: the source order (ghost 25), the destination (ghost 26), each `8 n` bytes, the claims
(`64 n` bytes at the entry's RSI) and `out`. The frame holds the source `Vec` at offsets 32, 40, 48 (capacity ghost
27, pointer 25, length 28), the destination's at 56, 64, 72 (29, 26, 30), `n - 1` at 88 (31) and, inside a pass,
`2 w` at 96 (35), the destination pointer at 104, `w` at 112 (ghost 32), the destination length at 120.

Cuts: 46 (a pass), 64 (a block), 84 (a slot), 90 (a slot from the left run: `src[i]` and the slot are element
regions), 101 (both runs: `src[i]`, `src[j]`), 122 (a byte of the comparison: the two claims' bytes), 136 (a slot from
the right run: `src[j]`, the slot), 143 (a block done).
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Pilot.CovFill

@[expose] public section

/-- `64 n`, the claims' bytes. -/
def n64S : Sym := .bin .mul .W64 (.var Reg64.rdx.idx) (.lit 64)

/-- The two `Vec`s and `n - 1`. -/
def vw : List Write := [⟨0, 32, 8, .var 27⟩, ⟨0, 40, 8, .var 25⟩, ⟨0, 48, 8, .var 28⟩, ⟨0, 56, 8, .var 29⟩,
  ⟨0, 64, 8, .var 26⟩, ⟨0, 72, 8, .var 30⟩, ⟨0, 88, 8, .var 31⟩]

/-- Inside a pass: `2 w`, the destination pointer, `w`, the destination length. -/
def bw : List Write := [⟨0, 96, 8, .var 35⟩, ⟨0, 104, 8, .var 26⟩, ⟨0, 112, 8, .var 32⟩, ⟨0, 120, 8, .var 30⟩]

/-- The slot state's registers: R11 the next block, RAX the slot, RBX the block's end, RDI `mid`, RBP `hi`, R12 `i`,
R13 `j`. -/
def sr : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rsi, .var 33), (.r9, .var 25), (.r10, .var 28), (.r11, .var 34),
  (.rax, .var 39), (.rbx, .var 40), (.rdi, .var 41), (.rbp, .var 42), (.r12, .var 43), (.r13, .var 44)]

/-- `src[i]`'s address. -/
def srcI : Sym := .bin .add .W64 (.var 25) (.bin .mul .W64 (.var 43) (.lit 8))

/-- `src[j]`'s address. -/
def srcJ : Sym := .bin .add .W64 (.var 25) (.bin .mul .W64 (.var 44) (.lit 8))

/-- The cuts of every walk of the passes and the dedup. -/
def cutsP : List Nat := [46, 64, 84, 90, 101, 122, 136, 143, 180, 197, 210, 228, 238]

end

end X86.Pilot.CovPass
