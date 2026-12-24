module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Seams
public import ProverX64V3Clmul.KeccakGkr.Prove.RedConst

/-!
# `Witness::prove` from the accumulators' XOR to the segment's `eq_table`: the cuts (x86-64)

The stretch `c1590` → `c1658` (directive indices of `WitnessProve.code`): the accumulators' buffer
freed (`1594`–`1596`, skipped for no worker), then the inlined `add_scalar(cv)`:

- `.LBB220_288` (`1598`): a grind's challenge waiting panics (`.LBB220_405`, the stop at `2424`);
  four scalars waiting, `duplex` (`1604`–`1607`);
- `.LBB220_291` (`1610`): the slot `4 · count` past `22` panics (`.LBB220_388`, the stop at
  `2304`); the reduction of the accumulators' XOR (`1614`–`1639`, the table `.LCPI220_0`), its
  three words stored in the sponge's slot (`1641`–`1643`) and at code offset `416` (`1640`), the
  count increased (`1644`);
- fewer than `24` bytes of room, `do_reserve_and_handle(&proof, len, 24)` (`.LBB220_406`,
  `2427`–`2430`, returning to `2431`);
- `.LBB220_294` (`1651`): the scalar's `24` bytes stored after the proof's (`1654`, `1655`), the
  length increased (`1657`), `c1658`.

Code offset `o` of RSP is region `0`'s `o + 16`. Region `8` is the reduction table (ghost `93`)
from `c1598` to `c1610`, its words (`RedConst.withRed`) from `c1610k`; at `c1651` region `8` is
the proof's `24` new bytes (ghost `122`, born), at the proof's buffer (transcript offset `248`)
plus its length (ghost `123`).

Ghosts beyond `c1590`'s: `93` the table's address, `122` the proof's slot, `123` the proof's
length, `124` the sponge's count before the slot's store (`.LBB220_291`'s RDI); `64`, `65`, `66`
the reduced scalar's limbs (`c1658`'s).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The seams' frame words but `&output` at code `416`, which the accumulators' XOR overwrites
(`1592`). -/
def seamWordsA : List Write := seamWords.filter fun w ↦ !(w.r == 0 && w.off == 432)

/-- YMM4's four lanes spilled at code `416` (`1592`): the XOR's `d1`, `d2`. -/
def ymmWords : List Write :=
  [⟨0, 432, 8, .var 118⟩, ⟨0, 440, 8, .var 119⟩, ⟨0, 448, 8, .var 120⟩, ⟨0, 456, 8, .var 121⟩]

/-- The reduced scalar's low limbs at code `416` (`1640`). -/
def cvWords : List Write := [⟨0, 432, 8, .var 64⟩, ⟨0, 440, 8, .var 65⟩]

/-- The registers the stretch keeps: R12 the point's buffer, R13 `n_log`, R14 the transcript, RBP
the output claim. -/
def keepA : List (Reg64 × Sym) :=
  [(.r12, .var 38), (.r13, .var 31), (.r14, .ptr 3 0), (.rbp, .ptr 4 0)]

/-- The accumulators' XOR's `d0` in RBX, R15. -/
def accRegs : List (Reg64 × Sym) := [(.rbx, .var 116), (.r15, .var 117)]

/-- **After the accumulators' `free`** (directive `1597`, before YMM4's reload). -/
def c1597 : Cut2 := base 1597 (accRegs ++ keepA) (seamWordsA ++ atWords ++ ymmWords)

/-- A cut with the reduction table's region `8` (ghost `93`, read-only, `16`-aligned), without
its words: the edges into it. -/
def tableE (c : Cut2) : Cut2 :=
  let c' : Cut2 := { c with rs := c.rs ++ [(93, 16)] }
  { c' with toCut := { c'.toCut with ro := c.ro ++ [8], bounds := c.bounds ++ [alignFact 8 16] } }

/-- **`.LBB220_288`** (directive `1598`): YMM4 the XOR's `d1`, `d2`; the call of `duplex` returns
to `1608`. -/
def c1598 : Cut2 :=
  tableE { base 1598 (accRegs ++ keepA) (seamWordsA ++ atWords ++ ymmWords) 1608 with
    vregs := [(.mm4, [.var 118, .var 119, .var 120, .var 121])] }

/-- **After `duplex`** (directive `1608`, before YMM4's reload). -/
def c1608 : Cut2 := tableE (base 1608 (accRegs ++ keepA) (seamWordsA ++ atWords ++ ymmWords))

/-- **`.LBB220_291`** (directive `1610`) with RDI `x`: the sponge's count; the call of
`do_reserve_and_handle` returns to `2431`. -/
def c1610x (x : Sym) : Cut2 :=
  tableE { base 1610 ((.rdi, x) :: accRegs ++ keepA) (seamWordsA ++ atWords ++ ymmWords) 2431 with
    vregs := [(.mm4, [.var 118, .var 119, .var 120, .var 121])] }

/-- `.LBB220_291` with the count a ghost (`124`): the edges into it. -/
def c1610 : Cut2 := c1610x (.var 124)

/-- `.LBB220_291` with the count `k` and the table's words (`withRed`): the slot's store at a known
offset, the walks from it. -/
def c1610k (k : Nat) : Cut2 := withRed (c1610x (.lit k)) 8

/-- The registers once the scalar is reduced: RBX its `c2` (ghost `66`). -/
def cvRegs : List (Reg64 × Sym) := (.rbx, .var 66) :: keepA

/-- **After `do_reserve_and_handle`** (directive `2431`). -/
def c2431 : Cut2 := base 2431 cvRegs (seamWordsA ++ atWords ++ cvWords)

/-- **`.LBB220_294`** (directive `1651`): RSI the proof's length (ghost `123`), R15 `segments - 1`;
region `8` the proof's `24` bytes after its length (ghost `122`), born, at the buffer (transcript
offset `248`) plus the length. -/
def c1651 : Cut2 :=
  let c := base 1651 ((.rsi, .var 123) :: (.r15, segm1S) :: cvRegs)
    (seamWordsA ++ atWords ++ cvWords)
  let c' : Cut2 := { c with rs := c.rs ++ [(122, 24)], born := [8] }
  { c' with
    toCut := { c'.toCut with aliases := [(.bin .add .W64 (.load 3 248 8) (.var 123), 8, 0)] }
    dirty := c.dirty ++ [(8, 0, 24)] }

end

end ProverX64V3Clmul.KeccakGkr.Prove
