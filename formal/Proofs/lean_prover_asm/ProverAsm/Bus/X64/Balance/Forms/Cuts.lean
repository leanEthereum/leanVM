module

public import ProverAsm.Bus.X64.Balance.Decompose.Head

/-!
# `prove_balance`'s forms: the cuts

From directive 3467 (after `prove_products_with`) to the sides loop's head (4805, `cD 0`) the code sets up the
claims' `Vec` (empty) and the forms, `forms[s][t] = BusForm::new(n_t)` for the three sides `s` and the six tables
`t`, `n_t` the table's width (`tableSpans`, read through the stack argument 7). Per side: `malloc(432)` (3471,
3873, 4369), the forms' block; per table: `__rust_alloc(24 n_t, 8)` the coefficients' block, `memset` of its first
`n_t - 1` elements (`vec![F192::ZERO; n]` writes the last one itself), then the `BusForm`'s 72 bytes at `72 t` of
the forms' block: the coefficients' `Vec` (capacity `n_t`, the block, length `n_t`), the products' (`0`, `8`, `0`)
and the constant `0`. After side `s` its `Vec<BusForm>` (`6`, the block, `6`) goes to `272 + 24 s(%rsp)`; at the
end the three are copied to `forms` at `1888(%rsp)`, as `cD 0` has them.

The widths are literals in the cuts (the words of region 7, the spans), so every branch on them folds and each
walk is straight: the failed allocations reach the panic blocks (`Cuts.panics`).

The cuts, by directive:

| cut | directives | regions past `c0`'s | ghosts |
| --- | --- | --- | --- |
| `cS` (start) | 3467 | | `c0`'s, `cD`'s 31 to 77 |
| `cM s` (after `malloc`) | 3472, 3874, 4370 | 7 the spans (from side 1) | RAX 201 |
| `cB s` (the forms' block) | 3474, 3876, 4372 | 7 the spans, 8 the block (born) | the block 78 + s |
| `cA s t` (after `__rust_alloc`) | `allocRets` | 7, 8 | RAX 200 |
| `cZ s t` (after `memset`) | `memsetRets` | 7, 8, 9 the coefficients' block (born) | the block 200 |

The current side's finished tables are words of region 8, their coefficients' blocks ghosts `210 + t`; a finished
side's are memory facts (`Facts.SideOk`), its forms' block ghost `78 + s` (the word at `280 + 24 s(%rsp)`).
-/

namespace ProverAsm.Bus.X64.Balance.Forms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Balance

@[expose] public section

/-- The tables' widths, `tableSpans`' second components. -/
def widths : List Nat := [15, 15, 8, 15, 14, 137]

/-- Table `t`'s width. -/
abbrev wd (t : Nat) : Nat := widths.getD t 0

/-- Where `__rust_alloc` returns, per side and table. -/
def allocRets : List (List Nat) :=
  [[3495, 3576, 3632, 3691, 3747, 3832], [3892, 3953, 4026, 4083, 4159, 4309],
    [4388, 4442, 4544, 4608, 4662, 4726]]

/-- Where `memset` returns, per side and table. -/
def memsetRets : List (List Nat) :=
  [[3541, 3592, 3651, 3708, 3783, 3849], [3915, 3988, 4045, 4120, 4271, 4345],
    [4405, 4505, 4575, 4629, 4693, 4767]]

/-- Where `malloc` of side `s`'s forms' block returns. -/
def mallocRets : List Nat := [3472, 3874, 4370]

/-- The directive after the null test of side `s`'s forms' block. -/
def blockAt : List Nat := [3474, 3876, 4372]

/-- The registers of table `t` of side `s` after `memset`: the coefficients' block, its length, its capacity. -/
def coeffRegs (s t : Nat) : Reg64 × Reg64 × Reg64 :=
  if s = 0 ∨ (s = 1 ∧ 0 < t) then (.r14, .r12, .r13) else (.r12, .r13, .r14)

/-- The slots `o(%rsp)` this part writes before `cD`: the claims' `Vec`, the forms' copies. -/
def ownSlots : List Nat := [248, 256, 264] ++ (List.range 9).map (1888 + 8 * ·)

/-- `cD`'s words from before 3467: its loop words but the claims' and the forms'. -/
def inW : List Write := loopW.filter fun w => !(ownSlots.map (· + 8)).contains w.off

/-- The words every cut has: `baseW` (the GOT slots, the stack arguments, the pushes) and `inW`. -/
def fBaseW : List Write := baseW ++ inW

/-- The claims' `Vec`: capacity `0`, buffer `8`, length `0`. -/
def claimsW : List Write := [slotW 248 (.lit 0), slotW 256 (.lit 8), slotW 264 (.lit 0)]

/-- The spans' region (7): their widths (`base`, `width` pairs, 16 bytes each). -/
def spansW : List Write := (List.range 6).map fun t => ⟨7, 16 * t + 8, 8, .lit (wd t)⟩

/-- The words with the spans: `fBaseW` and the widths. -/
def spW : List Write := spansW ++ fBaseW

/-- Stack argument 7's word (ghost 29) is the spans' region's base: a load through it reads region 7. -/
def spA : List (Sym × Nat × Int) := [(.var 29, 7, 0)]

/-- The finished sides' `Vec<BusForm>`s at `272 + 24 s(%rsp)`. -/
def doneW (s : Nat) : List Write :=
  (List.range s).flatMap fun s' =>
    [slotW (272 + 24 * s') (.lit 6), slotW (280 + 24 * s') (.var (78 + s')), slotW (288 + 24 * s') (.lit 6)]

/-- Table `t`'s `BusForm` in the forms' block (region 8), its coefficients at `cv`. -/
def formW (t : Nat) (cv : Sym) : List Write :=
  [⟨8, 72 * t, 8, .lit (wd t)⟩, ⟨8, 72 * t + 8, 8, cv⟩, ⟨8, 72 * t + 16, 8, .lit (wd t)⟩,
    ⟨8, 72 * t + 24, 8, .lit 0⟩, ⟨8, 72 * t + 32, 8, .lit 8⟩, ⟨8, 72 * t + 40, 8, .lit 0⟩,
    ⟨8, 72 * t + 48, 8, .lit 0⟩, ⟨8, 72 * t + 56, 8, .lit 0⟩, ⟨8, 72 * t + 64, 8, .lit 0⟩]

/-- The current side's finished tables `t' < t`, their coefficients at ghosts `210 + t'`. -/
def blockW (t : Nat) : List Write := (List.range t).flatMap fun t' => formW t' (.var (210 + t'))

/-- The regions with the spans: `c0`'s and the spans' 96 bytes at stack argument 7 (ghost 29). -/
def rsSp : List (Nat × Nat) := c0.rs ++ [(29, 96)]

/-- The regions with the forms' block of side `s`. -/
def rsBlk (s : Nat) : List (Nat × Nat) := rsSp ++ [(78 + s, 432)]

/-- The frame below the pushes and the forms' block. -/
def dirtyBlk : List (Nat × Nat × Nat) := dirtyF ++ [(8, 0, 432)]

/-- The return of table `t` of side `s`'s next call: the next table's `__rust_alloc`, the next side's `malloc`. -/
def nextRet (s t : Nat) : Nat :=
  if t < 5 then (allocRets.getD s []).getD (t + 1) 0 else mallocRets.getD (s + 1) 0

/-- **The start** (3467, after `prove_products_with`): the frame's words, the stack argument 7 the spans' address
(ghost 29); `malloc` returns to 3472. -/
def cS : Cut2 :=
  { c0 with
    i := 3467
    regs := [(.rsp, .ptr 0 8)]
    words := fBaseW
    dirty := dirtyF
    ret := 3472 }

/-- **After side `s`'s `malloc(432)`**: RAX its result (ghost 201). From side 1 on the spans are region 7. -/
def cM (s : Nat) : Cut2 :=
  { c0 with
    i := mallocRets.getD s 0
    rs := if s = 0 then c0.rs else rsSp
    regs := [(.rsp, .ptr 0 8), (.rax, .var 201)]
    words := (if s = 0 then fBaseW else spW) ++ claimsW ++ doneW s
    dirty := dirtyF
    ro := if s = 0 then c0.ro else c0.ro ++ [7]
    aliases := if s = 0 then [] else spA
    ret := (allocRets.getD s []).getD 0 0 }

/-- The words of the cuts with the spans and the forms' block, `t` tables finished. -/
def blkW (s t : Nat) : List Write :=
  spW ++ claimsW ++ doneW s ++ blockW t

/-- **Side `s`'s forms' block** (region 8, born, 432 bytes), RAX its address (the null test's fall-through, before
`mov %rax, %rbx`). -/
def cB (s : Nat) : Cut2 :=
  { c0 with
    i := blockAt.getD s 0
    rs := rsBlk s
    regs := [(.rsp, .ptr 0 8), (.rax, .ptr 8 0)]
    words := blkW s 0
    dirty := dirtyBlk
    ro := c0.ro ++ [7]
    aliases := spA
    born := [8]
    ret := (allocRets.getD s []).getD 0 0 }

/-- **Side 0's forms' block before the spans' words**: `cB 0` without the widths, which no edge can show (region 7 is
new there); `At2.reshape` adds them from `BalancePre`'s spans. -/
def cB0n : Cut2 := { cB 0 with words := fBaseW ++ claimsW }

/-- **After table `t` of side `s`'s `__rust_alloc(24 n_t, 8)`**: RAX its result (ghost 200), the width in the
register `memset`'s path copies, RBP `24 n_t`. -/
def cA (s t : Nat) : Cut2 :=
  { c0 with
    i := (allocRets.getD s []).getD t 0
    rs := rsBlk s
    regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 8 0), (.rax, .var 200), ((coeffRegs s t).2.1, .lit (wd t)),
      (.rbp, .lit (24 * wd t))]
    words := blkW s t
    dirty := dirtyBlk
    ro := c0.ro ++ [7]
    aliases := spA
    born := [8]
    ret := (memsetRets.getD s []).getD t 0 }

/-- **After table `t` of side `s`'s `memset`**: the coefficients' block (region 9, born, `24 n_t` bytes), its
length and capacity `n_t`, RBP `24 n_t`. -/
def cZ (s t : Nat) : Cut2 :=
  { c0 with
    i := (memsetRets.getD s []).getD t 0
    rs := rsBlk s ++ [(200, 24 * wd t)]
    regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 8 0), ((coeffRegs s t).1, .ptr 9 0),
      ((coeffRegs s t).2.1, .lit (wd t)), ((coeffRegs s t).2.2, .lit (wd t)), (.rbp, .lit (24 * wd t))]
    words := blkW s t
    dirty := dirtyBlk ++ [(9, 0, 24 * wd t)]
    ro := c0.ro ++ [7]
    aliases := spA
    born := [8, 9]
    ret := nextRet s t }

/-- The cuts of this part's walks: `Cuts.cuts` and the forms' blocks' (`blockAt`). -/
def fcuts : List Nat := cuts ++ blockAt

end

end ProverAsm.Bus.X64.Balance.Forms
