module

public import ProverAsm.Bus.X64.Sort.IpnKey.Facts
public import ProverAsm.Bus.X64.Sort.RevSwap
public import Bridge.ProverX64V3Clmul.Code.Bus.Closure10Closure2Closure0
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.IpnKey.Cuts
public meta import ProverAsm.Bus.X64.Sort.RevSwap
public meta import Bridge.ProverX64V3Clmul.Code.Bus.Closure10Closure2Closure0

/-!
# `ipnsort<Range<usize>>`'s walks

`build_leaves`' `ones.sort_unstable_by_key(|r| r.start)`, as the ingested code
`ProverX64V3Clmul.Bus.Closure10Closure2Closure0.code`: 16-byte elements, the key the word at `0` (`elem`). The scan's
cuts are `IpnKey`'s (`scanCode`); the reverse's, two swaps a step and one more when `n mod 4 ≥ 2`, this file's:
- `rv` (50): the swap of the elements `2j`, `2j + 1` (region 1, ghost 26; RDX its second, ghost 29) with `n - 2 - 2j`,
  `n - 1 - 2j` (region 2, ghost 27; R9 its second, ghost 30, and the first at RAX + 16 (`2j xor M`), `M = 2^60 - 2`);
  R10 `2j` (ghost 24), RAX `v + 16n` (ghost 23), RCX the steps' end `2 ⌊n / 4⌋` (ghost 28);
- `tl` (68): the last swap, of the elements `c = 2 ⌊n / 4⌋` (region 1, ghost 26) and `n - 1 - c` (region 2, ghost 27);
  R10 `c` (ghost 25), R8 `c - 2` (ghost 24).
-/

namespace ProverAsm.Bus.X64.Sort.IpnRange

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Bus.Closure10Closure2Closure0

set_option Elab.async false

@[expose] public section

/-- The elements: `Range<usize>`, by `start`. -/
def elem : KeyElem (Nat × Nat) 16 0 where
  dflt := (0, 0)
  At := PairAt
  key x := x.1
  moves := pairAt_moves
  keyAt _ a _ h := by rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h.1
  mapped d a x h := fun i hi => by
    have hby : ∀ {b : BitVec 64} {y : Nat} (o : Nat), UsizeAt d b y → o < 8 →
        (d.get? (b + BitVec.ofNat 64 o)).isSome := fun o hu ho => by
      rw [(bytes_of_usizeAt hu) o ho]; rfl
    rcases (by omega : i < 8 ∨ 8 ≤ i) with h' | h'
    · exact hby i h.1 h'
    · have := hby (i - 8) h.2 (by omega)
      simp only [off, addr_add] at this
      rwa [show 8 + (i - 8) = i by omega] at this
  hko := by decide

/-- `M = 2^60 - 2`, the mask whose `xor` with an even `x` is `M - x`. -/
def mask : Nat := 1152921504606846974

/-- The fourth element's address: `RAX + 16 (2j xor M)`. -/
def fourth : Sym := .bin .add .W64 (.var 23) (.bin .shl .W64 (.bin .xor .W64 (.var 24) (.lit mask)) (.lit 4))

/-- The reverse's two swaps. -/
def rv : Cut2 where
  i := 50
  rs := [(17, 8), (26, 32), (27, 32)]
  regs := [(.rsp, .ptr 0 0)] ++ saved ++ [(.rdi, .var 5), (.rsi, .var 4), (.rax, .var 23), (.rcx, .var 28),
    (.rdx, .var 29), (.r9, .var 30), (.r10, .var 24), (.r11, .lit mask)]
  words := retW
  dirty := [(0, 0, 0)]
  aliases := [(.var 29, 1, 16), (.var 30, 2, 16), (fourth, 2, 0)]

/-- The first of the last swap's elements: `v + 16 c`. -/
def tl1 : Sym := .bin .add .W64 (.var 5) (.bin .shl .W64 (.var 25) (.lit 4))

/-- The second: `RAX + 16 (-3 - (c - 2))`. -/
def tl2 : Sym :=
  .bin .add .W64 (.var 23) (.bin .shl .W64 (.bin .sub .W64 (.lit 18446744073709551613) (.var 24)) (.lit 4))

/-- The last swap, when `n mod 4 ≥ 2`. -/
def tl : Cut2 where
  i := 68
  rs := [(17, 8), (26, 16), (27, 16)]
  regs := [(.rsp, .ptr 0 0)] ++ saved ++ [(.rdi, .var 5), (.rsi, .var 4), (.rax, .var 23), (.r8, .var 24),
    (.r10, .var 25)]
  words := retW
  dirty := [(0, 0, 0)]
  aliases := [(tl1, 1, 0), (tl2, 2, 0)]

/-- The cuts' directives. -/
def cuts : List Nat := [1, 9, 20, 33, 50, 68]

sym_walk wEntry := run code jumpTargets cuts entry.i entry.S

sym_walk wC0 := run code jumpTargets cuts (c0 16).i (c0 16).S

sym_walk wDn := run code jumpTargets cuts dn.i dn.S

sym_walk wUp := run code jumpTargets cuts up.i up.S

sym_walk wFin := run code jumpTargets cuts fin.i fin.S

sym_walk wRv := run code jumpTargets cuts rv.i rv.S

sym_walk wTl := run code jumpTargets cuts tl.i tl.S

/-! ## The reverse's ghosts -/

/-- `v + 16 n`. -/
def endS : Sym := .bin .add .W64 (.var 5) (.bin .shl .W64 (.var 4) (.lit 4))

/-- The steps' end `2 ⌊n / 4⌋`, as the code computes it. -/
def cntS : Sym := .bin .and .W64 (.lit 288230376151711742) (.bin .shr .W64 (.var 4) (.lit 1))

/-- From `fin` to the reverse's first step. -/
def σ2 : List (Nat × Sym) :=
  [(23, endS), (24, .lit 0), (28, cntS), (26, .var 5), (27, .bin .add .W64 (.lit 18446744073709551584) endS),
    (29, .bin .add .W64 (.var 5) (.lit 16)), (30, .bin .add .W64 (.lit 18446744073709551600) endS)]

/-- The reverse's next step. -/
def σ3 : List (Nat × Sym) :=
  [(24, .bin .add .W64 (.var 24) (.lit 2)), (26, .bin .add .W64 (.var 26) (.lit 32)),
    (27, .bin .add .W64 (.var 27) (.lit 18446744073709551584)), (29, .bin .add .W64 (.var 29) (.lit 32)),
    (30, .bin .add .W64 (.var 30) (.lit 18446744073709551584))]

/-- From the reverse's last step to the last swap. -/
def σ4 : List (Nat × Sym) :=
  [(25, .bin .add .W64 (.var 24) (.lit 2)), (26, .bin .add .W64 (.var 26) (.lit 32)),
    (27, .bin .add .W64 (.var 27) (.lit 18446744073709551600))]

/-! ## The edges' checks, by the kernel on the walks' states -/

theorem okFinRet : exitOk 0 fin.toCut wFin.S0 (.var 16) [] = true := by decide +kernel
theorem okFinRv : edgeOk2 σ2 fin rv 1 wFin.S1 [] = true := by decide +kernel
theorem okRvRv : edgeOk2 σ3 rv rv 1 wRv.S0 (swapLim 16 2) = true := by decide +kernel
theorem okRvRet : exitOk 0 rv.toCut wRv.S1 (.var 16) (swapLim 16 2) = true := by decide +kernel
theorem okRvTl : edgeOk2 σ4 rv tl 1 wRv.S2 (swapLim 16 2) = true := by decide +kernel
theorem okTlRet : exitOk 0 tl.toCut wTl.S0 (.var 16) (swapLim 16 1) = true := by decide +kernel
theorem wwFin0 : writesWithin wFin.S0 [] = true := by decide +kernel
theorem wwFin1 : writesWithin wFin.S1 [] = true := by decide +kernel
theorem wwRv0 : writesWithin wRv.S0 (swapLim 16 2) = true := by decide +kernel
theorem wwRv1 : writesWithin wRv.S1 (swapLim 16 2) = true := by decide +kernel
theorem wwRv2 : writesWithin wRv.S2 (swapLim 16 2) = true := by decide +kernel
theorem wwTl : writesWithin wTl.S0 (swapLim 16 1) = true := by decide +kernel
theorem swRv0 : swapOk 16 2 wRv.S0.mem = true := by decide +kernel
theorem swRv1 : swapOk 16 2 wRv.S1.mem = true := by decide +kernel
theorem swRv2 : swapOk 16 2 wRv.S2.mem = true := by decide +kernel
theorem swTl : swapOk 16 1 wTl.S0.mem = true := by decide +kernel

/-- **The scan's code**, its walks checked by the kernel. -/
def scanCode : ScanCode 16 0 where
  code := code
  jt := jumpTargets
  cuts := cuts
  ql := quicksortRangeLabel
  wE := ⟨_, wEntry, by decide +kernel, by decide +kernel⟩
  wC0 := ⟨_, wC0, by decide +kernel, by decide +kernel, by decide +kernel⟩
  wScan
    | true => ⟨_, _, _, wDn, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel⟩
    | false => ⟨_, _, _, wUp, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel⟩

end

end ProverAsm.Bus.X64.Sort.IpnRange
