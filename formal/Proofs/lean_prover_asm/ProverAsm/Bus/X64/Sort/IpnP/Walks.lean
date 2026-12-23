module

public import ProverAsm.Bus.X64.Sort.IpnKey.Key
public import Bridge.ProverX64V3Clmul.Code.Witness.SplitStackClosure1Closure0
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.IpnKey.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Witness.SplitStackClosure1Closure0

/-!
# `ipnsort<(usize, Placement)>`'s walks

`split_stack`'s `order.sort_unstable_by_key(|(_, p)| p.index)`, as the ingested code
`ProverX64V3Clmul.Witness.SplitStackClosure1Closure0.code`: 24-byte elements, the key the word at `16` (`key`, its scan's compare `elem`). The
scan's cuts are `IpnKey`'s (`code`, a `ScanCode`); the reverse's, one swap a step, this file's:
- `rv` (43): the swap of the elements at byte offsets RDX (ghost 24) and RCX (ghost 25) (regions 1 and 2, ghosts 26
  and 27), RAX its end offset (ghost 23); RSI and R8 its scratch.
-/

namespace ProverAsm.Bus.X64.Sort.IpnP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure0

set_option Elab.async false

@[expose] public section

/-- The elements: `(usize, Placement)`, by `index`. -/
def key : KeyElem (Nat × Nat × Nat) 24 16 where
  dflt := (0, 0, 0)
  At := TripleAt
  key x := x.2.2
  moves := tripleAt_moves
  keyAt _ _ _ h := h.2.2
  mapped := tripleAt_mapped
  hko := by decide

/-- The scan's compare, by `index`. -/
def elem : ScanElem (Nat × Nat × Nat) 24 := key.scan

/-- `v + o`. -/
def at5 (o : Nat) : Sym := .bin .add .W64 (.var 5) (.var o)

/-- The reverse's swap of the elements at byte offsets RDX and RCX (regions 1 and 2). -/
def rv : Cut2 where
  i := 43
  rs := [(17, 8), (26, 24), (27, 24)]
  regs := [(.rsp, .ptr 0 0)] ++ keySaved ++ [(.rdi, .var 5), (.rax, .var 23), (.rdx, .var 24), (.rcx, .var 25)]
  words := keyRetW
  dirty := [(0, 0, 0)]
  aliases := [(at5 24, 1, 0), (at5 25, 2, 0)]

/-- The cuts' directives. -/
def cuts : List Nat := [1, 9, 20, 33, 43]

sym_walk wEntry := run code jumpTargets cuts (entry keyShape).i (entry keyShape).S

sym_walk wC0 := run code jumpTargets cuts (c0 keyShape 24).i (c0 keyShape 24).S

sym_walk wDn := run code jumpTargets cuts (dn keyShape).i (dn keyShape).S

sym_walk wUp := run code jumpTargets cuts (up keyShape).i (up keyShape).S

sym_walk wFin := run code jumpTargets cuts (fin keyShape).i (fin keyShape).S

sym_walk wRv := run code jumpTargets cuts rv.i rv.S

/-! ## The reverse's ghosts -/

/-- The reverse's end offset `24 (n / 2)`, as the code computes it. -/
def endS : Sym :=
  .bin .add .W64 (.bin .and .W64 (.bin .mul .W64 (.var 4) (.lit 4)) (.lit 18446744073709551608))
    (.bin .mul .W64 (.bin .and .W64 (.bin .mul .W64 (.var 4) (.lit 4)) (.lit 18446744073709551608)) (.lit 2))

/-- The last element's offset `24 (n - 1)`, as the code computes it. -/
def lastS : Sym :=
  .bin .add .W64 (.bin .mul .W64 (.bin .add .W64 (.var 4) (.bin .mul .W64 (.var 4) (.lit 2))) (.lit 8))
    (.lit 18446744073709551592)

/-- From `fin` to the reverse's first swap. -/
def σ2 : List (Nat × Sym) :=
  [(23, endS), (24, .lit 0), (25, lastS), (26, .bin .add .W64 (.var 5) (.lit 0)), (27, .bin .add .W64 (.var 5) lastS)]

/-- The reverse's next swap. -/
def σ3 : List (Nat × Sym) :=
  [(24, .bin .add .W64 (.lit 24) (.var 24)), (25, .bin .add .W64 (.lit 18446744073709551592) (.var 25)),
    (26, .bin .add .W64 (.var 5) (.bin .add .W64 (.lit 24) (.var 24))),
    (27, .bin .add .W64 (.var 5) (.bin .add .W64 (.lit 18446744073709551592) (.var 25)))]

/-- The swap's writes. -/
def swapLim : List (Nat × Nat × Nat) := [(1, 0, 24), (2, 0, 24)]

/-! ## The edges' checks, by the kernel on the walks' states -/

theorem okFinRet : exitOk elem.H.F (fin elem.H).toCut wFin.S0 (.var 16) [] = true := by decide +kernel
theorem okFinRv : edgeOk2 σ2 (fin elem.H) rv 1 wFin.S1 [] = true := by decide +kernel
theorem okRvRv : edgeOk2 σ3 rv rv 1 wRv.S0 swapLim = true := by decide +kernel
theorem okRvRet : exitOk 0 rv.toCut wRv.S1 (.var 16) swapLim = true := by decide +kernel
theorem wwFin0 : writesWithin wFin.S0 [] = true := by decide +kernel
theorem wwFin1 : writesWithin wFin.S1 [] = true := by decide +kernel
theorem wwRv0 : writesWithin wRv.S0 swapLim = true := by decide +kernel
theorem wwRv1 : writesWithin wRv.S1 swapLim = true := by decide +kernel

/-- The swap's bytes: region 1's from region 2's and region 2's from region 1's. -/
theorem swapW0 : (List.range 24).all (fun t => findWrite 1 t wRv.S0.mem == some (.load 2 (8 * (t / 8)) 8, t % 8) &&
    findWrite 2 t wRv.S0.mem == some (.load 1 (8 * (t / 8)) 8, t % 8)) = true := by decide +kernel
theorem swapW1 : (List.range 24).all (fun t => findWrite 1 t wRv.S1.mem == some (.load 2 (8 * (t / 8)) 8, t % 8) &&
    findWrite 2 t wRv.S1.mem == some (.load 1 (8 * (t / 8)) 8, t % 8)) = true := by decide +kernel

/-- **The scan's code**, its walks checked by the kernel. -/
def scanCode : ScanCode elem where
  code := code
  jt := jumpTargets
  cuts := cuts
  ql := quicksortLabel
  wE := ⟨_, wEntry, by decide +kernel, by decide +kernel⟩
  wC0 := ⟨_, wC0, by decide +kernel, by decide +kernel, by decide +kernel⟩
  wScan
    | true => ⟨_, _, _, wDn, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel⟩
    | false => ⟨_, _, _, wUp, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel⟩

end

end ProverAsm.Bus.X64.Sort.IpnP
