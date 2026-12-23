module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueZeroCuts

/-!
# `AtInstance::value`'s dispatch: the accumulators XORed, the cuts (x86-64)

After the dispatch (`1529`, the pool's path or the inline one) the code XORs the `T` accumulators
of tag `1` (`1529`–`1557`): RAX the offset `128 w` (`1538`), RDX `128 T` (`1531`–`1535`, from the
two counts at code `56` and `40`), RCX the buffer (code `0`), RBX, R15 the XOR's `d0`, YMM4 its
`d1`, `d2`; R12, R13, R14, RBP reloaded (`1540`–`1543`).

- `c1529`: the dispatch's end, entered from it (regions those of `c1394`);
- `c1551`: worker `w`'s accumulator (`.LBB220_280`), region `10` its `56` bytes (ghost `149`,
  born), at RCX plus RAX.

Ghosts: `141` RAX, `142` RDX, `143`, `144` RBX, R15, `145`–`148` YMM4's lanes, `149` the slot.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame's words from the dispatch's end on: the seams', the `AtInstance`, the buffer (code
`0`), `T` (code `144`, `48`), `TOPOLOGY`'s first count (code `40`) and second (code `56`). -/
def xorWords : List Write :=
  seamWords ++ atWords ++
    [⟨0, 16, 8, .var 131⟩, ⟨0, 160, 8, .var 127⟩, ⟨0, 64, 8, .var 127⟩, ⟨0, 56, 8, .var 129⟩,
      ⟨0, 72, 8, .var 128⟩]

/-- **The dispatch's end** (directive `1529`). -/
def c1529 : Cut2 := topoCut 1529 [] xorWords 1597

/-- Lane `j` of a vector register's value in `S`. -/
def vlaneOf (S : SState) (r : RegMm) (j : Nat) : Sym :=
  ((S.vregs.lookup r).bind (·[j]?)).getD (.lit 0)

/-- The loop's registers. -/
def xorRegs : List (Reg64 × Sym) :=
  [(.rax, .var 141), (.rdx, .var 142), (.rcx, .var 131), (.rbx, .var 143), (.r15, .var 144),
    (.r12, .var 38), (.r13, .var 31), (.r14, .ptr 3 0), (.rbp, .ptr 4 0)]

/-- The slot's address. -/
def xorAddr : Sym := .bin .add .W64 (.var 131) (.var 141)

/-- **Worker `w`'s accumulator** (`.LBB220_280`, directive `1551`). -/
def c1551 : Cut2 :=
  let c := topoCut 1551 xorRegs xorWords 1597
  let c1 : Cut2 := { c with vregs := [(.mm4, [.var 145, .var 146, .var 147, .var 148])] }
  let c' : Cut2 := { c1 with rs := c1.rs ++ [(149, 56)], born := [10], dirty := c1.dirty ++ [(10, 0, 56)] }
  { c' with toCut := { c'.toCut with aliases := [(xorAddr, 10, 0)] } }

end

end ProverX64V3Clmul.KeccakGkr.Prove
