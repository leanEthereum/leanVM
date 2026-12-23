module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueAllocCuts

/-!
# `AtInstance::value`'s dispatch: the accumulators' tags zeroed, the cuts (x86-64)

From `posix_memalign`'s return (`c1309`) the code checks the result (else `handle_error`, `1296`),
takes the buffer (`131`) from code `1032` (`1311`) and, for `T` (`127`) slots of `128` bytes,
zeroes each slot's tag (its first word): four slots a turn from `.LBB220_248` (`1372`, while the
count RCX is not `T & ~3`, RDX the fourth slot's address), then the rest one a turn from
`.LBB220_251` (`1389`, RCX the first of them, RDX the offset); then `.LBB220_252` (`1394`).

A loop's cut holds the turn's slots as region `10` (born, dirty, as `FreeCuts.foldCut`'s fold),
aliased to the register that addresses it:

- `c1372`: `512` bytes (ghost `136`), RDX `384` into them; RAX `T & 3` (`132`), RCX the count
  (`133`), RDX (`134`), R13 `T & ~3` (`135`);
- `c1389`: `128` bytes (ghost `140`), at RCX plus RDX; RAX `128 (T & 3)` (`138`), RCX the rest's
  first slot (`137`), RDX the offset (`139`);
- `c1394`: after the loops.

Every cut keeps RBX `TOPOLOGY`'s second count (`128`), RSI the buffer, RDI and R14 `T`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The registers every cut of the stretch keeps: RBX `TOPOLOGY`'s second count, RSI the buffer,
RDI and R14 `T`. -/
def zRegs : List (Reg64 × Sym) :=
  [(.rbx, .var 128), (.rsi, .var 131), (.rdi, .var 127), (.r14, .var 127)]

/-- A loop's cut at directive `i`: `topoCut`'s, region `10` the turn's slots (ghost `b`, `n` bytes,
born, dirty), the address `al` `o` bytes into them. -/
def zeroCut (i : Nat) (regs : List (Reg64 × Sym)) (b n : Nat) (al : Sym) (o : Int) : Cut2 :=
  let c := topoCut i (regs ++ zRegs) pmWords
  let c' : Cut2 := { c with rs := c.rs ++ [(b, n)], born := [10], dirty := c.dirty ++ [(10, 0, n)] }
  { c' with toCut := { c'.toCut with aliases := [(al, 10, o)] } }

/-- **Four slots a turn** (`.LBB220_248`, directive `1372`). -/
def c1372 : Cut2 :=
  zeroCut 1372 [(.rax, .var 132), (.rcx, .var 133), (.rdx, .var 134), (.r13, .var 135)] 136 512
    (.var 134) 384

/-- The rest's address: the first slot plus the offset. -/
def restAddr : Sym := .bin .add .W64 (.var 137) (.var 139)

/-- **One slot a turn** (`.LBB220_251`, directive `1389`). -/
def c1389 : Cut2 :=
  zeroCut 1389 [(.rax, .var 138), (.rcx, .var 137), (.rdx, .var 139)] 140 128 restAddr 0

/-- **The tags zeroed** (`.LBB220_252`, directive `1394`). -/
def c1394 : Cut2 := topoCut 1394 zRegs pmWords

end

end ProverX64V3Clmul.KeccakGkr.Prove
