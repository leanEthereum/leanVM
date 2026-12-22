module

public import ProverX64V3Clmul.Pool.GPowers.Ends
public import ProverAsm.Runtime.GPowersSite

/-!
# What the trampoline's vector code is assumed to do (x86-64)

The scalar executor does not follow the trampoline's vector instructions: `b1`'s two moves and the
seed's loop (`L12`, `b8` to `b13`, `pdep` and `vpclmulqdq`). Until the vector executor does, the
trampoline's proof takes their behaviour as two hypotheses, each a statement about the machine
from a placed address:

- `VmovSpec k`: from `b1`'s `vmovq %rax, %xmm0` with `27` in RAX and the constant `.LCPI766_0`
  (16-aligned, its 16 bytes `gPowersConstWord`) in memory, the two moves end past
  `vmovdqa .LCPI766_0(%rip), %xmm1` with the constants in XMM0 and XMM1 (`Consts`), the general
  registers, memory and the direction flag unchanged;
- `SeedSpec k`: from `L12` with the constants, `pdep`'s mask in R9 and an exponent `x > 0` in R10,
  the seed's loop ends at `L16` with `g^x`'s word `gWord x` in RAX, memory, the constants, the
  direction flag and the registers of `seedKept` unchanged.
-/

namespace ProverX64V3Clmul.Pool.GPowers

open NativeRustcX64 ProverX64V3Clmul.Pool.Closure0Closure0
open ProverAsm.Runtime (WordAt addrOf gPowersConst gPowersConstWord)

@[expose] public section

/-- The seed's constants: `27` in XMM0 (the reduction polynomial's low terms) and the 16 bytes of
`.LCPI766_0` in XMM1 (the products of `27` by `0` to `15`, the table of `vpshufb`). -/
def Consts (z : RegZmms) : Prop :=
  z.get (.xmm .mm0) = 27#128 ∧ z.get (.xmm .mm1) = BitVec.ofNat 128 gPowersConstWord

/-- The registers the seed's loop keeps. -/
def seedKept : List Reg64 := [.rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r13]

/-- **`b1`'s vector moves**: from `vmovq %rax, %xmm0` with `27` in RAX and the constant in memory,
to the jump after `vmovdqa`, with the constants in XMM0 and XMM1. -/
def VmovSpec [Host] (k : Nat) : Prop :=
  ∀ st : MachineState, st.pc = Host.addrOf (k + b1Offset + 4) → reg st.data .rax = 27#64 →
    WordAt st.data.dmem (addrOf gPowersConst) 16 gPowersConstWord →
    (addrOf gPowersConst).toNat % 16 = 0 →
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b1Offset + 6) ∧
      st'.data.regs = st.data.regs ∧ st'.data.dmem = st.data.dmem ∧ st'.data.df = st.data.df ∧
      Consts st'.data.zmms) st

/-- **The seed's loop**: from `L12` with the constants, `pdep`'s mask in R9 and the exponent
`x > 0` in R10, to `L16` with `g^x`'s word in RAX. -/
def SeedSpec [Host] (k : Nat) : Prop :=
  ∀ st : MachineState, st.pc = Host.addrOf (k + b8Offset) → Consts st.data.zmms →
    reg st.data .r9 = evenMask → ∀ x : Nat, 0 < x → x < 2 ^ 64 →
    reg st.data .r10 = BitVec.ofNat 64 x →
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b17Offset) ∧
      reg st'.data .rax = gWord x ∧ (∀ r ∈ seedKept, reg st'.data r = reg st.data r) ∧
      st'.data.dmem = st.data.dmem ∧ st'.data.df = st.data.df ∧ Consts st'.data.zmms) st

end

end ProverX64V3Clmul.Pool.GPowers
