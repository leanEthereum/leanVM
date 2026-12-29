module

public import ProverX64V3Clmul.Pool.GPowers.Ends
public import ProverAsm.Runtime.GPowersSite

/-!
# What the trampoline's vector code does (x86-64)

The trampoline's vector code, `b1`'s two moves and the seed's loop (`L12`, `b8` to `b13`, `pdep`
and `vpclmulqdq`), runs in the full host, not the stripped one of its scalar code. Its contracts,
each a statement about the machine from a placed address, proved in `GPowers/Seed.lean`
(`vmov_spec`, `seed_spec`):

Both runs are within `Rd` and `Wr` (`step1Acc`): the moves read the constant, the seed's loop accesses no memory.

- `VmovSpec k`: from `b1`'s `vmovq %rax, %xmm0` with `27` in RAX and the constant `.LCPI766_0`
  (16-aligned, its 16 bytes `gPowersConstWord`) in memory, the two moves end past
  `vmovdqa .LCPI766_0(%rip), %xmm1` with the constants in XMM0 and XMM1 (`Consts`), the general
  registers, memory and the direction flag unchanged;
- `SeedSpec k`: from `L12` with the constants, `pdep`'s mask in R9 and an exponent `x > 0` in R10,
  the seed's loop ends at `L16` with `g^x`'s word `gWord x` in RAX, memory, the constants, the
  direction flag and the registers of `seedKept` unchanged.
-/

namespace ProverX64V3Clmul.Pool.GPowers

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool.Closure0Closure0
open ProverAsm.Runtime (WordAt addrOf gPowersConst gPowersConstWord)

@[expose] public section

/-- The constant's low and high qwords. -/
def constLo : Nat := gPowersConstWord % 2 ^ 64
def constHi : Nat := gPowersConstWord / 2 ^ 64

/-- The seed's constants: `27` in XMM0 (the reduction polynomial's low terms) and the 16 bytes of
`.LCPI766_0` in XMM1 (the products of `27` by `0` to `15`, the table of `vpshufb`), each as its two
64-bit lanes. -/
def Consts (z : RegZmms) : Prop :=
  Sym.lane64 (z.get512 .mm0) 0 = 27#64 ∧ Sym.lane64 (z.get512 .mm0) 1 = 0#64 ∧
    Sym.lane64 (z.get512 .mm1) 0 = BitVec.ofNat 64 constLo ∧
    Sym.lane64 (z.get512 .mm1) 1 = BitVec.ofNat 64 constHi

/-- The registers the seed's loop keeps. -/
def seedKept : List Reg64 := [.rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r13]

/-- **`b1`'s vector moves**: from `vmovq %rax, %xmm0` with `27` in RAX and the constant in memory,
to the jump after `vmovdqa`, with the constants in XMM0 and XMM1. -/
def VmovSpec [Host] (k : Nat) (Rd Wr : BitVec 64 → Prop) : Prop :=
  ∀ st : MachineState, st.pc = Host.addrOf (k + b1Offset + 4) → reg st.data .rax = 27#64 →
    WordAt st.data.dmem (addrOf gPowersConst) 16 gPowersConstWord →
    (addrOf gPowersConst).toNat % 16 = 0 → (∀ i < 16, Rd (addrOf gPowersConst + BitVec.ofNat 64 i)) →
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b1Offset + 6) ∧
      (∀ r, reg st'.data r = reg st.data r) ∧ st'.data.dmem = st.data.dmem ∧
      st'.data.df = st.data.df ∧
      Consts st'.data.zmms) st

/-- **The seed's loop**: from `L12` with the constants, `pdep`'s mask in R9 and the exponent
`x > 0` in R10, to `L16` with `g^x`'s word in RAX. -/
def SeedSpec [Host] (k : Nat) (Rd Wr : BitVec 64 → Prop) : Prop :=
  ∀ st : MachineState, st.pc = Host.addrOf (k + b8Offset) → Consts st.data.zmms →
    reg st.data .r9 = evenMask → ∀ x : Nat, 0 < x → x < 2 ^ 64 →
    reg st.data .r10 = BitVec.ofNat 64 x →
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b17Offset) ∧
      reg st'.data .rax = gWord x ∧ (∀ r ∈ seedKept, reg st'.data r = reg st.data r) ∧
      st'.data.dmem = st.data.dmem ∧ st'.data.df = st.data.df ∧ Consts st'.data.zmms) st

end

end ProverX64V3Clmul.Pool.GPowers
