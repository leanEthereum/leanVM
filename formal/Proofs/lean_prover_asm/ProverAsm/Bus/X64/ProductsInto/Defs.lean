module

public import Bridge.ProverAsm.Statement.Bus.X64

/-!
# `gkr::products_into`: its kernel's contract

`gkr::products_into` (`crates/prover/lean_vm_core/src/gkr.rs`) on the `x86v3clmul` tier calls
`vertical::products_into`'s closure `product(a, b, c, d) = (a · b) · (c · d)` on `F192x8`s
(`crates/prover/primitives/src/field/f192x8.rs`, its AVX2 form): two `F192x4`s, half `h` the lanes
`4h ..= 4h + 3`, each three `ymm` registers, register `k` coefficient `k` of its four lanes
(`x4.rs`). The closure's code is straight-line carry-less products, Karatsuba's fold and the
`vpshufb` reduction; its contract (`VerticalProductsSpec`) states the product lane by lane in `E`,
so lane B's `F192x4` lemmas (`FieldLanes`) discharge it.

- `x8Bytes`, `X8At`: an `F192x8`'s 192 bytes: coefficient `k` of lane `4h + i` at `96h + 32k + 8i`;
- `prodX8`: the closure's value, `(a_p · b_p) · (c_p · d_p)` per lane `p`;
- `VerticalProductsSpec`: the closure's contract: the four operands by reference (RSI, RDX, RCX,
  R8), the result through RDI, all 32-aligned and off the stack, the reduction table
  `.LCPI311_0` in place; it writes the result and its scratch stack (its red zone among it).
-/

namespace ProverAsm.Bus.X64.ProductsInto

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement
open ProverAsm.Statement.Bus.X64

@[expose] public section

/-- `vertical::products_into`'s closure. -/
def kernelLabel : Label :=
  "_RNCNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkr8vertical13products_into0B7_"

/-- An `F192x8`'s 192 bytes: coefficient `k` of lane `4h + i` at `96h + 32k + 8i`. -/
def x8Bytes (v : Fin 8 → E) : List UInt8 :=
  (List.finRange 2).flatMap fun h ↦ (List.finRange 3).flatMap fun k ↦ (List.finRange 4).flatMap fun i ↦
    K.toBytes ((v ⟨4 * h.1 + i.1, by omega⟩).limb k)

/-- An `F192x8` holding `v` at `p`. -/
def X8At (d : DataMem) (p : BitVec 64) (v : Fin 8 → E) : Prop := BytesAt d p (x8Bytes v)

/-- The closure's value: `(a_p · b_p) · (c_p · d_p)` in lane `p`. -/
def prodX8 (a b c d : Fin 8 → E) : Fin 8 → E := fun p ↦ a p * b p * (c p * d p)

/-- The closure's table: `vpshufb`'s reduction nibbles, twice. -/
def kernelTable : Label × List UInt8 := (".LCPI311_0", reduceNibbles ++ reduceNibbles)

/-- The closure's entry state, with `Sk` bytes of stack: the operands at RSI, RDX, RCX, R8 and the
result's 192 bytes at RDI, 32-aligned, off the stack, the result apart from the operands and the
table; RSP 8 below a 32-aligned address (the caller's aligned frame); the table in place; the
direction flag clear. -/
def KPre [Kraken.Labels] (Sk : Nat) (a b c d : Fin 8 → E) (m : MachineData) : Prop :=
  m.df = false ∧ StackOk m Sk ∧ (rspOf m).toNat % 32 = 24 ∧ TableAt m Sk kernelTable ∧
    X8At m.dmem (reg m .rsi) a ∧ X8At m.dmem (reg m .rdx) b ∧ X8At m.dmem (reg m .rcx) c ∧
    X8At m.dmem (reg m .r8) d ∧ Mapped m.dmem (reg m .rdi) 192 ∧
    (∀ r ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8],
      (reg m r).toNat % 32 = 0 ∧ OffStack m Sk (reg m r) 192) ∧
    (∀ r ∈ [Reg64.rsi, .rdx, .rcx, .r8], Apart (reg m .rdi) 192 (reg m r) 192) ∧
    Apart (reg m .rdi) 192 (Kraken.label! kernelTable.1).toBitVec 32

/-- The closure's return: the result at RDI; memory changed only there and on the scratch stack;
the callee-saved registers and the mapped bytes kept; the direction flag clear. -/
def KPost (Sk : Nat) (a b c d : Fin 8 → E) (m m' : MachineData) : Prop :=
  m'.df = false ∧ X8At m'.dmem (reg m .rdi) (prodX8 a b c d) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange (reg m .rdi) 192 p ∨ scratch m Sk p) ∧ Saved m m'

/-- **`vertical::products_into`'s closure's contract**, with `Sk` bytes of stack. -/
def VerticalProductsSpec [Host] (Sk : Nat) : Prop :=
  ∀ a b c d, Spec (Kraken.label! kernelLabel) (KPre Sk a b c d) (KPost Sk a b c d)

/-- `products_into`'s entry state with `memcpy`'s GOT slot: `ProductsIntoPre` and the loader's slot
holding `memcpy`'s address, apart from the stack and the two slices; and the input slice's bytes
below `2 ^ 63`, as Rust bounds every slice by `isize::MAX` bytes. (`ProductsIntoPre` states neither:
`CoarsenGot` is the same slot hypothesis for `coarsen`; the code's tail starts at `len / 4` masked
to 57 bits, which needs the bound.) -/
def PIPre [Kraken.Labels] (S : Nat) (cur : List E) (m : MachineData) : Prop :=
  ProductsIntoPre S cur m ∧
    GotAt m S [(reg m .rdi, 24 * cur.length), (reg m .rdx, 24 * (cur.length / 4))] ["memcpy"] ∧
    24 * cur.length < 2 ^ 63

/-- `products_into`'s contract with `memcpy`'s GOT slot. -/
def PISpec [Host] (S : Nat) : Prop :=
  ∀ cur, SpecOrStop (Kraken.label! productsIntoLabel) (PIPre S cur) (ProductsIntoPost S cur)

end

end ProverAsm.Bus.X64.ProductsInto
