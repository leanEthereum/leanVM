module

public import Bridge.ProverAsm.Statement.Bus.X64

/-!
# Byte counts of slices in live blocks

A live heap block has fewer than `2 ^ 63` bytes (`LiveMapped`: glibc's allocators refuse a size above
`PTRDIFF_MAX`), so a slice inside one does too (`lt_of_live`). `products_into`'s level, `cur`, is a slice of a
`Vec<F192>` its caller holds in a live block: `productsInto_len` gives `24 · |cur| < 2 ^ 63`, which
`ProductsIntoPre` does not state.
-/

namespace ProverAsm.Contract.Bus.Bounds

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64

public section

/-- The `n` bytes from `a`, inside a live block, are fewer than `2 ^ 63`. -/
theorem lt_of_live {σ : RtState} {d : DataMem} (hl : LiveMapped σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    {a : BitVec 64} {n : Nat} (hlo : b.1.toNat ≤ a.toNat) (hhi : a.toNat + n ≤ b.1.toNat + b.2) : n < 2 ^ 63 := by
  have := (hl b hb).2.2.2
  omega

/-- **`products_into`'s level, inside a live block, has fewer than `2 ^ 63` bytes.** -/
theorem productsInto_len [Kraken.Labels] {σ : RtState} {S : Nat} {cur : List E} {m : MachineData} (hl : LiveMapped σ m.dmem)
    {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (hlo : b.1.toNat ≤ (reg m .rdi).toNat)
    (hhi : (reg m .rdi).toNat + 24 * cur.length ≤ b.1.toNat + b.2) (_h : ProductsIntoPre S cur m) :
    24 * cur.length < 2 ^ 63 :=
  lt_of_live hl hb hlo hhi

end

end ProverAsm.Contract.Bus.Bounds
