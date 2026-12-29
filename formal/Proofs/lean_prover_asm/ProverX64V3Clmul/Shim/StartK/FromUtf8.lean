module

public import ProverX64V3Clmul.Shim.Start.Callees

/-!
# `core::str::from_utf8`'s contract, for a slice's length

`FromUtf8Spec` here differs from the one of `Shim/Start/Callees.lean`, which keeps its text, in three clauses:
- the bytes are fewer than `2 ^ 63`, a Rust slice's bound;
- an empty slice may lie on the stack, since `from_utf8` never reads it;
- the hole is left alone at the return (`HoleKept`).
`FromUtf8Spec.start` gives the contract there back for the bytes that meet the bound.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End
open ProverX64V3Clmul.Shim.Start (out)

@[expose] public section

/-- **`from_utf8(out, ptr, len)`'s precondition** (RDI, RSI, RDX), on the bytes `bs` at RSI: three
pushes on a stack of `S` bytes; `out` data memory, not wrapping, apart from the stack; the bytes
and the width table data memory, the bytes off the stack when there are any (an empty slice's
pointer is any dangling address, which `from_utf8` never reads); fewer than `2 ^ 63` bytes, a
Rust slice's bound, on which the compiled check's unchecked `i + 2` and `i + 3` rely. -/
def FromUtf8Pre [Kraken.Labels] (S : Nat) (bs : List UInt8) (m : MachineData) : Prop :=
  m.df = false ∧ StackOk m S ∧ 24 ≤ S ∧ Mapped m.dmem (out m) 24 ∧ NoWrap (out m) 24 ∧
    Apart (out m) 24 (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
    BytesAt m.dmem (reg m .rsi) bs ∧ bs.length = (reg m .rdx).toNat ∧ bs.length < 2 ^ 63 ∧
    NoWrap (reg m .rsi) bs.length ∧
    (bs ≠ [] → Apart (reg m .rsi) bs.length (rspOf m - BitVec.ofNat 64 S) (S + 8)) ∧
    ProverAsm.Statement.TablesAt m S [(utf8WidthLabel, utf8WidthBytes)]

/-- **`from_utf8`'s postcondition**: the callee-saved registers kept, memory changed only in `out`
and the stack (the hole left alone, `HoleKept`); `out`'s word `0` is `0` exactly when `bs` is
UTF-8, and then the `&str` `(ptr, len)` follows it. -/
def FromUtf8Post (S : Nat) (bs : List UInt8) (m m' : MachineData) : Prop :=
  Saved m m' ∧ m'.df = false ∧
    SameOutside m.dmem m'.dmem
      (fun a ↦ InRange (out m) 24 a ∨ InRange (rspOf m - BitVec.ofNat 64 S) S a) ∧ HoleKept m m' ∧
    (fieldOf m'.dmem (out m) 0 = 0 ↔ (String.fromUTF8? ⟨bs.toArray⟩).isSome) ∧
    (fieldOf m'.dmem (out m) 0 = 0 →
      fieldOf m'.dmem (out m) 1 = (reg m .rsi).toNat ∧ fieldOf m'.dmem (out m) 2 = bs.length)

/-- **`core::str::from_utf8`'s contract.** -/
def FromUtf8Spec [Host] (S : Nat) : Prop :=
  ∀ bs, Spec (Kraken.label! ProverX64V3Clmul.Isa.ConvertsFromUtf8.entryLabel) (FromUtf8Pre S bs)
    (FromUtf8Post S bs)

end

public section

/-- The contract of `Shim/Start/Callees.lean` for fewer than `2 ^ 63` bytes. -/
theorem FromUtf8Spec.start [Host] {S : Nat} (h : FromUtf8Spec S) {bs : List UInt8} (hlt : bs.length < 2 ^ 63) :
    Spec (Kraken.label! ProverX64V3Clmul.Isa.ConvertsFromUtf8.entryLabel) (Start.FromUtf8Pre S bs)
      (Start.FromUtf8Post S bs) := fun m ⟨hdf, hsk, hS, hm, hnw, hap, hb, hl, hbnw, hba, ht⟩ ↦
  (h bs m ⟨hdf, hsk, hS, hm, hnw, hap, hb, hl, hlt, hbnw, fun _ ↦ hba, ht⟩).mono
    fun _ ⟨hpc, hsp, hsv, hdf', hso, _, hx⟩ ↦ ⟨hpc, hsp, hsv, hdf', hso, hx⟩

end

#guard_axioms FromUtf8Spec.start

end ProverX64V3Clmul.Shim.StartK
