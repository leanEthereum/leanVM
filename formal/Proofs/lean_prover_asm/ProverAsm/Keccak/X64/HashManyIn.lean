module

public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.WalkIn
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Bridge.ProverAsm.Statement.Keccak.Contracts

/-!
# `hash_many_from_state_uninit`'s contract, its accesses confined

`HashManySpecIn S`: `HashManySpec S`, each step of the run reading only `hashManyRd` and writing only
`hashManyWr` of the entry state, a call of `memcpy` one step within them (`step0In`, `LeafCallIn`).
`hash_many` reads its stack and return address, the inputs at RDI, the state at RCX, `out`, the tables
of `hashManyTables` and `memcpy`'s GOT slot; it writes its stack and return address and `out`.

For a caller's proof under `step0In` within larger sets:

- `HashManySpecIn.specR`: `hash_many`'s contract as one `SpecR` of the caller's step relation;
- `memcpy_specR`, `memset_specR`: the C library's calls as one `LeafCallIn` step.
-/

namespace ProverAsm.Keccak.X64

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Keccak

@[expose] public section

section
variable [Kraken.Labels]

/-- **What `hash_many` writes**, entered at `m`: its `hashManyStack S` bytes of stack and the return
address, and `out` (R8, R9 bytes). -/
def hashManyWr (S : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m (hashManyStack S) q ∨ InRange (reg m .r8) (reg m .r9).toNat q

/-- **What `hash_many` reads**: what it writes, the inputs (RDI, RSI bytes), the state (RCX, 200 bytes),
the tables and `memcpy`'s GOT slot. -/
def hashManyRd (S : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  hashManyWr S m q ∨ InRange (reg m .rdi) (reg m .rsi).toNat q ∨ InRange (reg m .rcx) 200 q ∨
    (∃ t ∈ tableRegions hashManyTables, InRange t.1 t.2 q) ∨ InRange (gotAddr "memcpy") 8 q

end

/-- **`hash_many_from_state_uninit`'s contract, its accesses confined**, with a scratch stack of `S`
bytes for `memcpy`, for every runtime `rt` (a step of `step0In` only names it for `calloc`). -/
def HashManySpecIn [Host] (S : Nat) : Prop :=
  ∀ rt, rt.budget ≤ S → ∀ m, HashManyPre S m →
    Eventually (step0In Host.exe rt (hashManyRd S m) (hashManyWr S m)) (RetOf (HashManyPost S) m)
      ⟨m, Kraken.label! hashManySym⟩

section
variable [Host] {rt : Runtime} {Rd Wr : BitVec 64 → Prop}

/-- A run under `step0In` within `Rd` and `Wr` is one within any larger sets. -/
theorem step0In_mono {Rd' Wr' : BitVec 64 → Prop} (hRd : ∀ q, Rd q → Rd' q) (hWr : ∀ q, Wr q → Wr' q)
    {exe : Executable} {st : MachineState} {post : MachineState → Prop}
    (h : step0In exe rt Rd Wr st post) : step0In exe rt Rd' Wr' st post := by
  rcases h with h | (⟨S, hb, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, hb, h1, h2, h3, h4, h5, h6⟩ |
    ⟨S, hb, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, hb, h1, h2, h3, h4, h5, h6⟩) | ⟨S, σ, hb, h1, h2, h3, h4, h5, h6⟩
  · exact .inl (step1Acc_iff.mp (Kraken.Effects.AllAcc.mono hRd hWr (step1Acc_iff.mpr h)))
  · exact .inr (.inl (.inl ⟨S, hb, h1, h2, h3, h4, fun q hq ↦ hRd q (h5 q hq), fun q hq ↦ hWr q (h6 q hq), h7⟩))
  · exact .inr (.inl (.inr (.inl
      ⟨S, hb, h1, h2, h3, fun q hq ↦ hRd q (h4 q hq), fun q hq ↦ hWr q (h5 q hq), h6⟩)))
  · exact .inr (.inl (.inr (.inr (.inl
      ⟨S, hb, h1, h2, h3, h4, fun q hq ↦ hRd q (h5 q hq), fun q hq ↦ hWr q (h6 q hq), h7⟩))))
  · exact .inr (.inl (.inr (.inr (.inr
      ⟨S, hb, h1, h2, h3, fun q hq ↦ hRd q (h4 q hq), fun q hq ↦ hWr q (h5 q hq), h6⟩))))
  · exact .inr (.inr
      ⟨S, σ, hb, h1, h2, h3, h4, fun q hq ↦ ⟨hRd q (h5 q hq).1, hWr q (h5 q hq).2⟩, h6⟩)

/-- **`hash_many`'s confined contract as a call of a caller's run** within `Rd` and `Wr`, which hold
`hash_many`'s accesses. -/
theorem HashManySpecIn.specR {S : Nat} (h : HashManySpecIn S) (hb : rt.budget ≤ S) :
    SpecR (step0In Host.exe rt Rd Wr) (Kraken.label! hashManySym)
      (fun m ↦ HashManyPre S m ∧ (∀ q, hashManyRd S m q → Rd q) ∧ ∀ q, hashManyWr S m q → Wr q)
      (HashManyPost S) :=
  fun m ⟨hpre, hRd, hWr⟩ ↦ Eventually.of_imp (fun _ _ h ↦ step0In_mono hRd hWr h) (h rt hb m hpre)

/-- **A call of `memcpy`, one step** within `Rd` and `Wr`, which hold its source, its destination and
its stack. -/
theorem memcpy_specR {S : Nat} (hb : rt.budget ≤ S) :
    SpecR (step0In Host.exe rt Rd Wr) (Kraken.label! "memcpy")
      (fun m ↦ MemcpyPre m ∧ StackOk m S ∧ m.df = false ∧
        (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q ∨ scratchRet m S q → Rd q) ∧
        ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q → Wr q)
      (fun m m' ↦ UpToScratch S MemcpyPost m m' ∧ m'.df = false) :=
  fun _ ⟨h1, h2, h3, h4, h5⟩ ↦
    .step _ _ (.inr (.inl (.inl ⟨S, hb, rfl, h1, h2, h3, h4, h5, fun _ h ↦ h⟩))) fun _ h ↦ .done _ h

/-- **A call of `memset`, one step** within `Rd` and `Wr`, which hold its destination and its stack. -/
theorem memset_specR {S : Nat} (hb : rt.budget ≤ S) :
    SpecR (step0In Host.exe rt Rd Wr) (Kraken.label! "memset")
      (fun m ↦ MemsetPre m ∧ StackOk m S ∧ m.df = false ∧ (∀ q, scratchRet m S q → Rd q) ∧
        ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q → Wr q)
      (fun m m' ↦ UpToScratch S MemsetPost m m' ∧ m'.df = false) :=
  fun _ ⟨h1, h2, h3, h4, h5⟩ ↦
    .step _ _ (.inr (.inl (.inr (.inr (.inl ⟨S, hb, rfl, h1, h2, h3, h4, h5, fun _ h ↦ h⟩))))) fun _ h ↦ .done _ h

end

end

end ProverAsm.Keccak.X64
