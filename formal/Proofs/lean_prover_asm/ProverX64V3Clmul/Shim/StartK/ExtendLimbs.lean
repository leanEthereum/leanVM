module

public import ProverX64V3Clmul.Shim.Start.Callees

/-!
# `Vec<F192>::extend_trusted`'s contract, with the hole left alone

`ExtendLimbsSpec` here implies the one of `Shim/Start/Callees.lean`, which keeps its text (`ExtendLimbsSpec.start`). It asks for less: the triples may touch a GOT slot,
an empty source may lie anywhere, and the end is the start plus the length modulo `2 ^ 64`. It also says that the hole is left alone at the return (`HoleKept`).
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement.TranscriptTier (Disjoint stackRegion NotOwned)

@[expose] public section

/-- **`Vec<F192>::extend_trusted(vec, begin, end)`'s contract** (RDI, RSI, RDX) over the value
triples `[u64; 3]` from RSI to RDX (`F192::from_limbs`, their 24 bytes as they are), the `Vec`
holding room for them: the `vec`'s 24 bytes data memory, its buffer `(ptr, 24 · cap)` live; for a
nonempty source, the triples, the buffer, the `vec` and the stack apart (an empty source and a
buffer of none may both be the dangling `8`); the triples none of the runtime's memory (the
function only reads them). After: the triples' bytes copied after the `len` elements, the length
`len + n`; memory changed in the `Vec` and its buffer; no allocation; the hole left alone
(`HoleKept`). -/
def ExtendLimbsSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (vs : List UInt8), Spec (Kraken.label! ProverX64V3Clmul.Prove.DecodeClosure7Map.entryLabel)
    (fun m ↦ let v := reg m .rdi; let cap := fieldOf m.dmem v 0
        let ptr := BitVec.ofNat 64 (fieldOf m.dmem v 1); let len := fieldOf m.dmem v 2
      Callees.FPre rt S σ [(.rdi, 24)] m ∧ BytesAt m.dmem (reg m .rsi) vs ∧
        reg m .rdx = reg m .rsi + BitVec.ofNat 64 vs.length ∧ vs.length % 24 = 0 ∧
        len + vs.length / 24 ≤ cap ∧ 24 * cap < 2 ^ 63 ∧ (cap ≠ 0 → (ptr, 24 * cap) ∈ σ.live) ∧
        (vs.length ≠ 0 → Disjoint [(reg m .rsi, vs.length), (ptr, 24 * cap), (v, 24), stackRegion m S]) ∧
        NotOwned σ [(reg m .rsi, vs.length)])
    (fun m m' ↦ let v := reg m .rdi; let ptr := BitVec.ofNat 64 (fieldOf m.dmem v 1)
        let len := fieldOf m.dmem v 2
      m'.df = false ∧ ∃ σ', RtPost rt S σ σ' (fun p ↦ InRange v 24 p ∨
          InRange (ptr + BitVec.ofNat 64 (24 * len)) vs.length p) m m' ∧ NoGift σ σ' m ∧
        σ'.live = σ.live ∧ fieldOf m'.dmem v 0 = fieldOf m.dmem v 0 ∧
        fieldOf m'.dmem v 1 = fieldOf m.dmem v 1 ∧ fieldOf m'.dmem v 2 = len + vs.length / 24 ∧
        BytesAt m'.dmem (ptr + BitVec.ofNat 64 (24 * len)) vs ∧ HoleKept m m')

end

public section

/-- The contract of `Shim/Start/Callees.lean`. -/
theorem ExtendLimbsSpec.start [Host] {rt : Runtime} {S : Nat} (h : ExtendLimbsSpec rt S) :
    Start.ExtendLimbsSpec rt S := fun σ vs m ⟨hF, hb, hend, h24, hroom, hcap, hlive, hdis, hown, _⟩ ↦ by
  have hrdx : reg m .rdx = reg m .rsi + BitVec.ofNat 64 vs.length := by
    apply BitVec.eq_of_toNat_eq
    have hlt := (reg m .rdx).isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact (h σ vs m ⟨hF, hb, hrdx, h24, hroom, hcap, hlive, fun _ ↦ hdis, hown⟩).mono
    fun _ ⟨hpc, hsp, hdf, σ', hrt, hng, hl, h0, h1, h2, hbs, _⟩ ↦
      ⟨hpc, hsp, hdf, σ', hrt, hng, hl, h0, h1, h2, hbs⟩

end

#guard_axioms ExtendLimbsSpec.start

end ProverX64V3Clmul.Shim.StartK
