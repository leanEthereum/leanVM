module

public import ProverX64V3Clmul.Shim.Start.Callees

/-!
# `string_of`'s and `decode_hint`'s contracts, with the hole left alone

`StringOfSpec` and `DecodeHintSpec` here are those of `Shim/Start/Callees.lean` with `HoleKept` at the return; `StringOfSpec` also says that a new block is not at the
address `0` and has fewer than `2 ^ 63` bytes. The definitions there keep their text; `StringOfSpec.start` and `DecodeHintSpec.start` give them back. A caller that must leave the hole alone needs the clause.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Shim.DecodeOp (u32At)
open ProverX64V3Clmul.Shim.Start (DecodeHintPre StatusRHintAt recWords)

@[expose] public section

/-- **`string_of(out, ptr, len)`'s contract** (RDI, RSI, RDX) on the bytes `bs` at RSI: the frame's
precondition with `out` (24 bytes); the bytes data memory, off the stack and the runtime's memory.
After: the hole left alone (`HoleKept`); memory changed in `out` (`RtPost`), the
runtime giving nothing; `out` the status
`ALLOC_FAILED` (word `0` all ones, the `u32` `4` at `8`, the live blocks unchanged), or the `String`
of `bs`: capacity and length `len` (below `2 ^ 63`), its bytes `bs` in a new block of `len` bytes at a
nonzero address (none, the pointer `1`, for `len = 0`). -/
def StringOfSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (bs : List UInt8), Spec (Kraken.label! ProverX64V3Clmul.Prove.LeanvmProverPinStringOf.entryLabel)
    (fun m ↦ Callees.FPre rt S σ [(.rdi, 24)] m ∧ BytesAt m.dmem (reg m .rsi) bs ∧
      bs.length = (reg m .rdx).toNat ∧ NoWrap (reg m .rsi) bs.length ∧
      ∀ i < bs.length, ¬ σ.own (reg m .rsi + BitVec.ofNat 64 i) ∧
        ¬ scratchRet m S (reg m .rsi + BitVec.ofNat 64 i))
    (fun m m' ↦ let o := reg m .rdi; let n := bs.length; let q := fieldOf m'.dmem o 1
      m'.df = false ∧ HoleKept m m' ∧ ∃ σ', RtPost rt S σ σ' (InRange o 24) m m' ∧ NoGift σ σ' m ∧
        ((fieldOf m'.dmem o 0 = 2 ^ 64 - 1 ∧ u32At m'.dmem o 8 = ProverAsm.Model.Shim.allocFailed ∧
            σ'.live = σ.live) ∨
          (fieldOf m'.dmem o 0 = n ∧ fieldOf m'.dmem o 2 = n ∧
            ((n = 0 ∧ q = 1 ∧ σ'.live = σ.live) ∨
              (n ≠ 0 ∧ BitVec.ofNat 64 q ≠ 0 ∧ n < 2 ^ 63 ∧ Handed S σ σ' (fun _ ↦ False) m m' (BitVec.ofNat 64 q) n ∧
                BytesAt m'.dmem (BitVec.ofNat 64 q) bs ∧ σ'.live = (BitVec.ofNat 64 q, n) :: σ.live)))))

/-- **`decode_hint`'s postcondition**: memory changed in `out` and `arm` (`RtPost`), the runtime
giving nothing; for some oracle `o` the model's `decodeHint` consumes whole, its result at `out`
(`StatusRHintAt`, `Consumes`); on success the slice at `arm` advanced past the sizes used (its
pointer modulo `2^64`), the hint's blocks
(`rhintBlocks`) handed out and live, and on failure the live blocks unchanged. The hole is left
alone (`HoleKept`: `decode_hint` writes only data memory, and its callees' posts state it). -/
def DecodeHintPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (names : List String)
    (arms : List Nat) (m m' : MachineData) : Prop :=
  let o := reg m .rdi; let arm := reg m .r8
  m'.df = false ∧ ∃ σ', RtPost rt S σ σ' (fun p ↦ InRange o 40 p ∨ InRange arm 16 p) m m' ∧
    NoGift σ σ' m ∧ HoleKept m m' ∧ ∃ (orc : List Bool) (r : Except Nat (RHint × List Nat)),
      ProverAsm.Model.Shim.Consumes
        (ProverAsm.Model.Shim.decodeHint (recWords m.dmem (reg m .rsi)) names arms) orc r ∧
      match r with
      | .error s => StatusRHintAt m'.dmem o (.error s) ∧ σ'.live = σ.live
      | .ok (h, arms') => StatusRHintAt (restrict m'.dmem ((o, 40) ::
            ProverAsm.Model.End.rhintBlocks m'.dmem o)) o (.ok h) ∧
          fieldOf m'.dmem arm 1 = arms'.length ∧
          fieldOf m'.dmem arm 0 = (fieldOf m.dmem arm 0 + 8 * (arms.length - arms'.length)) % 2 ^ 64 ∧
          (∀ b ∈ ProverAsm.Model.End.rhintBlocks m'.dmem o, Handed S σ σ' (fun _ ↦ False) m m' b.1 b.2) ∧
          σ'.live = ProverAsm.Model.End.rhintBlocks m'.dmem o ++ σ.live

/-- **`decode_hint`'s contract.** -/
def DecodeHintSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ names arms, Spec (Kraken.label! ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint.entryLabel)
    (DecodeHintPre rt S σ names arms) (DecodeHintPost rt S σ names arms)

end

public section

variable [Host] {rt : Runtime} {S : Nat}

/-- The contract of `Shim/Start/Callees.lean`. -/
theorem StringOfSpec.start (h : StringOfSpec rt S) : Start.StringOfSpec rt S := fun σ bs m hm ↦
  (h σ bs m hm).mono fun _ ⟨hpc, hsp, hdf, _, σ', hrt, hng, hx⟩ ↦
    ⟨hpc, hsp, hdf, σ', hrt, hng, hx.imp_right fun ⟨h0, h2, hx⟩ ↦ ⟨h0, h2, hx.imp_right fun ⟨hn, _, _, hx⟩ ↦ ⟨hn, hx⟩⟩⟩

/-- The contract of `Shim/Start/Callees.lean`. -/
theorem DecodeHintSpec.start (h : DecodeHintSpec rt S) : Start.DecodeHintSpec rt S := fun σ names arms m hm ↦
  (h σ names arms m hm).mono fun _ ⟨hpc, hsp, hdf, σ', hrt, hng, _, hx⟩ ↦ ⟨hpc, hsp, hdf, σ', hrt, hng, hx⟩

end

#guard_axioms StringOfSpec.start
#guard_axioms DecodeHintSpec.start

end ProverX64V3Clmul.Shim.StartK
