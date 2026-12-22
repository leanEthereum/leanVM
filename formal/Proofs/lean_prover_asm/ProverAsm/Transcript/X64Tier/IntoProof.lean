module

public import ProverAsm.Transcript.X64Tier.IntoProof.Free

/-!
# `ProverState::into_proof` of the `x86v3clmul` tier meets its contract

`intoProof_correct`: the ingested code, placed, meets `IntoProofSpec` with the package-local
`IntoProofExtra` added to its precondition, given `do_reserve_and_handle`'s contract with
`ReserveSpecOwn`'s postcondition and `free`'s (`FreeSpec`). Both package-local pieces
(`IntoProof/Defs.lean`) are swapped for the Bridge's at the union refresh.

The proof: the prologue to the first loop's head (`Ctx.fromEntry`), then each cut's step
(`Ctx.from1` … `Ctx.from12r`) to another cut at a smaller measure `μ` or the end, tied by
`Cfg.spec2`.
-/

namespace ProverAsm.Transcript.X64Tier.IntoProof

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Transcript.ProverStateIntoProof

@[expose] public section

/-- `into_proof`'s contract, its precondition with `IntoProofExtra`. -/
def IntoProofSpecExtra [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sponge proof openings h, SpecOrStop (Kraken.label! intoProofSym)
    (fun m => IntoProofPre rt S σ sponge proof openings h m ∧ IntoProofExtra S σ h m)
    (IntoProofPost rt S σ proof openings h)

/-- `into_proof`'s ingested code, placed, meets its contract given `do_reserve_and_handle`'s (with
`ReserveSpecOwn`) and `free`'s. -/
def IntoProofCorrect : Prop :=
  ∀ [Host] {k : Nat} (_hPlaced : Placed code k) (rt : Runtime) (S : Nat)
    (_hReserve : ReserveSpecOwn rt S) (_hFree : FreeSpec rt S), IntoProofSpecExtra rt S

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {sponge : Sponge}
  {proof : List UInt8} {O : List (List UInt8)} {h : PsHeap} {m0 : MachineData}
  (hc : Ctx rt S σ0 sponge proof O h m0)

include hc

/-- **Each cut's step**: to the end or another cut at a smaller measure. -/
theorem Ctx.step (hR : ReserveSpecOwn rt S) (hF : FreeSpec rt S) {k : Nat} (hp : Placed code k)
    (j : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) (node j) (fact rt σ0 proof O h m0 j) g st) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 proof O h m0 st' ∨ ∃ j' g',
      At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) (node j') (fact rt σ0 proof O h m0 j') g' st' ∧
        μ O h j' g' st'.data < μ O h j g st.data) st := by
  match j, hA with
  | 0, hA =>
    exact (hc.from1 hp hA).mono fun _ ⟨g', h1⟩ =>
      h1.elim (fun h2 => .inr ⟨1, g', h2⟩) fun h2 => .inr ⟨3, g', h2⟩
  | 1, hA =>
    exact (hc.from3 hp hA).mono fun _ ⟨g', h1⟩ =>
      h1.elim (fun h2 => .inr ⟨6, g', h2⟩) fun h2 => .inr ⟨2, g', h2⟩
  | 2, hA =>
    exact (hc.from3b hp hA).mono fun _ ⟨g', h1⟩ =>
      h1.elim (fun h2 => .inr ⟨1, g', h2⟩) fun h2 => .inr ⟨3, g', h2⟩
  | 3, hA =>
    exact (hc.from6 hR hp hA).mono fun _ h1 =>
      h1.elim (fun h2 => .inl (.inr h2)) fun ⟨g', h2⟩ =>
        h2.elim (fun h3 => .inr ⟨4, g', h3⟩) fun h3 => .inr ⟨5, g', h3⟩
  | 4, hA =>
    exact (hc.fromR hp hA).mono fun _ h1 =>
      h1.elim (fun h2 => .inl (.inr h2)) fun ⟨g', h2⟩ =>
        h2.elim (fun h3 => .inr ⟨4, g', h3⟩) fun h3 => .inr ⟨5, g', h3⟩
  | 5, hA =>
    exact (hc.from8 hp hA).mono fun _ ⟨g', h1⟩ => .inr ⟨0, g', h1⟩
  | 6, hA =>
    exact (hc.from10 hF hp hA).mono fun _ h1 =>
      h1.elim .inl fun ⟨g', h2⟩ => .inr ⟨7, g', h2⟩
  | 7, hA =>
    exact (hc.from12 hF hp hA).mono fun _ h1 =>
      h1.elim .inl fun ⟨g', h2⟩ =>
        h2.elim (fun h3 => .inr ⟨7, g', h3⟩) fun h3 => .inr ⟨8, g', h3⟩
  | _ + 8, hA =>
    exact (hc.from12r hF hp hA).mono fun _ h1 =>
      h1.elim .inl fun ⟨g', h2⟩ => .inr ⟨7, g', h2⟩

/-- **The function from its entry.** -/
theorem Ctx.run (hR : ReserveSpecOwn rt S) (hF : FreeSpec rt S) {k : Nat} (hp : Placed code k) :
    Eventually (step1 Host.exe) (Done rt S σ0 proof O h m0) ⟨m0, Host.addrOf k⟩ :=
  (hc.fromEntry hp).bind fun _ ⟨_, hA⟩ =>
    Cfg.spec2 node (fun _ => Hp S σ0 h m0) (fact rt σ0 proof O h m0) (μ O h)
      (hc.step hR hF hp) (j := 0) hA

end

/-- **`into_proof` meets its contract.** -/
theorem intoProof_correct : IntoProofCorrect := by
  intro _ k hp rt S hR hF σ sponge proof openings h m0 hpre
  have hl : Kraken.label! intoProofSym = Host.addrOf k := hp.label (j := 0) rfl
  rw [hl]
  exact Ctx.run hpre hR hF hp

end

end ProverAsm.Transcript.X64Tier.IntoProof
