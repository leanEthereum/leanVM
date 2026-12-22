module

public import ProverAsm.Commit.X64.Keep.Sink
public import ProverAsm.Commit.X64.Absorb.ASink
public import ProverAsm.Heavy

/-!
# `commit_keeping`'s sink closure absorbs

The closure tail-jumps to `absorb` with RDI the builder's address from its environment (`closure_spec`).
From `absorb`'s contract it returns in `absorb`'s post from that state (`closure_absorbs`), and memory that
represents the builder at the call represents at the return the model's `absorb` of the rows with the block
done (`closure_rep`, by `merkleRep_absorb`).
-/

namespace ProverAsm.Commit.X64.Keep.Sink

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverX64V3Clmul.Whir.Closure0Closure0

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat}

/-- The closure's entry: its return address and its environment's word mapped and not wrapping. -/
def ClosureEntry (m : MachineData) : Prop :=
  Mapped m.dmem (rspOf m) 8 ∧ NoWrap (rspOf m) 8 ∧ Mapped m.dmem (reg m .rdi) 8 ∧ NoWrap (reg m .rdi) 8

/-- **The sink closure returns in `absorb`'s contract**: from an entry whose state at `absorb`'s entry
(`Tail`) meets `AbsorbPre`, the closure returns in `AbsorbPost` from that state, or stops. -/
theorem closure_absorbs (hp : Placed code k) (hk : Kraken.Labels.label! closureLabel = Host.addrOf k)
    (habs : AbsorbSpec rt S lanes) (σ : RtState) (st : Builder) (np up : BitVec 64) (ups : List (BitVec 64))
    (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat) (xs : List K) :
    SpecOrStop (Kraken.Labels.label! closureLabel)
      (fun m => ClosureEntry m ∧ ∀ m1, Tail m m1 → AbsorbPre rt S lanes σ st np up ups fp done first xs m1)
      (fun m m' => ∃ m1, Tail m m1 ∧ AbsorbPost rt S lanes σ st np up ups fp done first xs m1 m') :=
  closure_spec hp hk (habs σ st np up ups fp done first xs) fun _ ⟨⟨h1, h2, h3, h4⟩, hpre⟩ =>
    ⟨h1, h2, h3, h4, fun m1 ht => ⟨hpre m1 ht, fun _ hq => ⟨m1, ht, hq⟩⟩⟩

/-- **The sink closure absorbs**: from an entry whose memory represents the builder `st` (`RepMem`, its
nodes' buffer `np`, level `j`'s counters `uptr j = ups[j]`) and whose state at `absorb`'s entry meets
`AbsorbPre`, the closure returns with memory representing the model's `absorb` of the rows and the block
done (`MerkleRep` of the builder at the environment's word, `N / rows` flags), or stops. -/
theorem closure_rep (hp : Placed code k) (hk : Kraken.Labels.label! closureLabel = Host.addrOf k)
    (habs : AbsorbSpec rt S lanes) (σ : RtState) (st : Builder) (np up : BitVec 64) (ups : List (BitVec 64))
    (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat) (xs : List K)
    {uptr : Nat → BitVec 64} {N cut : Nat} {d0 : DataMem} (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j]) :
    SpecOrStop (Kraken.Labels.label! closureLabel)
      (fun m => ClosureEntry m ∧ RepMem np uptr N cut d0 m.dmem st ∧
        ∀ m1, Tail m m1 → AbsorbPre rt S lanes σ st np up ups fp done first xs m1)
      (fun m m' => MerkleRep (word m.dmem (reg m .rdi)) np uptr N cut d0
        (st.numLeaves / (rowsOf st.leaves.rowBytes xs).length) m'.dmem
        (st.absorb keccakF1600 first (rowsOf st.leaves.rowBytes xs))
        (fun g ↦ done g || g == first / (rowsOf st.leaves.rowBytes xs).length)) :=
  closure_spec hp hk (habs σ st np up ups fp done first xs) fun m ⟨⟨h1, h2, h3, h4⟩, hrep, hpre⟩ =>
    ⟨h1, h2, h3, h4, fun m1 ht => ⟨hpre m1 ht, fun m' hq => by
      have hm := ProverAsm.Commit.X64.Absorb.merkleRep_absorb (hpre m1 ht) hq (by rw [ht.1]; exact hrep)
        huptr rfl
      rwa [ht.2.2.1] at hm⟩⟩

end

end

#guard_axioms closure_absorbs
#guard_axioms closure_rep

end ProverAsm.Commit.X64.Keep.Sink
