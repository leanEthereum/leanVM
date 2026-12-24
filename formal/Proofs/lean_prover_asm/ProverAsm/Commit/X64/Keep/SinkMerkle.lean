module

public import ProverAsm.Commit.X64.Keep.SinkSteps
public import ProverAsm.Contract.Commit.MerklePre

/-!
# The Merkle sink's job meets the sink's contract

The job `merkleJob … (merkleEff cx …) (MerklePre …)`, its block effect the one-block claim's steps
(`merkleEff`, definitionally `closure_stepwise`'s `heff`), meets `SinkSpec` once the closure's calls are cut into
those steps (`ClosureMatchesSteps`, with no precondition beyond the sink's), and `SinkJob.Steps` by
`merkleJob_steps`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

section
variable [Host]

/-- **The Merkle sink's job meets the sink's contract and `Steps`**, the flags placed at `a`: the closure's
calls cut into the one-block claim's steps (`hm`), and `merkleJob_steps`' layout, flags, leaves, read bytes and
rows. -/
theorem merkleJob_spec {rt : Runtime} {S : Nat} {sink : Sink} {J : BitVec 64 → Prop}
    {H : DataMem → List (BitVec 64 × Nat)} {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64}
    {N cut wt : Nat} {lh : LeafHasher} {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop}
    {blk : Nat → List K} {a : BitVec 64}
    (hm : Sink.ClosureMatchesSteps rt S sink
      (merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
        (MerklePre cx p base uptr N cut Arena Free wt blk)) J H (cstep cx p base uptr N cut Arena fun _ ↦ a) l0
      cx.sh.b fun _ _ _ ↦ True)
    (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hN : N = 2 ^ cx.sh.h) (hFR : ∀ q, MerkleInst.F p q → ¬ MerkleRead p units N tabs q)
    (hlen : ∀ f, 8 * (blk f).length = 2 ^ cx.sh.b * lh.rowBytes) (hrb : 0 < lh.rowBytes) :
    SinkSpec rt S sink (merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
        (MerklePre cx p base uptr N cut Arena Free wt blk)) J H ∧
      (merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
        (MerklePre cx p base uptr N cut Arena Free wt blk)).Steps :=
  ⟨fun σ k first xs m hP ↦ Sink.closure_stepwise (fun _ _ _ _ ↦ rfl) hm σ k first xs m ⟨hP, trivial⟩,
    merkleJob_steps hL hfa hN hFR hlen hrb⟩

end

#guard_axioms merkleJob_spec

end

end ProverAsm.Commit.X64.Keep
