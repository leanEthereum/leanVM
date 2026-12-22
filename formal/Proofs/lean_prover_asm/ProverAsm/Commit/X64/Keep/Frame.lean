module

public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# What `commit_keeping`'s fragment needs of its enclosing frame, beyond `CommitPre`

`CommitPre` states the clobbered slots of `proveCommitLoc.frame` mapped and apart from the arguments, but not
the rest of the enclosing frame the fragment reads (`136`, `920`, `1696`, `1832`, `1840`, `1992`, `2000`), nor
that the frame is none of the runtime's, the pool's or the workers' scratches' memory, which its callees'
returns (`RtPost`, `DispatchPost`) may rewrite; nor that `TOPOLOGY` and the GOT slots the fragment reads are
apart from the frame. `CommitFrame` is those facts, a hypothesis of the fragment's proof until `CommitPre`
states them (the statement change of `prover-fv/a-commitpre`, with RSP `0` modulo `16` at the fragment's
start: the body's RSP, at which the fragment calls its callees).

The frame here is the `2896` bytes from the callees' return slot, 8 below RSP, to `2888` above RSP (the last
slot the fragment writes, `ProverData`'s `row_words` at `2880`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- The GOT slots `commit_keeping`'s fragment calls through. -/
def keepGot : List Label := ["malloc", "free", "memcpy"]

/-- **The enclosing frame of `commit_keeping`'s fragment**, at its start `m`, with the runtime at `σ`, the pool
at `pool`, `wp` of `T` workers and their scratches `sc`: the `2888` bytes from RSP mapped and not wrapping
(RSP at least `8`, so the return slot below it too); none of the frame's `2896` bytes from RSP − 8 the
runtime's, the pool's or a worker scratch's; `TOPOLOGY`'s `20` bytes not wrapping, none of the runtime's or the
pool's, and apart from the frame; the GOT slots of `keepGot` apart from the frame. -/
def CommitFrame [Kraken.Labels] (σ : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (m : MachineData) :
    Prop :=
  let f := rspOf m - BitVec.ofNat 64 8
  8 ≤ (rspOf m).toNat ∧ NoWrap (rspOf m) 2888 ∧ Mapped m.dmem (rspOf m) 2888 ∧
    (∀ i < 2896, ¬ σ.own (off f i) ∧ ¬ PoolMem pool wp T m.dmem (off f i) ∧
      ¬ InRegions (sc.regions T) (off f i)) ∧
    NoWrap (addrOf topologyLabel) 20 ∧
    (∀ i < 20, ¬ σ.own (off (addrOf topologyLabel) i) ∧
      ¬ PoolMem pool wp T m.dmem (off (addrOf topologyLabel) i)) ∧
    Apart f 2896 (addrOf topologyLabel) 20 ∧ ∀ l ∈ keepGot, Apart f 2896 (gotAddr l) 8

end

end ProverAsm.Commit.X64.Keep
