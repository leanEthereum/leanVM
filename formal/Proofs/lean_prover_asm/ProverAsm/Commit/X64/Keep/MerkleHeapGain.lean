module

public import ProverAsm.Commit.X64.Keep.MerklePost

/-!
# The Merkle job's heap gains only the fresh flags' block (untrusted, lane B)

Lane B's counter line (`b-counter-prop-wip`, `ProverAsm/Runtime/DrainCounter.lean`) keeps the job's heap off the
pool's counter across the claims (`heap_rounds`) on a per-claim premise, `HeapGain H σ T lines x x'`: every block
of the heap after a claim, `H x'`, is a block of `H x`, or was not live in the runtime `σ` at `x`, or was an old
scratch line. For the Merkle job `H` is `merkleHeap p`, the flags' block once the `OnceLock` is done. This line
(lane A's `a-nttlin`) does not have `DrainCounter`, so the premise is spelled out here (`MerkleHeapGain`, on the
memories), definitionally `HeapGain (merkleHeap p) σ T lines x x'` on `x.dmem` and `x'.dmem`.

At `absorb`'s return (`AbsorbRetM`, from its entry `m0` with the runtime at `σ0`, with the SAME runtime
witnesses `AbsorbRetM` states, `σ0` the call's and the `σ` it returns), the heap is the call's flags' block `fl`
(`merkleHeap_ret`), and (`merkleHeapGain_ret`):
- (1) the flags already allocated at `m0` (`flagsOf … = some f`): `fl = f`, a block of the heap at `m0`
  (`merkleHeap_of_flagsOf`);
- (2) the flags not allocated: `fl` is the block `absorb` hands out (`Fresh`, through `OnceInitPost`), not live
  at `m0`.
(3) Along a claim's sink calls, each from the runtime the previous one returns, which keeps the live blocks
(`AbsorbRetM`'s `KeepsLive`), the premise composes (`MerkleHeapGain.trans`), and it moves to memory that agrees
on the builder's header (`MerkleHeapGain.of_heap_eq`, with `merkleHeap_ignores` for the sink's `patch`).

OPEN: the HandOver claim's chaining of its sink calls to the claim's `ClaimPost` (lane A's claim proof) and the
use at `drain` (`DrainCounter.heap_rounds`). Not built: no build area for this line within the disk budget.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
  ProverAsm.Statement.Keccak
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- **The Merkle heap gains only fresh blocks** from `d` to `d'`, the runtime at `σ` at `d`: every block of
`merkleHeap p d'` is one of `merkleHeap p d`, or was not live in `σ`, or was an old scratch line
(`DrainCounter.HeapGain`'s body). -/
def MerkleHeapGain (p : BitVec 64) (σ : RtState) (T : Nat) (lines : Nat → BitVec 64 × Nat) (d d' : DataMem) :
    Prop :=
  ∀ b ∈ merkleHeap p d', b ∈ merkleHeap p d ∨ b ∉ σ.live ∨ ∃ j < T, b = lineBlock (lines j)

/-- Allocated flags are the heap's block. -/
theorem merkleHeap_of_flagsOf {p : BitVec 64} {d : DataMem} {f : BitVec 64 × Nat}
    (h : flagsOf p d = some f) : f ∈ merkleHeap p d := by
  unfold flagsOf at h
  split at h
  · cases h
    exact mem_merkleHeap_iff.mpr ⟨‹_›, rfl⟩
  · cases h

/-- **Across consecutive calls**, the second from the runtime the first returns, which keeps the live blocks. -/
theorem MerkleHeapGain.trans {p : BitVec 64} {σ0 σ1 : RtState} {T : Nat} {lines : Nat → BitVec 64 × Nat}
    {d0 d1 d2 : DataMem} (h01 : MerkleHeapGain p σ0 T lines d0 d1) (h12 : MerkleHeapGain p σ1 T lines d1 d2)
    (hk : KeepsLive σ0 σ1) : MerkleHeapGain p σ0 T lines d0 d2 := fun b hb ↦ by
  rcases h12 b hb with h | h | h
  · exact h01 b h
  · exact .inr (.inl fun h0 ↦ h (hk b h0))
  · exact .inr (.inr h)

/-- **To memory with the same heap** (the builder's header kept: `merkleHeap_ignores`). -/
theorem MerkleHeapGain.of_heap_eq {p : BitVec 64} {σ : RtState} {T : Nat} {lines : Nat → BitVec 64 × Nat}
    {d d' d'' : DataMem} (h : MerkleHeapGain p σ T lines d d') (he : merkleHeap p d'' = merkleHeap p d') :
    MerkleHeapGain p σ T lines d d'' := fun b hb ↦ h b (he ▸ hb)

section
variable [Host] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
  {m0 : MachineData} {s : MachineState}

/-- **At `absorb`'s return the heap is the call's flags' block** `fl`, with `AbsorbRetM`'s own witnesses: the
runtime `σ` it returns, its live blocks those of `σ0` or the fresh flags', the flags fresh if they were not
allocated, else the entry's. (`merkle_post_of_ret`'s `hHs`, from the header `BuilderAt` gives.) -/
theorem merkleHeap_ret (hret : AbsorbRetM rt S lanes σ0 st np up ups fp done first xs m0 s) :
    ∃ σ fl, KeepsLive σ0 σ ∧ (∀ b ∈ σ.live, b ∈ σ0.live ∨ (fp = none ∧ b = fl)) ∧
      (fp = none → Fresh S σ0 σ m0 s.data fl.1 fl.2) ∧ (∀ f, fp = some f → fl = f) ∧
      merkleHeap (reg m0 .rdi) s.data.dmem = [fl] := by
  obtain ⟨-, -, -, -, -, σ, fl, -, -, hkl, hlv, hfresh, hsome, hB', -, -, -⟩ := hret
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w0, u288, u296, -⟩ := id hB'
  have hPs : flagsPtr (reg m0 .rdi) s.data.dmem = fl.1 := by
    show BitVec.ofNat 64 (wordOf _ (off (reg m0 .rdi) 288) 8) = _
    rw [wordOf_of_usizeAt u288, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hLs : flagsLen (reg m0 .rdi) s.data.dmem = fl.2 := wordOf_of_usizeAt u296
  have hOs : OnceDone (reg m0 .rdi) s.data.dmem := w0.2
  refine ⟨σ, fl, hkl, hlv, hfresh, hsome, ?_⟩
  unfold merkleHeap
  split
  · rw [hPs, hLs]
  · exact absurd hOs ‹_›

/-- **The heap gains only the fresh flags' block across `absorb`** (1) and (2), from its entry `m0` to its
return, with the runtime at `σ0` at the entry, the builder at RDI: the flags the entry's (`flagsOf`). -/
theorem merkleHeapGain_ret {T : Nat} {lines : Nat → BitVec 64 × Nat}
    (hret : AbsorbRetM rt S lanes σ0 st np up ups (flagsOf (reg m0 .rdi) m0.dmem) done first xs m0 s) :
    MerkleHeapGain (reg m0 .rdi) σ0 T lines m0.dmem s.data.dmem := by
  obtain ⟨σ, fl, -, -, hfresh, hsome, hH⟩ := merkleHeap_ret hret
  intro b hb
  rw [hH, List.mem_singleton] at hb
  -- keep `fl` (a `subst` would eliminate it for `b`)
  rw [hb]
  rcases hfo : flagsOf (reg m0 .rdi) m0.dmem with _ | f
  · -- (2) the fresh allocation: not live at the entry
    exact .inr (.inl (hfresh hfo).2.2)
  · -- (1) the flags already allocated: the entry's block
    have e : fl = f := hsome f hfo
    subst e
    exact .inl (merkleHeap_of_flagsOf hfo)

end

end

end ProverAsm.Commit.X64.Keep
