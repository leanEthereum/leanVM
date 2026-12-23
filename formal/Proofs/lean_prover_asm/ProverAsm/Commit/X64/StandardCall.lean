module

public import ProverAsm.Commit.X64.StandardUnroll

/-!
# `standard`'s calls after the entry

Every call `standard` makes from its frame starts with RSP at `frameLo` (the frame's base less the return
address), `6640` bytes under the entry's RSP; the callee's stack, its `Sc` bytes below, is part of the entry's.

- `Callees`: the callees' contracts, with a stack of `Sc` bytes;
- `Traj.frame_not_own`, `frame_rt_keep`, `frame_libc_keep`: a frame byte at or above the call's RSP is kept by a
  call into the runtime (`RtPost`) and by `memcpy`, `memset` (`UpToScratch`);
- `W_rt_keep`, `W_libc_keep`: so are the frame's words and the words of the live blocks the callee does not write;
- `traj_libc`: the run across `memcpy` or `memset` into a live block.
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64

@[expose] public section

/-- **The callees' contracts**, each with `Sc` bytes of stack. -/
structure Callees [Host] (rt : Runtime) (Sc : Nat) : Prop where
  malloc : MallocSpec rt Sc
  memcpy : MemcpySpec Sc
  memset : MemsetSpec Sc
  free : FreeSpec rt Sc

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ σ' : RtState} {dim : Nat} {m0 : MachineData}

/-- A frame byte is not the runtime's along the run. -/
theorem Traj.frame_not_own (c : Env0 rt S σ0 dim m0) {d : DataMem} (ht : Traj rt S σ0 m0 σ d) {j : Nat}
    (hj : j < 6648) : ¬ σ.own (frameLo m0 + BitVec.ofNat 64 j) := fun ho => by
  obtain ⟨hm, hno⟩ := c.frame_byte hj
  rcases ht.own _ ho with h | h
  · exact hno h
  · simp_all

/-- **A frame byte at or above a call's RSP is kept by a call into the runtime.** -/
theorem frame_rt_keep (c : Env0 rt S σ0 dim m0) {d d' : MachineData} (ht : Traj rt S σ0 m0 σ d.dmem)
    (hrsp : rspOf d = frameLo m0) {Sc : Nat} (hSc : 6648 + Sc ≤ S) (hp : RtPost rt Sc σ σ' (fun _ ↦ False) d d')
    {j : Nat} (hj : j < 6648) : d'.dmem.get? (frameLo m0 + BitVec.ofNat 64 j) = d.dmem.get? (frameLo m0 + BitVec.ofNat 64 j) := by
  have hr := c.rsp
  have hS := c.hS
  have hlo := c.frameLo_toNat
  refine hp.2.2.2.1 _ fun h => ?_
  rcases h with h | h | h | h
  · exact ht.frame_not_own c hj h
  · refine not_scratch_of_ge (by rw [hrsp]; omega) ?_ h
    rw [hrsp, Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  · exact h
  · have := (c.frame_ok ht).1 j hj
    simp_all

/-- **A frame byte at or above a call's RSP is kept by `memcpy` or `memset`** that writes `G` only. -/
theorem frame_libc_keep (c : Env0 rt S σ0 dim m0) {d d' : MachineData} (hrsp : rspOf d = frameLo m0) {Sc : Nat}
    (hSc : 6648 + Sc ≤ S) {Q : MachineData → MachineData → Prop} {G : BitVec 64 → Prop} (hu : UpToScratch Sc Q d d')
    (hQ : ∀ d'', Q d d'' → SameOutside d.dmem d''.dmem G) {p : BitVec 64} (hG : ¬ G p)
    (hp : (frameLo m0).toNat ≤ p.toNat) : d'.dmem.get? p = d.dmem.get? p := by
  obtain ⟨⟨dx, hq, hs⟩, -⟩ := hu
  have hr := c.rsp
  have hS := c.hS
  have hlo := c.frameLo_toNat
  rw [hs p fun h => not_scratch_of_ge (by rw [hrsp]; omega) (by rw [hrsp]; exact hp) h]
  exact hQ _ hq p hG

/-- **The run across `memcpy` or `memset`** whose writes `G` are fresh bytes of live blocks. -/
theorem traj_libc (c : Env0 rt S σ0 dim m0) {d d' : MachineData} (ht : Traj rt S σ0 m0 σ d.dmem)
    (hrsp : rspOf d = frameLo m0) {Sc : Nat} (hSc : 6648 + Sc ≤ S) {Q : MachineData → MachineData → Prop}
    {G : BitVec 64 → Prop} (hu : UpToScratch Sc Q d d') (hQ : ∀ d'', Q d d'' → SameOutside d.dmem d''.dmem G)
    (hG : ∀ p, G p → (σ0.own p ∨ (m0.dmem.get? p).isNone) ∧ ∃ b ∈ σ.live, InRange b.1 b.2 p) :
    Traj rt S σ0 m0 σ d'.dmem := by
  obtain ⟨⟨dx, hq, hs⟩, hk⟩ := hu
  have hr := c.rsp
  refine traj_write ht c.entry (W := fun p => G p ∨ scratch d Sc p) (fun p hp => ?_) hk fun p hp => ?_
  · rw [hs p fun h => hp (.inr h)]
    exact hQ _ hq p fun h => hp (.inl h)
  · rcases hp with h | h
    · exact .inr (.inr (hG p h))
    · exact .inl (scratch_sub (S' := Sc) (c := 6640) (by omega) (by omega) hrsp hr.1 h)

omit [Kraken.Labels] in
/-- A word whose bytes are each kept. -/
theorem W_of_get? {d d' : DataMem} {a x : BitVec 64} (h : W d a x)
    (hk : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : W d' a x :=
  fun i hi => (hk i hi).trans (h i hi)

/-- **A frame word kept by a call into the runtime.** -/
theorem W_rt_keep (c : Env0 rt S σ0 dim m0) {d d' : MachineData} (ht : Traj rt S σ0 m0 σ d.dmem)
    (hrsp : rspOf d = frameLo m0) {Sc : Nat} (hSc : 6648 + Sc ≤ S) (hp : RtPost rt Sc σ σ' (fun _ ↦ False) d d')
    {o : Nat} (ho : o + 8 ≤ 6640) {x : BitVec 64} (h : W d.dmem (fbase m0 + BitVec.ofNat 64 o) x) :
    W d'.dmem (fbase m0 + BitVec.ofNat 64 o) x :=
  W_of_get? h fun i hi => by
    rw [addr_add, ← frame_addr]
    exact frame_rt_keep c ht hrsp hSc hp (by omega)

/-- **A frame word kept by `memcpy` or `memset`** that writes `G` only, apart from the frame. -/
theorem W_libc_keep (c : Env0 rt S σ0 dim m0) {d d' : MachineData} (hrsp : rspOf d = frameLo m0) {Sc : Nat}
    (hSc : 6648 + Sc ≤ S) {Q : MachineData → MachineData → Prop} {G : BitVec 64 → Prop} (hu : UpToScratch Sc Q d d')
    (hQ : ∀ d'', Q d d'' → SameOutside d.dmem d''.dmem G) (hG : ∀ j < 6648, ¬ G (frameLo m0 + BitVec.ofNat 64 j))
    {o : Nat} (ho : o + 8 ≤ 6640) {x : BitVec 64} (h : W d.dmem (fbase m0 + BitVec.ofNat 64 o) x) :
    W d'.dmem (fbase m0 + BitVec.ofNat 64 o) x :=
  W_of_get? h fun i hi => by
    have hlo := c.frameLo_toNat
    have hr := c.rsp
    have hS := c.hS
    rw [addr_add, ← frame_addr]
    exact frame_libc_keep c hrsp hSc hu hQ (hG _ (by omega)) (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega)

/-- **A word of a live block kept by a call into the runtime.** -/
theorem W_rt_keep_live {d d' : MachineData} (ht : Traj rt S σ0 m0 σ d.dmem) {Sc : Nat}
    (hp : RtPost rt Sc σ σ' (fun _ ↦ False) d d') {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    (hnot : ∀ i < 8, ∀ q, InRange b.1 b.2 q → ¬ scratch d Sc q) {a x : BitVec 64}
    (hin : ∀ i < 8, InRange b.1 b.2 (a + BitVec.ofNat 64 i)) (h : W d.dmem a x) : W d'.dmem a x :=
  W_of_get? h fun i hi => hp.2.2.2.1 _ fun h' => by
    obtain ⟨j, hj, he⟩ := addr_of_inRange (hin i hi)
    rcases h' with h' | h' | h' | h'
    · rw [he] at h'; exact ht.live.1 b hb j hj h'
    · exact hnot i hi _ (hin i hi) h'
    · exact h'
    · have := (ht.live.2.2 b hb).1 j hj
      rw [he] at h'
      simp_all

end

end

end ProverAsm.Commit.X64.Standard
