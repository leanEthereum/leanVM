module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Entry
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Model

/-!
# `drift::sort`'s loop invariant

`v` holds the words `W` before the scan, then the rest `R`, together a permutation of `xs`. `W` is
the runs on the stack, bottom first, then the previous run (`RunsAt`). The stack is in the frame
(`StackAt`): the runs' encodings at `240 + 8 i`, their depths at `174 + i`. The depths are at most
`64` and strictly increase above the bottom (`DepthsOk`), so the stack has at most `66` entries
(`DepthsOk.length_le`). The bottom run is the empty sorted one (encoded `1`), the first previous run:
the merges never take the bottom, so at the end `W` is the one run above it.

`PHd`: the facts at a run's creation (`hd`). `Next`: the next run's words follow `W`; the facts at
its depth (`PDp`), the push (`PPs`) and the merge loop's head (`PMh`). A walk that writes no byte of
the stack keeps it (`stackAt_leaf`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

@[expose] public section

/-- The run stack in the frame at `b`: the encodings `rs` at `b + 240 + 8 i`, the depths `ds` at
`b + 174 + i`. -/
def StackAt (d : DataMem) (b : BitVec 64) (rs ds : List Nat) : Prop :=
  ds.length = rs.length ∧ ∀ i (h : i < rs.length), UsizeAt d (off b (240 + 8 * i)) rs[i] ∧
    BytesAt d (off b (174 + i)) [UInt8.ofNat (ds.getD i 0)]

/-- The depths on the stack: at most `64`, strictly increasing above the bottom. -/
def DepthsOk (ds : List Nat) : Prop := (∀ x ∈ ds, x ≤ 64) ∧ (ds.drop 1).Pairwise (· < ·)

/-- **The loop's state**: `v` holds `W ++ R`, a permutation of `xs`; `W` is the runs `rs` on the
stack, then the run `prev`, the bottom one `1`; the stack in the frame, its depths `ds`. -/
def Loop (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (W R rs ds : List Nat) (prev : Nat)
    (d : DataMem) : Prop :=
  UsizesAt d (reg m0 .rdi) (W ++ R) ∧ (W ++ R).Perm xs ∧
    RunsAt sizes (reg m0 .rcx).toNat eager (rs ++ [prev]) W ∧ (rs ++ [prev]).head? = some 1 ∧
    StackAt d (rspOf m0 - BitVec.ofNat 64 816) rs ds ∧ DepthsOk ds

/-- The good run's length (ghost 27): from `1` to the scratch's length. -/
def MgOk (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  1 ≤ (g 27).toNat ∧ (g 27).toNat ≤ (reg m0 .rcx).toNat

/-- **The facts at `hd`**, a run's creation: the closure, the good run's length; the loop's state,
the scan (ghost 23) at `W`'s end, the rest (24) `R`'s length and not zero, the previous run (25),
the stack's length (26). -/
def PHd [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Clo m0 c g ∧ MgOk m0 g ∧ ∃ W R rs ds, Loop m0 sizes xs eager W R rs ds (g 25).toNat d.dmem ∧
    (g 23).toNat = W.length ∧ (g 24).toNat = R.length ∧ 0 < R.length ∧ (g 26).toNat = rs.length

/-- **The next run** (ghost 33, its words `N`) after the previous one (25): `v` holds `W ++ N ++ R`;
`N` is empty only at the end; the scan (23) at `W`'s end, the stack's length (26); `Q` of `N` and the
depths. -/
def Next (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (g : Nat → BitVec 64) (d : DataMem)
    (Q : List Nat → List Nat → Prop) : Prop :=
  ∃ W N R rs ds, Loop m0 sizes xs eager W (N ++ R) rs ds (g 25).toNat d ∧
    RunOk sizes (reg m0 .rcx).toNat eager (g 33).toNat N ∧ (N = [] → R = []) ∧
    (g 23).toNat = W.length ∧ (g 26).toNat = rs.length ∧ Q N ds

/-- **The facts at `dp`**, the next run's depth: the next run is not empty. -/
def PDp [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Clo m0 c g ∧ MgOk m0 g ∧ Next m0 sizes xs eager g d.dmem fun N _ => 0 < N.length

/-- **The facts at `ps`**, the push: the depth (ghost 49) at most `64`, `0` past the last run, above
the top's when the stack has two entries or more. -/
def PPs [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Clo m0 c g ∧ MgOk m0 g ∧ (g 49).toNat ≤ 64 ∧ Next m0 sizes xs eager g d.dmem fun N ds =>
    (N = [] → (g 49).toNat = 0) ∧ (ds.length < 2 ∨ ds.getLastD 0 < (g 49).toNat)

/-- **The facts at `mh`**, the merge loop's head: the depth at most `64`, `0` past the last run, two
entries or more. -/
def PMh [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Clo m0 c g ∧ MgOk m0 g ∧ (g 49).toNat ≤ 64 ∧
    Next m0 sizes xs eager g d.dmem fun N ds => (N = [] → (g 49).toNat = 0) ∧ 2 ≤ ds.length

/-- **At most `66` entries**: the depths above the bottom are strictly increasing values at most
`64`. -/
theorem DepthsOk.length_le {ds : List Nat} (h : DepthsOk ds) : ds.length ≤ 66 := by
  have := length_le_of_lt (lo := 0) (B := 64) h.2 fun x hx => ⟨Nat.zero_le _, h.1 x (List.mem_of_mem_drop hx)⟩
  rw [List.length_drop] at this
  omega

/-- The empty stack. -/
theorem stackAt_nil (d : DataMem) (b : BitVec 64) : StackAt d b [] [] :=
  ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem depthsOk_nil : DepthsOk [] := ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩

/-- The stack where its bytes are as before. -/
theorem stackAt_of_eq {d d' : DataMem} {b : BitVec 64} {rs ds : List Nat} (h : StackAt d b rs ds)
    (hle : rs.length ≤ 66)
    (he : ∀ o, 174 ≤ o → o < 768 → d'.get? (b + BitVec.ofNat 64 o) = d.get? (b + BitVec.ofNat 64 o)) :
    StackAt d' b rs ds := by
  refine ⟨h.1, fun i hi => ⟨⟨(h.2 i hi).1.1, fun t ht => ?_⟩, fun t ht => ?_⟩⟩
  · rw [NativeRustc.length_wordBytes] at ht
    rw [off, addr_add, he _ (by omega) (by omega), ← addr_add]
    exact (h.2 i hi).1.2 t (by rw [NativeRustc.length_wordBytes]; exact ht)
  · simp only [List.length_singleton] at ht
    rw [off, addr_add, he _ (by omega) (by omega), ← addr_add]
    exact (h.2 i hi).2 t (by simpa using ht)

/-- **The stack after a leaf** that writes none of its bytes (`StackKept`). -/
theorem stackAt_leaf [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {b : BitVec 64} (hb : env.regions[0]? = some (b, 824)) (hs : StackKept Sy = true) {rs ds : List Nat}
    (h : StackAt env.mem0 b rs ds) (hd : DepthsOk ds) : StackAt m.dmem b rs ds :=
  stackAt_of_eq h (by rw [← h.1]; exact hd.length_le) fun o h1 h2 => by
    rw [hm.mem 0 b 824 hb o (by omega)]
    have hn := List.all_eq_true.mp hs (o - 174) (List.mem_range.mpr (by omega))
    rw [show 174 + (o - 174) = o by omega] at hn
    unfold memByte
    rw [Option.isNone_iff_eq_none.mp hn]

/-- **A cut's facts with a ghost set** that the cut's regions do not use, its own facts kept. -/
theorem pq_setG [Kraken.Labels] {rt : Runtime} {σ : RtState} {S : Nat} {m0 : MachineData} {B : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {d : MachineData} {j : Nat}
    {x : BitVec 64} (hrs : ∀ p ∈ B.rs, p.1 ≠ j) (hQ : Q g d → Q (setG g j x) d)
    (h : Pq rt σ S m0 B Q g d) : Pq rt σ S m0 B Q (setG g j x) d := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, fun r b n hr => h3 r b n (by rwa [regions_setG hrs] at hr),
    fun r r2 b b2 n n2 hne hr hr2 hb hb2 => h4 r r2 b b2 n n2 hne hr hr2 (by rwa [regions_setG hrs] at hb)
      (by rwa [regions_setG hrs] at hb2), hQ h5⟩

/-- A ghost the edge does not set. -/
theorem gOf_none [Kraken.Labels] {E : Env} {σ' : List (Nat × Sym)} {j : Nat} (h : σ'.lookup j = none) :
    gOf σ' E j = E.vars j := by
  unfold gOf sv; rw [h]; rfl

/-- **A cut's facts with a fact about its ghosts**, apart: a call's continuation can carry how its
ghosts relate to the caller's. -/
theorem at2_and [Host] {rt : Runtime} {σ : RtState} {S k : Nat} {m0 : MachineData} {B : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {Rg : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (h : At2 k m0 816 (Out σ S m0) (ScratchSort.Hv m0) B (Pq rt σ S m0 B fun g d => Q g d ∧ Rg g) g st (rtRel σ.own)) :
    At2 k m0 816 (Out σ S m0) (ScratchSort.Hv m0) B (Pq rt σ S m0 B Q) g st (rtRel σ.own) ∧ Rg g :=
  ⟨{ h with p := ⟨h.p.1, h.p.2.1, h.p.2.2.1, h.p.2.2.2.1, h.p.2.2.2.2.1⟩ }, h.p.2.2.2.2.2⟩

/-- `Clo` with a ghost from `21` on set. -/
theorem Clo.setG [Kraken.Labels] {m0 : MachineData} {c : BitVec 64} {g : Nat → BitVec 64} {j : Nat}
    {x : BitVec 64} (hj : 21 ≤ j) (h : Clo m0 c g) : Clo m0 c (setG g j x) := by
  obtain ⟨h18, h19, h20⟩ := h
  exact ⟨(setG_ne (by omega)).trans h18, (setG_ne (by omega)).trans h19, (setG_ne (by omega)).trans h20⟩

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
