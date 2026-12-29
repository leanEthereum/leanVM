module

public import ProverX64V3Clmul.Runtime.HoleCalls
public import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy

/-!
# The pool and a dispatch, with the hole owned

A fragment that dispatches states its runtime by `PoolReady`, `FragmentFrame`, `SharedApart` and `RodataSafe` at its
start and by `DispatchRt` at its end. Here each of them goes from the runtime `rt` at `σ` to `holeRt rt d0` at
`withHole σ d0`, the runtime that also owns the hole's unmapped bytes, and `DispatchRt` goes back. The bytes that
these facts put off the runtime's memory are data memory, so none is one of the hole's unmapped bytes.

- `poolReady_hole`, `sharedApart_hole`, `fragmentFrame_hole`, `rodataSafe_hole`: the start's facts;
- `dispatchRt_hole`: a dispatch at `rt`, with its `HoleKept`, is one at `holeRt`: so a site of a longer run at
  `holeRt` takes its dispatch at `rt`;
- `dispatchRt_unhole`: back, with the state it comes from and the hole's bytes still unmapped.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

variable [Kraken.Labels] {rt : Runtime} {σ σ' : RtState} {d d0 : DataMem} {S T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {m m' : MachineData} {rs ro freed : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat}

/-- **The pool ready, with the hole owned.** -/
theorem poolReady_hole (h : PoolReady σ T pool wp cell sc d) (hn : ∀ q, HoleFree d0 q → (d.get? q).isNone) :
    PoolReady (withHole σ d0) T pool wp cell sc d := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10, h11, h12⟩ := h
  refine ⟨⟨h1, fun hT ↦ ?_, h3, tlsScratch_hole h4 hn, h5, h6, h7, h8, h9⟩, h10, h11, h12⟩
  have hp := h2 hT
  exact { hp with own := fun q hq ↦ not_own_withHole hn (hp.pool.2.2.2.2.2.2.2.2.2.2.2.1 q hq) (hp.own q hq) }

/-- Back. -/
theorem poolReady_unhole (h : PoolReady (withHole σ d0) T pool wp cell sc d) : PoolReady σ T pool wp cell sc d := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10, h11, h12⟩ := h
  refine ⟨⟨h1, fun hT ↦ ?_, h3, tlsScratch_unhole h4, h5, h6, h7, h8, h9⟩, h10, h11, h12⟩
  have hp := h2 hT
  exact { hp with own := fun q hq ↦ not_own_of_withHole (hp.own q hq) }

/-- **The pool's threads' memory is data memory** where the pool is ready and a worker can start. -/
theorem workerMem_mapped (h : PoolReady σ T pool wp cell sc d) (hl : LiveMapped σ d) (hs : StartReady σ T sc.tbs d)
    {q : BitVec 64} (hq : WorkerMem σ wp T sc.tbs d q) : (d.get? q).isSome := by
  rcases hq with ⟨i, hi, ⟨h2, h0, ho, hq⟩ | hq⟩ | ⟨h2, hq⟩
  · exact mapped_byte (hl _ ((h.1.2.2.2.2.2.2.1 h2).2.2.1 i hi ho).1).1 hq
  · exact ((h.1.2.2.2.1 i hi).2.2.2.2.2.1 q (.inl hq)).1
  · exact (hs h2).1 q (.inl hq)

/-- **What a dispatch reads and the threads use is data memory** where the pool is ready and a worker can start. -/
theorem poolBytes_mapped_of (hp : PoolReady σ T pool wp cell sc d) (hl : LiveMapped σ d) (hs : StartReady σ T sc.tbs d)
    :
    ∀ q, DispatchReads pool wp T cell d q ∨ WorkerMem σ wp T sc.tbs d q → (d.get? q).isSome := fun _ hq ↦
  hq.elim (fun hq ↦ ProverAsm.Runtime.PoolReady.reads_mapped hp (.inl hq)) (workerMem_mapped hp hl hs)

/-- **The memory that a dispatch reads, with the hole owned.** `hm`: it is data memory (`poolBytes_mapped_of`). -/
theorem sharedApart_hole (h : SharedApart σ S pool wp T cell sc rs m ro)
    (hm : ∀ q, DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q → (m.dmem.get? q).isSome)
    (hn : ∀ q, HoleFree d0 q → (m.dmem.get? q).isNone) :
    SharedApart (withHole σ d0) S pool wp T cell sc rs m ro := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, fun q hq ↦ ?_, fun hT q hq ↦ ?_, h6⟩
  · obtain ⟨a, b, c⟩ := h4 q hq
    exact ⟨a, not_own_withHole hn (hm q hq) b, c⟩
  · obtain ⟨a, b, c⟩ := h5 hT q hq
    exact ⟨a, not_own_withHole hn ((h6 hT).1 q (.inr hq)) b, c⟩

/-- **A fragment's frame, with the hole owned**: the frame and the return address's 8 bytes below it are mapped. -/
theorem fragmentFrame_hole {size : Nat} (h : FragmentFrame σ pool wp cell T sc S size rs m ro) (hS : 8 ≤ S)
    (hr : RtPre rt S σ m)
    (hm : ∀ q, DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q → (m.dmem.get? q).isSome)
    (hn : ∀ q, HoleFree d0 q → (m.dmem.get? q).isNone) :
    FragmentFrame (withHole σ d0) pool wp cell T sc S size rs m ro := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, fun i hi ↦ ⟨not_own_withHole hn ?_ (h4 i hi).1, (h4 i hi).2⟩,
    sharedApart_hole h5 hm hn, h6, h7, h8⟩
  by_cases h8i : i < 8
  · refine mapped_of_scratchRet hr.1 (?_ : scratchRet m S _)
    have := hr.1.1
    have := (rspOf m).isLt
    unfold scratchRet InRange off
    bv_omega
  · have := h3 (i - 8) (by omega)
    rwa [show off (rspOf m - BitVec.ofNat 64 8) i = rspOf m + BitVec.ofNat 64 (i - 8) from ?_]
    unfold off
    have := hr.1.1
    unfold NoWrap at h2
    have := (rspOf m).isLt
    bv_omega

omit [Kraken.Labels] in
/-- **Read-only data, with the hole owned.** -/
theorem rodataSafe_hole (h : RodataSafe σ pool wp T d rs) (hn : ∀ q, HoleFree d0 q → (d.get? q).isNone) :
    RodataSafe (withHole σ d0) pool wp T d rs := fun r hr ↦
  ⟨(h r hr).1, fun i hi ↦ ⟨not_own_withHole hn ((h r hr).1 i hi) ((h r hr).2 i hi).1, ((h r hr).2 i hi).2⟩⟩

/-- **A dispatch, with the hole owned**, from the one at `rt` and its `HoleKept`. -/
theorem dispatchRt_hole (h : DispatchRt rt σ σ' pool wp cell T sc freed lines' m m')
    (hn : ∀ q, HoleFree d0 q → (m.dmem.get? q).isNone) (hk : HoleKept m m') :
    DispatchRt (holeRt rt d0) (withHole σ d0) (withHole σ' d0) pool wp cell T sc freed lines' m m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hn' : ∀ q, HoleFree d0 q → (m'.dmem.get? q).isNone := fun q h ↦ hk q h.1 (hn q h)
  exact ⟨rtAt_withHole h1 hn', h2, poolReady_hole h3 hn', h4,
    fun i hi q hq ↦ (h5 i hi q hq).imp_left (rtMem_hole hn).mpr,
    fun b hb hb' q hq ↦ (h6 b hb hb' q hq).imp_left (rtMem_hole hn).mpr,
    fun q hq ↦ hq.elim (fun hq ↦ (h7 q hq).imp_left .inl) fun hq ↦ .inl (.inr hq), h8⟩

/-- **A dispatch at `rt`**, from the one with the hole owned: the state after it is `withHole` of some `σ1`, and the
hole's bytes are still unmapped. -/
theorem dispatchRt_unhole (h : DispatchRt (holeRt rt d0) (withHole σ d0) σ' pool wp cell T sc freed lines' m m')
    (hn : ∀ q, HoleFree d0 q → (m.dmem.get? q).isNone) :
    ∃ σ1, σ' = withHole σ1 d0 ∧ DispatchRt rt σ σ1 pool wp cell T sc freed lines' m m' ∧
      ∀ q, HoleFree d0 q → (m'.dmem.get? q).isNone := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨σ1, rfl, h1, hn'⟩ := rtAt_hole h1
  exact ⟨σ1, rfl, ⟨h1, h2, poolReady_unhole h3, h4, fun i hi q hq ↦ (h5 i hi q hq).imp_left (rtMem_hole hn).mp,
    fun b hb hb' q hq ↦ (h6 b hb hb' q hq).imp_left (rtMem_hole hn).mp,
    fun q hq ↦ (h7 q (.inl hq)).elim (fun hx ↦ hx.elim .inl fun hx ↦ .inr (.inl (hn q hx))) .inr, h8⟩, hn'⟩

/-- What code that dispatches may write is the same with the hole owned. -/
theorem dispatchMem_unhole (hn : ∀ q, HoleFree d0 q → (m.dmem.get? q).isNone) {q : BitVec 64}
    (h : DispatchMem S (withHole σ d0) pool wp T sc m q) : DispatchMem S σ pool wp T sc m q := by
  rcases h with h | h | h | h | h | h | h
  · exact .inl h
  · exact h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl (hn q h)))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl (hn q h)))
  · exact .inr (.inr (.inl h))

omit [Kraken.Labels] in
/-- A block handed out, without the hole. -/
theorem handed_unhole (hn : ∀ q, HoleFree d0 q → (m.dmem.get? q).isNone) {G : BitVec 64 → Prop} {p : BitVec 64} {n :
    Nat}
    (h : Handed S (withHole σ d0) (withHole σ' d0) G m m' p n) : Handed S σ σ' G m m' p n :=
  ⟨h.1, h.2.1, fun i hi ↦ ⟨(h.2.2 i hi).1.elim (fun h ↦ h.elim .inl fun h ↦ .inr (.inl (hn _ h))) .inr,
    not_own_of_withHole (h.2.2 i hi).2.1, (h.2.2 i hi).2.2⟩⟩

/-- Regions off the runtime's memory, with the hole owned: they are mapped. -/
theorem regions_hole (h : Regions σ m S rs) (hm : ∀ r ∈ rs, Mapped m.dmem r.1 r.2)
    (hn : ∀ q, HoleFree d0 q → (m.dmem.get? q).isNone) : Regions (withHole σ d0) m S rs :=
  ⟨fun r hr ↦ ⟨(h.1 r hr).1, fun i hi ↦ not_own_withHole hn (hm r hr i hi) ((h.1 r hr).2.1 i hi), (h.1 r hr).2.2⟩, h.2⟩

theorem regions_unhole (h : Regions (withHole σ d0) m S rs) : Regions σ m S rs :=
  ⟨fun r hr ↦ ⟨(h.1 r hr).1, fun i hi ↦ not_own_of_withHole ((h.1 r hr).2.1 i hi), (h.1 r hr).2.2⟩, h.2⟩

end

#guard_axioms poolReady_hole
#guard_axioms sharedApart_hole
#guard_axioms fragmentFrame_hole
#guard_axioms dispatchRt_hole
#guard_axioms dispatchRt_unhole

end ProverX64V3Clmul.Runtime
