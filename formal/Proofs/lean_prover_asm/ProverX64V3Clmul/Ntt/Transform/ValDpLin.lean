module

public import ProverX64V3Clmul.Ntt.Deep.Basic
public import ProverX64V3Clmul.Ntt.Deep.Spec
public import ProverX64V3Clmul.Ntt.Deep.Reserve
public import ProverX64V3Clmul.Ntt.HandOver.Lift
public import ProverX64V3Clmul.Ntt.Transform.ValDeepGuard

/-!
# The deep pass's job on the linearizable route: its contract in the kit's form

`DeepInPlaceSpec` states the deep pass's job (`DArgs`) with the invariant `Inv` (its regions' words, the window
mapped and, with a sink, `SinkInv`: the sink's `call` slot, the sink's invariant, the heap off the regions), the
readiness `deepReady` and `Same` up to worker `0`'s `SCRATCH` cell and then the sink's (`SameAfterCell`).
`kit_drain_lin` takes the job's contract with the sink's `Same` and an invariant that `InvFrameB` frames. This file
turns the one into the other, with what stays to discharge named:

- `DArgs.jobSpec`: `DeepInPlaceSpec`'s body at the job's arguments only (`Deep.deepInPlace_of_facts`, not the
  universal `DeepInPlaceSpec`), the callees by `DeepCallees.ofAlloc` (the 64-byte-line reserve from the allocator's
  contracts), its premises the caller's: the callees' contracts and budgets, the four facts `DeepInPlaceSpec` does
  not state (`hdata`, `htal`, `hlogD`, `hw0`) and `DeepInPlaceSpec`'s own;
- `DArgs.jobSpec_lin`: with a sink, the contract with the invariant `E ∧ j.Inv` (the heap clause moved into the
  readiness as a guard `G` that gives it, route (i)) and the sink's `Same` (route (a′), the conversion `hconv`
  at the claims whose start has the guard);
- `DArgs.jobSpec_merkle`: the same for the Merkle sink, `G` the flags in `Arena` (`FlagsGuard`), `hconv` by
  `deep_merkle_conv` (`hfe` on the deep claim's result);
- `DArgs.readySteps_lin`: `ReadySteps` on `E ∧ j.Inv` from the steps' own `ReadySteps` on the sink's invariant,
  through `readySteps_lift_gen2` with `E.of_agree` (NttDeep-2's), the window's mapping kept by each step (`hM`,
  the deep window mapping) carried apart.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters ProverAsm.Model.Ntt

@[expose] public section

namespace DArgs

section
variable [Kraken.Labels] (x : DArgs)

/-- The deep pass's job: the environment, the vtable, `held / 2^lt` tasks. -/
abbrev job : Job := ⟨x.env, addrOf deepInPlaceVtableLabel, x.held / 2 ^ x.lt, vtEntry deepInPlaceVtableLabel⟩

/-- The claims' effect: the tasks in order (`deepTaskEff`). -/
abbrev eff : Claim → DataMem → DataMem :=
  loopEff (deepTaskEff x.p x.lt x.firstRow x.held x.w (x.sink.map (·.2)) x.defer)

/-- The job's bytes, for the sink's bytes `J`: the regions, the window, and with a sink `J`. -/
abbrev bytes (J : BitVec 64 → Prop) : BitVec 64 → Prop :=
  fun q ↦ InRegions (x.rs ++ [x.win]) q ∨ (x.sink.isSome ∧ J q)

/-- The claims' readiness (`deepReady`). -/
abbrev ready : Claim → DataMem → Prop := deepReady x.p x.lt x.firstRow x.w (x.sink.map (·.2))

/-- Where the sink places the blocks it allocates. -/
abbrev fresh : BitVec 64 → Prop := fun q ↦ ∀ s ∈ x.sink, s.2.Fresh q

/-- The `Same` after worker `0`'s cell: the sink's, or equality with no sink. -/
abbrev base : DataMem → DataMem → Prop := match x.sink with | some s => s.2.Same | none => Eq

end

section
variable [Host] {x : DArgs}

/-- **`DeepInPlaceSpec`'s body at the job's arguments**, for the sink's bytes `J`: the closure placed (`hk`), its
callees' contracts (`DeepCallees.ofAlloc`: `__tls_get_addr`, `memset`, `register` under `__cxa_thread_atexit_impl`,
`run_layers`, and the reserve on 64-byte lines from `posix_memalign`, `memcpy`, `free` with `Salloc` bytes, its code
and its `finish_grow`'s placed, `Sres Salloc Rf ≤ Sc`), the four facts `DeepInPlaceSpec` does not state at this job
(the sink's environment not null `hdata`, `run_layers`' tables aligned `htal`, `1 ≤ log_d` `hlogD`, the window not
at `0` `hw0`), and `DeepInPlaceSpec`'s premises (the caller's discharges: the plan's bounds, the stacks,
`SCRATCH`'s `@DTPOFF`, the destructor's link, the regions not wrapping and apart from the window, the window apart
from `run_layers`' tables, the heap reading `J` when there is a sink and its blocks alone when there is none, with no
sink the heap empty, and with a sink its context). -/
theorem jobSpec {k : Nat} (hk : Placed ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code k) {rt : Runtime}
    {S Ss : Nat} {cell : BitVec 64} {tbs : Nat → BitVec 64} {off : Nat} {Sc Sr Srg kr ka kf Salloc : Nat}
    (hSc : Sc + 160 ≤ S) (hSr : Sr + 208 ≤ S) (hSrg : Srg + 56 ≤ Sc)
    (htls : TlsGetAddrSpec rt Sc (tbs 0)) (hplt : PltJmp "__tls_get_addr") (hset : MemsetSpec Sc)
    (hpr : Placed ProverX64V3Clmul.Runtime.Register.code kr) (hdk : DfKept) (hcxa : CxaThreadAtexitSpec rt Srg)
    (hpa : Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hpf : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hpm : PosixMemalignSpec rt Salloc) (hcpy : MemcpySpec Salloc) (hfree : FreeSpec rt Salloc)
    (hres : Sres Salloc ProverAsm.Runtime.X64.ReservePcs.Rf ≤ Sc) (hrl : RunLayersSpecD Sr)
    (hdata : ∀ s ∈ x.sink, s.1.data ≠ 0)
    (htal : ∀ t ∈ runLayersTables, (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0)
    (hlogD : 1 ≤ x.p.logD) (hw0 : x.w ≠ 0) (T : Nat) (J : BitVec 64 → Prop)
    (h1 : 0 < x.p.numNtts) (h2 : x.p.deepStart ≤ x.p.logD) (h3 : x.p.logD - x.p.deepStart ≤ x.lt)
    (h4 : x.lt ≤ x.p.logD) (h5 : x.p.logD ≤ 63) (h6 : 2 ^ x.lt ∣ x.firstRow) (h7 : 2 ^ x.lt ∣ x.held)
    (h8 : x.firstRow + x.held ≤ 2 ^ x.p.logD) (h9 : Ss + 160 ≤ S) (h10 : ScratchDtpoff off)
    (h11 : CxaThreadAtexitLinked) (h12 : ∀ r ∈ x.rs ++ [x.win], NoWrap r.1 r.2)
    (h13 : ∀ q, InRegions x.rs q → ¬ InRange x.win.1 x.win.2 q)
    (h14 : ApartTables x.w (8 * (x.held * x.p.numNtts)) runLayersTables)
    (h15 : HeapReads (fun q ↦ x.sink.isSome ∧ J q) x.H) (h15' : x.sink = none → ∀ d, x.H d = [])
    (h16 : ∀ s ∈ x.sink, SinkCallCtx rt Ss s.1 s.2 J x.H (x.rs ++ [x.win]) (InRange x.win.1 x.win.2) ∧
      s.2.SameWrite J x.H) :
    JobSpecInLive rt S T tbs off x.job cell x.Inv (x.bytes J) x.ready x.eff (SameAfterCell (tbs 0) off x.base) x.H
      x.fresh (LiveInHeap T x.H) :=
  deepInPlace_of_facts hk
    (DeepCallees.ofAlloc hSc hSr hSrg htls hplt hset hpr hdk hcxa hpa hpf hpm hcpy hfree hres hrl)
    T x.p x.lt x.firstRow x.held x.defer x.env x.e x.clp x.cl x.view x.w x.ntt x.ev x.tb x.a0 x.a1 x.a2 x.a4
    x.a5 x.a6 x.a7 x.a8 x.a9 x.sink J x.H hdata htal hlogD hw0
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h15' h16

/-- **The deep pass's contract on the linearizable route**, with the sink `(s, j)`: the invariant `E ∧ j.Inv`, the
readiness `deepReady` with a guard `G` that puts the heap off the regions and the window (`hG`, route (i): the heap
clause `InvFrameB` cannot frame is carried in the readiness), and `Same` the sink's (route (a′)): the conversion
`hconv` holds at the claims of the dispatch whose start has the invariant, the readiness and the guard. -/
theorem jobSpec_lin {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {cell : BitVec 64}
    {J : BitVec 64 → Prop} {Fr : BitVec 64 → Prop} {Live : LiveBound}
    (h : JobSpecInLive rt S T tbs off x.job cell x.Inv J x.ready x.eff (SameAfterCell (tbs 0) off x.base) x.H Fr
      Live)
    {s : Sink} {j : SinkJob} (hs : x.sink = some (s, j)) {G : DataMem → Prop}
    (hG : ∀ d, G d → ∀ b ∈ x.H d, ∀ i < b.2, ¬ InRegions (x.rs ++ [x.win]) (b.1 + BitVec.ofNat 64 i))
    (hconv : ∀ c d0, ClaimOf T x.job.tasks c → x.E d0 → j.Inv d0 → x.ready c d0 → G d0 →
      ∀ d d', SameOutside d d' (ScratchCellByte (tbs 0) off) → j.Same d' (x.eff c d0) → j.Same d (x.eff c d0)) :
    JobSpecInLive rt S T tbs off x.job cell (fun d ↦ x.E d ∧ j.Inv d) J (fun c d ↦ x.ready c d ∧ G d) x.eff j.Same
      x.H Fr Live := by
  have hmem : ∀ {s' : Sink × SinkJob}, s' ∈ x.sink → s' = (s, j) := fun hs' ↦ by
    rw [hs, Option.mem_def, Option.some_inj] at hs'
    exact hs'.symm
  have h2 := ProverX64V3Clmul.Ntt.Transform.JobSpecInLive.weaken2 h (Inv' := fun d ↦ x.E d ∧ j.Inv d)
    (Ready' := fun c d ↦ x.ready c d ∧ G d) (eff' := x.eff)
    (fun _ d _ ⟨hE, hj⟩ ⟨hr, hg⟩ ↦ ⟨inv_iff.mpr ⟨hE, fun _ hs' ↦ by rw [hmem hs']; exact hj,
      fun _ _ ↦ hG d hg⟩, hr⟩) fun _ _ _ _ _ ↦ rfl
  have hb : x.base = j.Same := by unfold base; rw [hs]
  rw [hb] at h2
  exact ProverX64V3Clmul.Ntt.Transform.JobSpecInLive.of_outside h2
    fun c d0 hc ⟨hE, hj⟩ ⟨hr, hg⟩ d d' hdd hbb ↦ hconv c d0 hc hE hj hr hg d d' hdd hbb

/-- **The deep pass's contract on the linearizable route with the Merkle sink**: `jobSpec_lin` with the guard the
flags in `Arena` (`FlagsGuard`), which puts the heap (`merkleHeap`) off the regions and the window when `Arena` is
off them, and the conversion `deep_merkle_conv` (`hfe` on the deep claim's result: the window's write keeps the
builder's header, off the window, and the Merkle call keeps the guard). -/
theorem jobSpec_merkle {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {cell : BitVec 64}
    {J : BitVec 64 → Prop} {Fr : BitVec 64 → Prop} {Live : LiveBound}
    (h : JobSpecInLive rt S T tbs off x.job cell x.Inv J x.ready x.eff (SameAfterCell (tbs 0) off x.base) x.H Fr
      Live)
    {cx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {lh : ProverAsm.Model.Merkle.LeafHasher} {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop}
    {a : BitVec 64} {MPre : Nat → List K → DataMem → Prop} {s : Sink}
    (hs : x.sink = some (s, merkleJob p base units uptr N cut lh tabs Arena Free
      (ProverAsm.Contract.Commit.Merkle.merkleEff cx p base uptr N cut Arena a) MPre))
    (hH : x.H = ProverAsm.Contract.Commit.Merkle.merkleHeap p) (hL : ProverAsm.Runtime.MerkleInst.Layout p base uptr N cut Arena Free)
    (hAF : ∀ q, Arena q → ¬ Free q) (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hArs : ∀ q, Arena q → ¬ InRegions (x.rs ++ [x.win]) q)
    (hnw : 8 * (x.held * x.p.numNtts) ≤ 2 ^ 64)
    (hhw : ∀ i < mbBytes, ¬ InRange x.w (8 * (x.held * x.p.numNtts)) (p + BitVec.ofNat 64 i))
    (hC : ∀ q, ScratchCellByte (tbs 0) off q → Free q) :
    JobSpecInLive rt S T tbs off x.job cell
      (fun d ↦ x.E d ∧ (merkleJob p base units uptr N cut lh tabs Arena Free
        (ProverAsm.Contract.Commit.Merkle.merkleEff cx p base uptr N cut Arena a) MPre).Inv d) J
      (fun c d ↦ x.ready c d ∧ ProverAsm.Contract.Commit.Merkle.FlagsGuard p Arena d) x.eff
      (MerkleSame p Arena Free) x.H Fr Live := by
  refine jobSpec_lin h hs (fun d hg b hb i hi ↦ ?_) fun c d0 _ _ _ _ hg d d' hdd hbb ↦ ?_
  · rw [hH] at hb
    exact ProverAsm.Contract.Commit.Merkle.heapOff_of_guard hg hArs
      ⟨b, hb, ProverX64V3Clmul.Ntt.HandOver.inRange_add' hi⟩
  · have e : x.eff = loopEff (deepTaskEff x.p x.lt x.firstRow x.held x.w
        (some (merkleJob p base units uptr N cut lh tabs Arena Free
          (ProverAsm.Contract.Commit.Merkle.merkleEff cx p base uptr N cut Arena a) MPre)) x.defer) := by
      unfold eff; rw [hs]; rfl
    rw [e] at hbb ⊢
    exact ProverX64V3Clmul.Ntt.Transform.deep_merkle_conv hL hAF hfa x.p x.defer hnw hhw hC c hg hdd hbb

end

section
variable [Kraken.Labels] {x : DArgs}

/-- **`ReadySteps` on the deep pass's invariant `E ∧ j.Inv`**, from the steps' `ReadySteps` on the sink's invariant:
`readySteps_lift_gen2` with `E.of_agree` (the regions `rs` but the window), the window's mapping kept by each step
(`hM`, the deep window mapping, carried apart from `rs`), the steps keeping `rs` while the heap is off them (`hX`),
the heap growing only into `Fresh` (`hheap`), `Fresh` off `rs` (`hFX`). The run invariant keeps the heap off `rs`;
the invariant handed to `drain` drops it (it is the readiness's guard there). -/
theorem readySteps_lin {L : Type} {Pre Inv : DataMem → Prop} {l0 : Claim → L} {Ready : Claim → DataMem → Prop}
    {steps : Claim → List (DataMem × L → DataMem × L)} {n : Nat} {Fresh : BitVec 64 → Prop}
    (h : ReadySteps Pre Inv l0 Ready steps n)
    (hM : ∀ c, c.stop ≤ n → ∀ f ∈ steps c, ∀ s, Mapped s.1 x.w (8 * (x.held * x.p.numNtts)) →
      Mapped (f s).1 x.w (8 * (x.held * x.p.numNtts)))
    (hX : ∀ c, c.stop ≤ n → ∀ f ∈ steps c, ∀ s, (∀ p, HeapAt x.H s.1 p → ¬ InRegions x.rs p) →
      ∀ p, InRegions x.rs p → (f s).1.get? p = s.1.get? p)
    (hheap : ∀ c, c.stop ≤ n → ∀ f ∈ steps c, ∀ s p, HeapAt x.H (f s).1 p → HeapAt x.H s.1 p ∨ Fresh p)
    (hFX : ∀ p, InRegions x.rs p → ¬ Fresh p) :
    ReadySteps (fun d ↦ Pre d ∧ x.E d ∧ ∀ p, HeapAt x.H d p → ¬ InRegions x.rs p)
      (fun d ↦ x.E d ∧ Inv d) l0 Ready steps n := by
  obtain ⟨Q, h0, hQI, hQs, hR⟩ := ProverX64V3Clmul.Ntt.HandOver.HoArgs.readySteps_lift_gen2 (E := x.E)
    (M := fun d ↦ Mapped d x.w (8 * (x.held * x.p.numNtts))) (H := x.H) (X := InRegions x.rs) (Fresh := Fresh) h (fun _ _ he hag hm ↦ he.of_agree hag hm) hM
    (fun _ he ↦ he.2.2.2.2.2.1) hX hheap hFX
  exact ⟨Q, h0, fun s hq ↦ ⟨(hQI s hq).2.1, (hQI s hq).1⟩, hQs, hR⟩

end

end DArgs

end

end ProverX64V3Clmul.Ntt.Deep
