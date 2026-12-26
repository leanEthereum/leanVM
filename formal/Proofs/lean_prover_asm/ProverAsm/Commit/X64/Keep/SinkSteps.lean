module

public import ProverAsm.Contract.Commit.MerkleSinkSim
public import ProverAsm.Heavy

/-!
# The sink closure's contract, step by step

On the pool's linearizable branch the closure is called on memory where other claims may be mid-block, where
`absorb`'s precondition does not hold, so its whole call cannot go through `absorb_spec`. Its run is cut
instead at its atomic accesses into segments, each the claim's own `cstep`s in turn: from the `xchg` to the
first `fetch_add` the claim and start steps and the first band's climb, then each `fetch_add` an arrive,
then after a last arrival the next band's climb. `ClosureSegs` states such a cut of one call: the segments,
whose steps run one after the other are the claim's (`flat`), and a relation `At` of the machine at the
`i`-th boundary to the model's memory and claim state, holding at the entry (`start`), carried by each
segment (`seg`: the machine reaches the next boundary with the segment's steps run, or stops) and giving the
sink's postcondition at the last (`done`). `ClosureMatchesSteps`, that every call of the closure has one, is
the site's instantiation's obligation (its `cstep`).

`closure_stepwise` composes the segments (`eventually_chain`): the closure meets the sink's contract for a
job whose block effect is its one-block claim's steps, from the calls `MemPre` (the memories the site's
simulation represents with the block not begun).
-/

namespace ProverAsm.Commit.X64.Keep.Sink

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle

@[expose] public section

section
variable [Host]

/-- **Segments chain**: when each segment `i` takes the machine from a state related by `At i` to one
related by `At (i + 1)` to the segment's result, or to a stop entry, the machine from `At 0` reaches `At`
at the end, with the segments run in turn, or a stop entry. -/
theorem eventually_chain {α : Type} :
    ∀ (fs : List (α → α)) (At : Nat → MachineState → α → Prop),
      (∀ i (hi : i < fs.length) st s, At i st s →
        Eventually (step1 Host.exe) (fun st' ↦ At (i + 1) st' (fs[i] s) ∨ AtStop st') st) →
      ∀ st s, At 0 st s →
        Eventually (step1 Host.exe) (fun st' ↦ At fs.length st' (fs.foldl (fun s f ↦ f s) s) ∨ AtStop st') st
  | [], _, _, _, _, h => Eventually.done _ (Or.inl h)
  | f :: fs, At, hseg, st, s, h =>
    (hseg 0 (by simp) st s h).bind fun st' h' ↦ by
      rcases h' with h' | h'
      · exact eventually_chain fs (fun i ↦ At (i + 1)) (fun i hi ↦ hseg (i + 1) (by simp; omega)) st' (f s) h'
      · exact Eventually.done _ (Or.inr h')

omit [Host] in
/-- Running a list of segments' steps one after the other is running each segment in turn. -/
theorem runSteps_flatten {α : Type} :
    ∀ (segs : List (List (α → α))) (s : α),
      runSteps segs.flatten s = (segs.map runSteps).foldl (fun s f ↦ f s) s
  | [], _ => rfl
  | seg :: segs, s => by
    rw [List.flatten_cons, runSteps_append, List.map_cons, List.foldl_cons]
    exact runSteps_flatten segs _

/-- `SinkSpec`'s precondition for the sink `sink`, the runtime at `σ`, a block of `2^k` rows `xs` from row
`first`, the job's bytes `J` and heap `H` (definitionally `SinkSpec`'s). -/
def SinkCallPre (rt : Runtime) (S : Nat) (sink : Sink) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (σ : RtState) (k first : Nat) (xs : List K) (m : MachineData) :
    Prop :=
  RtPre rt S σ m ∧ reg m .rdi = sink.data ∧ (reg m .rsi).toNat = first ∧
    (reg m .rcx).toNat = xs.length ∧ KsAt m.dmem (reg m .rdx) xs ∧ j.Inv m.dmem ∧ j.Pre first xs m.dmem ∧
    ¬ j.Done m.dmem first ∧ j.Fits k first xs.length m.dmem ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    (∀ p, scratchRet m S p → ¬ J p) ∧ (∀ p, J p → ¬ σ.own p ∧ GotApart p 1) ∧
    (∀ b ∈ H m.dmem, b ∈ σ.live) ∧
    OffStack m S (reg m .rdx) (8 * xs.length) ∧ (∀ i < 8 * xs.length, ¬ σ.own (off (reg m .rdx) i)) ∧
    GotApart (reg m .rdx) (8 * xs.length) ∧ (∀ i < 8 * xs.length, ¬ J (off (reg m .rdx) i)) ∧
    RowsOffHeap H m xs ∧ (∀ p, RtMem σ 0 noLines m.dmem p → j.Fresh p) ∧ HeapOffStack S H m

/-- `SinkSpec`'s postcondition with the memory `e` the call is to leave up to `Same` (definitionally
`SinkSpec`'s, with `e := j.eff first xs m.dmem`). -/
def SinkCallPost (rt : Runtime) (S : Nat) (σ : RtState) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (e : DataMem) (m m' : MachineData) : Prop :=
  (∃ σ', (∃ d, j.Same d e ∧ SameOutside d m'.dmem (RtFrame S σ σ' 0 noLines noLines m)) ∧
    RtAt rt σ' m'.dmem ∧ KeepsLive σ σ' ∧ (∀ b ∈ H m'.dmem, b ∈ σ'.live) ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone) ∧
    (∀ b ∈ σ'.live, b ∉ σ.live → ∀ p, InRange b.1 b.2 p → RtMem σ 0 noLines m.dmem p) ∧
    HeapOld H σ 0 noLines noLines m m' ∧ HeapMono H m m' ∧
    (∀ b ∈ σ'.live, b ∉ σ.live → b ∈ H m'.dmem) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ J p ∨ (∃ b ∈ H m.dmem, InRange b.1 b.2 p) ∨
      (∃ b ∈ H m'.dmem, InRange b.1 b.2 p) ∨ RtFrame S σ σ' 0 noLines noLines m p) ∧ SameThreads σ σ') ∧
    SavedOff (RtMem σ 0 noLines m.dmem) m m' ∧ m'.df = false ∧ HoleKept m m'

/-- `SinkCallPre` and `SinkCallPost` are `SinkSpec`'s precondition and postcondition, by definition. -/
theorem sinkSpec_iff (rt : Runtime) (S : Nat) (sink : Sink) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) :
    SinkSpec rt S sink j J H ↔ ∀ σ k first xs, SpecOrStop sink.entry (SinkCallPre rt S sink j J H σ k first xs)
      (fun m m' ↦ SinkCallPost rt S σ j J H (j.eff first xs m.dmem) m m') :=
  Iff.rfl

/-- **A cut of one closure call at its atomic accesses** (`MemPre` the call's memory, `c` its claim): the
segments of the claim's steps (`flat`), and `At i` relating the machine at boundary `i` to the model's
memory and claim state: at the entry from `m` (`start`), carried by each segment (`seg`), and at the last
boundary the return with `SinkCallPost` of the model's memory (`done`). -/
def ClosureSegs {L : Type} (rt : Runtime) (S : Nat) (sink : Sink) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (σ : RtState)
    (steps : List (DataMem × L → DataMem × L)) (s0 : DataMem × L) (m : MachineData) : Prop :=
  ∃ (segs : List (List (DataMem × L → DataMem × L))) (At : Nat → MachineState → DataMem × L → Prop),
    segs.flatten = steps ∧ At 0 ⟨m, sink.entry⟩ s0 ∧
    (∀ i (hi : i < segs.length) st s, At i st s →
      Eventually (step1 Host.exe) (fun st' ↦ At (i + 1) st' (runSteps segs[i] s) ∨ AtStop st') st) ∧
    ∀ st s, At segs.length st s →
      st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ SinkCallPost rt S σ j J H s.1 m st.data

/-- **The closure's run is its claim's steps, segment by segment**: every call of the closure from the
sink's precondition and `MemPre` (its block's rows and memory, the call the dispatch makes) has a cut at its atomic accesses (`ClosureSegs`) into the steps of its
block's one-block claim from the claim's first state. The site's instantiation (`cstep`) discharges it. -/
def ClosureMatchesSteps {L : Type} (rt : Runtime) (S : Nat) (sink : Sink) (j : SinkJob)
    (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (cstep : Claim → Nat → DataMem × L → DataMem × L)
    (l0 : Claim → L) (b : Nat) (MemPre : Nat → List K → DataMem → Prop) : Prop :=
  ∀ σ k first xs m, SinkCallPre rt S sink j J H σ k first xs m → MemPre first xs m.dmem →
    ClosureSegs rt S sink j J H σ (Ctx.mStepsL cstep 0 (blockClaim (first / 2 ^ b)))
      (m.dmem, l0 (blockClaim (first / 2 ^ b))) m

/-- **The sink closure's contract, step by step**: for a job whose block effect is its one-block claim's
steps on the calls `MemPre` admits (`heff`; the model's steps ignore the rows, so `MemPre` pins them), a closure whose calls are cut into its claim's steps (`ClosureMatchesSteps`) meets the sink's
contract from `MemPre`: it returns leaving the job's effect up to `Same` outside the pool's frame, or stops. -/
theorem closure_stepwise {L : Type} {rt : Runtime} {S : Nat} {sink : Sink} {j : SinkJob} {J : BitVec 64 → Prop}
    {H : DataMem → List (BitVec 64 × Nat)} {cstep : Claim → Nat → DataMem × L → DataMem × L} {l0 : Claim → L}
    {b : Nat} {MemPre : Nat → List K → DataMem → Prop}
    (heff : ∀ first xs d, MemPre first xs d → j.eff first xs d =
      (runSteps (Ctx.mStepsL cstep 0 (blockClaim (first / 2 ^ b))) (d, l0 (blockClaim (first / 2 ^ b)))).1)
    (hm : ClosureMatchesSteps rt S sink j J H cstep l0 b MemPre) (σ : RtState) (k first : Nat) (xs : List K) :
    SpecOrStop sink.entry (fun m ↦ SinkCallPre rt S sink j J H σ k first xs m ∧ MemPre first xs m.dmem)
      (fun m m' ↦ SinkCallPost rt S σ j J H (j.eff first xs m.dmem) m m') := by
  intro m ⟨hP, hM⟩
  obtain ⟨segs, At, hflat, h0, hseg, hdone⟩ := hm σ k first xs m hP hM
  have hc := eventually_chain (segs.map runSteps) At
    (fun i hi st s h ↦ by simpa using hseg i (by simpa using hi) st s h) _ _ h0
  refine hc.mono fun st h ↦ h.imp (fun h ↦ ?_) id
  rw [List.length_map, ← runSteps_flatten, hflat] at h
  obtain ⟨h1, h2, h3⟩ := hdone _ _ h
  refine ⟨h1, h2, ?_⟩
  show SinkCallPost rt S σ j J H (j.eff first xs m.dmem) m st.data
  rw [heff first xs m.dmem hM]
  exact h3

end

end

#guard_axioms closure_stepwise

end ProverAsm.Commit.X64.Keep.Sink
