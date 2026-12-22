module

public import ProverAsm.Commit.X64.Keep.Sink
public import ProverAsm.Commit.X64.Absorb.ASink
public import ProverAsm.Heavy

/-!
# `commit_keeping`'s sink closure absorbs

The closure tail-jumps to `absorb` with RDI the builder's address from its environment (`closure_spec`).
From `absorb`'s contract it returns in `absorb`'s post from that state (`closure_absorbs`), and memory that
represents the builder at the call represents at the return the model's `absorb` of the rows with the block
done (`closure_rep`, by `merkleRep_absorb`). The closure meets the sink's contract `SinkSpec`
(`closure_sinkSpec`) under two open hypotheses: its calls reach `absorb`'s precondition (`ClosurePre`,
temporary until the site's `Inv` gives it) and its run is the job's step (`ClosureMatchesStep`, which the
site's instantiation discharges).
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

/-! ## The closure's sink contract -/

/-- `SinkSpec`'s precondition for the sink `sink`, the runtime at `σ`, a block of `2^k` rows `xs` from row
`first`, the job's bytes `J` and heap `H` (definitionally `SinkSpec`'s). -/
def SinkCallPre (rt : Runtime) (S : Nat) (sink : Sink) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (σ : RtState) (k first : Nat) (xs : List K) (m : MachineData) :
    Prop :=
  RtPre rt S σ m ∧ reg m .rdi = sink.data ∧ (reg m .rsi).toNat = first ∧
    (reg m .rcx).toNat = xs.length ∧ KsAt m.dmem (reg m .rdx) xs ∧ j.Inv m.dmem ∧
    ¬ j.Done m.dmem first ∧ j.Fits k first xs.length m.dmem ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    (∀ p, scratchRet m S p → ¬ J p) ∧ (∀ p, J p → ¬ σ.own p ∧ GotApart p 1) ∧
    (∀ b ∈ H m.dmem, b ∈ σ.live) ∧
    OffStack m S (reg m .rdx) (8 * xs.length) ∧ (∀ i < 8 * xs.length, ¬ σ.own (off (reg m .rdx) i)) ∧
    GotApart (reg m .rdx) (8 * xs.length) ∧ ∀ i < 8 * xs.length, ¬ J (off (reg m .rdx) i)

/-- **The closure's calls reach `absorb`'s precondition** (temporary: the site's strengthened `Inv` gives it):
from a sink call's precondition, the closure's entry words are mapped, and there are a builder `st`, its
buffers and the blocks `done` with `AbsorbPre` at `absorb`'s entry (`Tail`). -/
def ClosurePre (rt : Runtime) (S lanes : Nat) (sink : Sink) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) : Prop :=
  ∀ σ k first xs m, SinkCallPre rt S sink j J H σ k first xs m →
    ClosureEntry m ∧ ∃ st np up ups fp done,
      ∀ m1, Tail m m1 → AbsorbPre rt S lanes σ st np up ups fp done first xs m1

/-- **The closure's run is the job's step**: the link from the machine to the site's instantiation, which
the instantiation (`cstep`, `Out`, `OutFlags`, `Loc`) discharges. From a sink call's precondition, a return
of `absorb` from `Tail` in `AbsorbPost` leaves memory that is the job's effect up to its `Same` outside the
pool's frame of a claim, at a runtime state `σ'` (`AbsorbPost`'s) that the runtime is at, that keeps the live
blocks and owns only what `σ` owned or was unmapped. -/
def ClosureMatchesStep (rt : Runtime) (S lanes : Nat) (sink : Sink) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) : Prop :=
  ∀ σ k first xs m st np up ups fp done m1 m', SinkCallPre rt S sink j J H σ k first xs m → Tail m m1 →
    AbsorbPre rt S lanes σ st np up ups fp done first xs m1 →
    AbsorbPost rt S lanes σ st np up ups fp done first xs m1 m' →
    ∃ σ', (∃ d, j.Same d (j.eff first xs m.dmem) ∧ SameOutside d m'.dmem (RtFrame S σ σ' 0 noLines noLines m)) ∧
      RtAt rt σ' m'.dmem ∧ KeepsLive σ σ' ∧ ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone

omit [Host] in
/-- `absorb`'s return keeps the closure's caller's callee-saved registers and memory's mapping: the closure
changes only RDI, which is not callee-saved. -/
theorem saved_tail {m m1 m' : MachineData} (ht : Tail m m1) (h : Saved m1 m') : Saved m m' := by
  refine ⟨fun r hr => ?_, ?_⟩
  · rw [h.1 r hr]
    exact ht.2.2.2 r fun e => by subst e; exact absurd hr (by decide)
  · rw [← ht.1]; exact h.2

/-- **The sink closure meets the sink's contract**: placed with its data `data`, under `absorb`'s contract,
the closure's calls reaching `absorb`'s precondition (`ClosurePre`, temporary) and its run the job's step
(`ClosureMatchesStep`, the instantiation's), the closure meets `SinkSpec` for the job `j` with `J` and `H`. -/
theorem closure_sinkSpec (hp : Placed code k) (hk : Kraken.Labels.label! closureLabel = Host.addrOf k)
    (habs : AbsorbSpec rt S lanes) {data vt : BitVec 64} {j : SinkJob} {J : BitVec 64 → Prop}
    {H : DataMem → List (BitVec 64 × Nat)}
    (hpre : ClosurePre rt S lanes ⟨data, vt, Kraken.Labels.label! closureLabel⟩ j J H)
    (hm : ClosureMatchesStep rt S lanes ⟨data, vt, Kraken.Labels.label! closureLabel⟩ j J H) :
    SinkSpec rt S ⟨data, vt, Kraken.Labels.label! closureLabel⟩ j J H := by
  intro σ k first xs m hP
  obtain ⟨hE, st, np, up, ups, fp, done, hA⟩ := hpre σ k first xs m hP
  refine (closure_absorbs hp hk habs σ st np up ups fp done first xs m ⟨hE, hA⟩).mono fun s h => ?_
  refine h.imp (fun ⟨h1, h2, m1, ht, hq⟩ => ⟨h1, h2, ?_⟩) id
  obtain ⟨σ', hsame, hat, hkeep, hown⟩ := hm σ k first xs m st np up ups fp done m1 s.data hP ht (hA m1 ht) hq
  obtain ⟨-, -, ⟨hsv, -⟩, -, -, hdf, -⟩ := hq
  exact ⟨⟨σ', hsame, hat, hkeep, hown⟩, saved_tail ht hsv, hdf⟩

end

end

#guard_axioms closure_absorbs
#guard_axioms closure_rep
#guard_axioms closure_sinkSpec

end ProverAsm.Commit.X64.Keep.Sink
