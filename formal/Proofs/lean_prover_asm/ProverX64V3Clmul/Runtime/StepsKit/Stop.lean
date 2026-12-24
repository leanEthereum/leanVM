module

public import ProverX64V3Clmul.Runtime.StepsKit.Kit
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Runtime.Drain

/-!
# The kit on a trampoline whose claims stop at once

A witness that the kit's hypotheses (`TrampSteps`) hold together for a job with tasks: the trampoline's
entry and the sink's entry are a stop entry (a panic), so every claim starts (`CodeSteps.start` at
boundary `0`) and reaches a stop entry in its first segment. The sink realizes its claims' steps with one
segment a block (`stopSink`), its boundary `0` at its entry; the representation is the dispatch's entry
memory and first local states, up to the pool's own writes, as `stepsRealized_noTasks`'.
-/

namespace ProverX64V3Clmul.Runtime.StepsKit

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64

@[expose] public section

/-- A sink job that does nothing. -/
def idJob : SinkJob :=
  ⟨fun _ ↦ True, fun _ _ ↦ False, fun _ _ _ _ ↦ True, fun _ _ d ↦ d, Eq, fun _ _ _ ↦ True, fun _ ↦ False⟩

section
variable [Host] {Loc : Type} (m : MachineData) (l0 : Claim → Loc) (S : Nat)
  (bs : Claim → Nat → List (DataMem × Loc → DataMem × Loc)) (sink : Sink) (entry : Int64)

/-- The sink's realization: one segment a block, its boundary `0` at the sink's entry with the
representation: the model's state the dispatch's first. -/
def stopSink : SinkW Loc where
  bsteps := bs
  Rep := fun _ s ↦ s = (m.dmem, l0)
  Bl := fun _ _ _ ↦ True
  Rd := fun _ _ _ _ _ _ _ ↦ False
  Wr := fun _ _ _ _ _ _ _ ↦ False
  segs := fun c i ↦ [bs c i]
  At := fun _ _ _ _ b st s ↦ b = 0 ∧ st.pc = sink.entry ∧ s = (m.dmem, l0)

/-- The trampoline's own code: at its entry, no access, no private byte; the envelope keeps mapped
memory mapped and changes only `drain`'s frame and the pool's counter. -/
def stopOwn : Own Loc where
  E := fun M ↦ Kept m.dmem M ∧ SameOutside m.dmem M (fun q ↦ scratch m (S + drainFrame) q ∨
    InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q)
  Mid := fun _ _ _ st _ ↦ st.pc = entry
  Call := fun _ _ _ _ _ ↦ True
  Kf := fun _ _ _ _ _ ↦ True
  Rd := fun _ _ _ _ _ ↦ False
  Wr := fun _ _ _ _ _ ↦ False
  Priv := fun _ _ _ ↦ False

end

section
variable [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job} {cell : BitVec 64}
  {L : DataMem → List (BitVec 64 × Nat)} {O : List (BitVec 64 × Nat)} {Loc : Type}
  {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc} {Inv : DataMem → Prop}
  {J : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop} {Free : BitVec 64 → Prop} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {m : MachineData} {bs : Claim → Nat → List (DataMem × Loc → DataMem × Loc)}
  {sink : Sink} {Ss first k : Nat} {blk : Nat → List K}

omit [Host] in
theorem stop_rd {c : Claim} {m0 : MachineData} {s : DataMem × (Claim → Loc)} {q : BitVec 64} :
    ∀ pt, ¬ RdP (stopSink m l0 bs sink) (stopOwn m S job.entry) c m0 pt s q
  | .own _, h => h
  | .call _ _, ⟨_, _, _, h⟩ => h
  | .ret, h => h

omit [Host] in
theorem stop_wr {c : Claim} {m0 : MachineData} {s : DataMem × (Claim → Loc)} {q : BitVec 64} :
    ∀ pt, ¬ WrP (stopSink m l0 bs sink) (stopOwn m S job.entry) c m0 pt s q
  | .own _, h => h
  | .call _ _, ⟨_, _, _, h⟩ => h
  | .ret, h => h

/-- **The kit's hypotheses hold** for a trampoline and a sink entered at a stop entry `l`, from `drain`'s
entry with the runtime's state and the workers' scratches in place and `drain`'s stack and the pool's
counter off them (`OffRt`), the claims' steps those of their blocks (`hsplit`). -/
theorem trampSteps_stop {l : Label} (hl : l ∈ stopEntries) (hje : job.entry = Kraken.label! l)
    (hse : sink.entry = Kraken.label! l)
    (hsplit : ∀ c, steps c = (List.range' c.start (c.stop - c.start)).flatMap (bs c))
    (hrt : RtAt rt σ m.dmem) (htls : TlsScratch σ T tbs off lines m.dmem)
    (hoff : ∀ p, scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p)
    (hctr : ∀ p, InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 p → OffRt σ T tbs off lines p) :
    TrampSteps rt S T tbs off job cell L O steps l0 Eq Inv J Ready Free σ lines (fun _ ↦ []) m Ss sink idJob
      (fun _ ↦ False) first k blk (· = m.dmem) (stopSink m l0 bs sink) (stopOwn m S job.entry) where
  sk := {
    init := fun _ hd ↦ by subst hd; rfl
    reads := fun _ _ _ h _ _ ↦ h
    final := fun _ s _ ↦ ⟨s.1, rfl, fun _ hq ↦ hq.elim (·.elim) fun ⟨_, hb, _⟩ ↦ nomatch hb⟩
    split := hsplit
    bl0 := fun _ ↦ trivial
    flat := fun _ _ ↦ List.flatten_singleton
    start := fun _ _ _ _ _ _ _ _ _ _ hr _ _ _ _ _ ↦ ⟨rfl, rfl, hr⟩
    rep := fun _ _ _ _ _ _ _ h ↦ h.2.2
    seg := fun _ _ _ _ _ _ _ _ h ↦ .done _ (.inl ⟨l, hl, h.2.1.trans hse⟩)
    wrIn := fun _ _ _ _ _ _ _ h ↦ h.elim
    excl := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h ↦ h.elim
    atomicOnly := fun _ _ _ _ _ _ _ _ _ h ↦ h.elim (·.elim) (·.elim)
    keep := fun _ _ _ _ _ _ _ _ _ _ _ ↦ ⟨id, id⟩
    stable := fun _ _ _ _ _ _ _ _ _ h _ hR _ _ _ ↦ ⟨h.1, h.2.1, hR⟩
    done := fun _ _ _ _ _ _ h ↦ absurd h.1 (by simp [stopSink]) }
  init := ⟨rfl, fun _ h ↦ h, fun _ _ ↦ rfl⟩
  final := fun M s hs ⟨hk, hso⟩ ↦ ⟨m.dmem, σ, lines, by rw [hs], fun q hq ↦ hso q fun h ↦ hq (h.elim .inl (.inr ∘ .inl)),
    ProverX64V3Clmul.Runtime.rtStep_of_offRt (m' := { m with dmem := M }) hrt htls hk hso
      fun p hp ↦ hp.elim (fun h ↦ hoff p (by unfold scratch InRange at h; unfold scratchRet InRange; omega)) (hctr p),
    jobHeap_nil⟩
  poolE := fun _ _ ⟨hk, hso⟩ hk' hso' ↦ ⟨fun p hp ↦ hk' p (hk p hp), fun q hq ↦ (hso' q hq).trans (hso q hq)⟩
  poolJ := fun _ _ hq ↦ (hq.elim (·.elim) fun ⟨_, hb, _⟩ ↦ nomatch hb)
  privPool := fun _ _ _ h ↦ h.elim
  start := fun _ _ _ _ _ _ _ _ _ _ _ ↦ rfl
  own := fun _ _ _ _ _ _ _ h _ _ ↦ .done _ (.inl ⟨l, hl, h.trans hje⟩)
  carry := fun _ _ _ _ _ _ _ _ _ _ _ _ h _ _ ↦ .done _ (.inl ⟨l, hl, h.2.1.trans hse⟩)
  ret := fun _ _ _ _ _ _ _ _ _ _ h _ _ ↦ absurd h.1 (by simp [stopSink])
  stableOwn := fun _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ ↦ h
  stableCall := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ hR _ _ _ ↦ ⟨trivial, h.1, h.2.1, hR.1⟩
  callSets := fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ ⟨id, id⟩
  exclOwn := fun _ _ _ _ p _ _ _ _ _ _ _ _ _ _ _ hw ↦ absurd hw (stop_wr p)
  keepOwn := fun _ _ _ _ _ _ _ _ _ _ _ ↦ ⟨id, id⟩
  atomicOwn := fun _ _ _ _ _ _ _ _ _ h ↦ h.elim (·.elim) (·.elim)
  accPool := fun _ _ p _ _ _ h ↦ h.elim (absurd · (stop_rd p)) (absurd · (stop_wr p))

/-- **A dispatch whose claims stop at once realizes its steps** (`StepsRealized`, by the kit), for any
number of tasks. -/
theorem stepsRealized_stop {l : Label} (hl : l ∈ stopEntries) (hje : job.entry = Kraken.label! l)
    (hsplit : ∀ c, steps c = (List.range' c.start (c.stop - c.start)).flatMap (bs c))
    (hrt : RtAt rt σ m.dmem) (htls : TlsScratch σ T tbs off lines m.dmem)
    (hoff : ∀ p, scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p)
    (hctr : ∀ p, InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 p → OffRt σ T tbs off lines p) :
    StepsRealized rt S T tbs off job cell L O steps l0 Eq Inv J Ready Free σ lines (fun _ ↦ []) m :=
  (trampSteps_stop (sink := ⟨0, 0, Kraken.label! l⟩) (Ss := 0) (first := 0) (k := 0) (blk := fun _ ↦ [])
    hl hje rfl hsplit hrt htls hoff hctr).stepsRealized

end

end

end ProverX64V3Clmul.Runtime.StepsKit
