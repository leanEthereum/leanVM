module

public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Contract
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Rt
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Call
public import ProverX64V3Clmul.Mle.FillTab.Disp
public import ProverX64V3Clmul.Mle.EqTabSer.Facts

/-!
# `slot_weights`' effect on the runtime, from its entry

From its entry `m0` to each later state `d`, `slot_weights` keeps `RunAt bl σc lines' d`: a `Frame`
from `m0` that writes the stack below the entry's RSP, `out` and the pool's memory `D` (`W`,
`SwPost`'s) and gives the runtime the workers' old scratch lines (`oldLine`); the heap blocks `bl`
live (`eq`'s table, the output), each block's bytes the runtime's, unmapped or an old line's at the
entry; the entry's live blocks but the old lines still live; the dispatch's shared memory, with the
scratches `lines'`, none of the blocks' bytes. `Run` is `RunAt` at some `σc` and `lines'`.

- `Frame.drop_born`: writes to bytes that were the runtime's, unmapped or given need not be named.
- `RunAt.write`, `Run.step`: a run of the function's own code, writing its frame, `out` and its
  blocks.
- `RunAt.call`: a call into the runtime that hands out new blocks.
- `RunAt.byD`: the run with `D` for the old lines.
- `frame_scratch`, `frame_scratchRet`: the function's frame is on the entry's stack.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotWeights

open NativeRustcX64 ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr
open ProverAsm.Runtime hiding Disp
open ProverAsm.Model.KeccakGkr (Shape)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open LeanVM.Protocol.Verifier

@[expose] public section

/-- The memory `slot_weights`' run may write (`SwPost`'s): the stack below the entry's RSP, `out`
and `D`. -/
def W (S : Nat) (D : BitVec 64 → Prop) (m0 : MachineData) (p : BitVec 64) : Prop :=
  scratch m0 (S + frameBytes) p ∨ InRange (reg m0 .rdi) 24 p ∨ D p

/-- The function's outer memory: the runtime's, the callees' stack below the frame, and `D`. -/
def Out [Kraken.Labels] (S : Nat) (σ : RtState) (D : BitVec 64 → Prop) (m0 : MachineData)
    (a : BitVec 64) : Prop :=
  σ.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 (S + frameBytes)) S a ∨ D a

/-- The function's frame: the `128` bytes below the entry's RSP. -/
abbrev Fr (m0 : MachineData) : BitVec 64 → Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 frameBytes) frameBytes

/-- A byte of one of the entry's scratch lines. -/
def oldLine (X : Disp) (lines : Nat → BitVec 64 × Nat) (p : BitVec 64) : Prop :=
  ∃ i < X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p

/-- What the function's calls may release of the entry's memory: the runtime's, and the workers' old lines. -/
abbrev SwRel (σ : RtState) (X : Disp) (lines : Nat → BitVec 64 × Nat) (p : BitVec 64) : Prop :=
  σ.own p ∨ oldLine X lines p

/-- **The run so far**, the runtime at `σc`, the scratches at `lines'`: a `Frame` from the entry
that writes `W` and gives the old lines (`oldLine`, all of them `D`'s); the blocks `bl` live, each
block's bytes the runtime's, unmapped or the old lines' at the entry, none of them a byte of the
entry's live blocks of positive size but the old lines, which stay live; the dispatch's shared
memory with the lines `lines'`, from the runtime's memory, unmapped memory or `D` at the entry and
none of the blocks' bytes; the workers' array as `CallSince` says. -/
structure RunAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop) (m0 : MachineData)
    (bl : List (BitVec 64 × Nat)) (σc : RtState) (lines' : Nat → BitVec 64 × Nat)
    (d : MachineData) : Prop where
  frame : Frame rt σ σc (W S D m0) (oldLine X lines) m0 d
  blocks : ∀ b ∈ bl, b ∈ σc.live ∧
    ∀ p, InRange b.1 b.2 p → σ.own p ∨ (m0.dmem.get? p).isNone ∨ oldLine X lines p
  lineD : ∀ p, oldLine X lines p → D p
  keep : ∀ b ∈ σ.live, 0 < b.2 → (∀ i < X.T, b ≠ lineBlock (lines i)) → b ∈ σc.live
  fresh : ∀ b ∈ bl, ∀ b' ∈ σ.live, 0 < b'.2 → (∀ i < X.T, b' ≠ lineBlock (lines i)) → b ≠ b'
  disp : DispAt X σc lines' d.dmem
  born : ∀ i < X.T, ∀ p, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p →
    σ.own p ∨ (m0.dmem.get? p).isNone ∨ D p
  blOff : ∀ b ∈ bl, ∀ p, InRange b.1 b.2 p → ¬ X.Shared lines' d.dmem p
  since : 2 ≤ X.T → CallSince X.T X.p X.wp [] σ lines m0.dmem σc lines' d.dmem

/-- `RunAt` at some runtime state and scratches. -/
def Run [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop) (m0 : MachineData)
    (bl : List (BitVec 64 × Nat)) (d : MachineData) : Prop :=
  ∃ σc lines', RunAt rt S σ X lines D m0 bl σc lines' d

end

public section

variable [Kraken.Labels] {rt : Runtime} {σ σc : RtState} {W0 W' G : BitVec 64 → Prop}
  {m0 d d' : MachineData}

omit [Kraken.Labels] in
/-- A byte unmapped now was unmapped at the entry, or `R`'s. -/
theorem rel_of_none {R : BitVec 64 → Prop} {e e' : DataMem} (hk : KeptOff R e e') {p : BitVec 64} (h : (e'.get? p).isNone) :
    R p ∨ (e.get? p).isNone := by
  by_cases hr : R p
  · exact .inl hr
  · refine .inr ?_
    cases h0 : e.get? p with
    | none => rfl
    | some _ => exact absurd h (not_isNone_of_isSome (hk p hr (by rw [h0]; rfl)))

/-- Writes to bytes that were the runtime's, unmapped or given at the entry need not be named. -/
theorem Frame.drop_born (hf : Frame rt σ σc (fun p ↦ W0 p ∨ W' p) G m0 d)
    (h : ∀ p, W' p → W0 p ∨ σ.own p ∨ (m0.dmem.get? p).isNone ∨ G p) : Frame rt σ σc W0 G m0 d := by
  obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := hf
  refine ⟨hk, hinv, hla, fun p hp ↦ hs p fun h' ↦ hp ?_, ho, hgs⟩
  rcases h' with h' | (h' | h') | h' | h'
  · exact .inl h'
  · exact .inr (.inl h')
  · rcases h p h' with h'' | h'' | h'' | h''
    · exact .inr (.inl h'')
    · exact .inl h''
    · exact .inr (.inr (.inr h''))
    · exact .inr (.inr (.inl h''))
  · exact .inr (.inr (.inl h'))
  · exact .inr (.inr (.inr h'))

/-- Gifts that were the runtime's, unmapped or `G`'s at the entry are `G`'s. -/
theorem Frame.drop_gift {G' : BitVec 64 → Prop} (hf : Frame rt σ σc W0 (fun p ↦ G p ∨ G' p) m0 d)
    (h : ∀ p, G' p → σ.own p ∨ (m0.dmem.get? p).isNone ∨ G p) : Frame rt σ σc W0 G m0 d := by
  obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := hf
  refine ⟨fun p hp hm ↦ hk p (fun h' ↦ ?_) hm, hinv, hla, fun p hp ↦ hs p fun h' ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
  · rcases h' with h' | h' | h'
    · exact hp (.inl h')
    · exact hp (.inr h')
    · rcases h p h' with h'' | h'' | h''
      · exact hp (.inl h'')
      · exact not_isNone_of_isSome hm h''
      · exact hp (.inr h'')
  · rcases h' with h' | h' | (h' | h') | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))
    · rcases h p h' with h'' | h'' | h''
      · exact .inl h''
      · exact .inr (.inr (.inr h''))
      · exact .inr (.inr (.inl h''))
    · exact .inr (.inr (.inr h'))
  · rcases ho p hp with h' | h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr h')
    · exact h p h'

variable {S Sc : Nat} {X : Disp} {lines : Nat → BitVec 64 × Nat} {D : BitVec 64 → Prop}
  {sh : Shape} {c : KeccakClaim} {pp wp : BitVec 64} {first count : Nat}

omit [Kraken.Labels] in
/-- The frame's bytes are on the entry's stack, with the return address. -/
theorem frame_scratchRet (hs : StackOk m0 (S + frameBytes)) {p : BitVec 64} (hp : Fr m0 p) :
    scratchRet m0 (S + frameBytes) p := by
  have h1 := hs.1
  have h2 := hs.2.1
  unfold Fr frameBytes at *
  rw [inRange_num (toNat_sub_of_le (by omega)) (by omega)] at hp
  rw [scratchRet_iff h1 h2]
  omega

omit [Kraken.Labels] in
/-- The frame's bytes are below the entry's RSP. -/
theorem frame_scratch (hs : StackOk m0 (S + frameBytes)) {p : BitVec 64} (hp : Fr m0 p) :
    scratch m0 (S + frameBytes) p := by
  have h1 := hs.1
  unfold Fr frameBytes at *
  rw [inRange_num (toNat_sub_of_le (by omega)) (by omega)] at hp
  rw [scratch_iff h1]
  omega

/-- A byte the runtime's, unmapped or `D`'s at the entry is not on the entry's stack. -/
theorem born_not_scratchRet (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    {p : BitVec 64} (h : σ.own p ∨ (m0.dmem.get? p).isNone ∨ D p) :
    ¬ scratchRet m0 (S + frameBytes) p := fun hs ↦ by
  rcases h with h | h | h
  · exact hpre.rt.2.2.2.1 p hs h
  · have hm := hpre.rt.1.2.2
    unfold scratchRet InRange at hs
    have := hm _ hs
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
    exact not_isNone_of_isSome this h
  · exact hpre.dNotStack p h hs

/-- An old line's byte is `D`'s: the dispatch may write it. -/
theorem oldLine_d (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0) {p : BitVec 64}
    (h : oldLine X lines p) : D p :=
  hpre.dW p (.inr (.inr h))

omit [Kraken.Labels] in
theorem inRange_first {b : BitVec 64 × Nat} (h : 0 < b.2) : InRange b.1 b.2 b.1 := by
  unfold InRange
  rw [BitVec.sub_self]
  exact h

omit [Kraken.Labels] in
/-- A byte of a scratch line: the line has positive length. -/
theorem line_pos {l : BitVec 64 × Nat} {p : BitVec 64}
    (h : InRange (lineBlock l).1 (lineBlock l).2 p) : 0 < l.2 := by
  unfold InRange lineBlock lineBytes at h
  simp only at h
  rcases Nat.eq_zero_or_pos l.2 with h0 | h0
  · rw [h0] at h; omega
  · exact h0

omit [Kraken.Labels] in
/-- **Two live blocks, distinct, share no byte.** -/
theorem live_disj {σ : RtState} {d : DataMem} (h : LiveApart σ d) {b b' : BitVec 64 × Nat}
    (hb : b ∈ σ.live) (hb' : b' ∈ σ.live) (hne : b ≠ b') {p : BitVec 64} (hp : InRange b.1 b.2 p)
    (hp' : InRange b'.1 b'.2 p) : False :=
  ProverX64V3Clmul.Runtime.not_inRange_of_apart (@List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ Or.symm h⟩ h.2.1 _ hb _ hb' hne)
    (h.2.2 b hb).2.1 (h.2.2 b' hb').2.1 hp' hp

/-- **The first byte of a live block of the entry** of positive size, no old line, was neither the
runtime's, nor unmapped, nor an old line's. -/
theorem live_first (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (hpos : 0 < b.2)
    (hnl : ∀ i < X.T, b ≠ lineBlock (lines i)) :
    ¬ (σ.own b.1 ∨ (m0.dmem.get? b.1).isNone ∨ oldLine X lines b.1) := fun h ↦ by
  have hla := hpre.rt.2.2.1
  have hm := (hla.2.2 b hb).1 0 hpos
  have ho := hla.1 b hb 0 hpos
  rw [BitVec.add_zero] at hm ho
  rcases h with h | h | ⟨i, hi, hin⟩
  · exact ho h
  · exact not_isNone_of_isSome hm h
  · exact live_disj hla hb ((hpre.disp.tls i hi).2.1 (line_pos hin)) (hnl i hi)
      (inRange_first hpos) hin

omit [Kraken.Labels] in
/-- The callees' stack below the frame, at a state `128` bytes below the entry. -/
theorem scratch_below {dd : MachineData} (hT : S + frameBytes ≤ (rspOf m0).toNat)
    (hr : rspOf dd = rspOf m0 - BitVec.ofNat 64 frameBytes) {p : BitVec 64} (h : scratch dd S p) :
    scratch m0 (S + frameBytes) p ∧
      InRange (rspOf m0 - BitVec.ofNat 64 (S + frameBytes)) S p := by
  have hd : (rspOf dd).toNat = (rspOf m0).toNat - frameBytes := by
    rw [hr, toNat_sub_of_le (by omega)]
  have hl := (rspOf m0).isLt
  rw [scratch_iff (by omega), hd] at h
  refine ⟨by rw [scratch_iff hT]; omega, ?_⟩
  rw [inRange_num (toNat_sub_of_le hT) (by omega)]
  omega

variable {bl : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {d1 d2 : MachineData}

/-- **The run with `D` for the old lines**: a `Frame` that gives `D`, the blocks' bytes the
runtime's, unmapped or `D`'s at the entry. -/
theorem RunAt.byD (h : RunAt rt S σ X lines D m0 bl σc lines' d) :
    Frame rt σ σc (W S D m0) D m0 d ∧ ∀ b ∈ bl, b ∈ σc.live ∧
      ∀ p, InRange b.1 b.2 p → σ.own p ∨ (m0.dmem.get? p).isNone ∨ D p :=
  ⟨h.frame.mono (fun _ h ↦ h) h.lineD, fun b hb ↦ ⟨(h.blocks b hb).1, fun p hp ↦
    ((h.blocks b hb).2 p hp).imp_right (Or.imp_right (h.lineD p))⟩⟩

/-- `RunAt.byD` at some runtime state. -/
theorem Run.byD (h : Run rt S σ X lines D m0 bl d) :
    ∃ σc, Frame rt σ σc (W S D m0) D m0 d ∧ ∀ b ∈ bl, b ∈ σc.live ∧
      ∀ p, InRange b.1 b.2 p → σ.own p ∨ (m0.dmem.get? p).isNone ∨ D p :=
  let ⟨σc, _, h⟩ := h
  ⟨σc, h.byD⟩

/-- `CallSince` at the end of a run with a `Frame` from the entry, to another runtime state at the same memory. -/
theorem since_frame {σ2 : RtState} {W2 : BitVec 64 → Prop} {m2 : MachineData} {e : DataMem}
    (L : CallSince X.T X.p X.wp [] σ lines m0.dmem σc lines' e) (hf : Frame rt σ σ2 W2 (oldLine X lines) m0 m2) :
    CallSince X.T X.p X.wp [] σ lines m0.dmem σ2 lines' e :=
  L.at_end (fun q hq ↦ .inl ((hf.2.2.2.2.1 q hq).elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h))) L.lines hf.2.2.2.2.2.2

/-- **A call since the entry** that may take and unmap `G`, each byte of it loose at the entry, and keeps the workers'
array and its pointer. -/
theorem since_give {rs : List (BitVec 64 × Nat)} {σ1 σ2 : RtState} {l1 : Nat → BitVec 64 × Nat} {Wk G1 : BitVec 64 → Prop}
    {m1 m2 : MachineData} {e : DataMem} (L : CallSince X.T X.p X.wp rs σ lines e σ1 l1 m1.dmem)
    (hf : Frame rt σ1 σ2 Wk G1 m1 m2) (hG : ∀ q, G1 q → Loose σ X.T lines rs e q) (hnw : NoWrap X.wp (workerBytes * X.T))
    (ha : ∀ q, InRange (X.p + BitVec.ofNat 64 poolWorkers) 8 q ∨ InRange X.wp (workerBytes * X.T) q →
      m2.dmem.get? q = m1.dmem.get? q) : CallSince X.T X.p X.wp rs σ lines e σ2 l1 m2.dmem := by
  -- The array's clauses hold for whatever the runtime owns.
  have A : CallSince X.T X.p X.wp rs { σ1 with own := fun _ ↦ True } l1 m1.dmem { σ1 with own := fun _ ↦ True } l1 m2.dmem :=
    .of_agree (fun _ hn _ ↦ absurd (.inl (.inl trivial)) hn) (fun _ _ ↦ .inl (.inl trivial))
      (fun _ _ _ _ ↦ .inl (.inl trivial)) ⟨rfl, rfl⟩ hnw ha
  refine ⟨fun q hn hm ↦ hf.1 q (fun h ↦ hn (h.elim (L.own q) (hG q))) (L.kept q hn hm),
    fun q hq ↦ (hf.2.2.2.2.1 q hq).elim (L.own q) fun h ↦ h.elim (fun h ↦ L.loose (.inl (.inr (.inl h)))) (hG q),
    L.lines, ⟨hf.2.2.2.2.2.2.1.trans L.threads.1, hf.2.2.2.2.2.2.2.trans L.threads.2⟩,
    A.workers.trans L.workers, fun i hi hs ↦ ?_⟩
  rcases A.started i hi hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases L.started i hi h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact .inl ⟨h3, h2.trans h4⟩
    · exact .inr ⟨h3, h2.trans h4⟩
  · exact .inr ⟨h1, h2.trans (congrFun L.threads.2 i)⟩

/-- A fixed shared byte now was a shared byte at the entry. -/
theorem RunAt.fixed (h : RunAt rt S σ X lines D m0 bl σc lines' d) {q : BitVec 64}
    (hq : X.Fixed d.dmem q) : X.Shared lines m0.dmem q :=
  Mle.FillTab.Disp.shared_iff.mpr (.inl (Mle.FillTab.Disp.fixed_since
    (fun hT ↦ .of_since (h.since hT) ((h.since hT).threads.2.symm.trans h.disp.thr)) hq))

/-- **A shared byte is not on the entry's stack.** -/
theorem RunAt.notStack (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (h : RunAt rt S σ X lines D m0 bl σc lines' d) {q : BitVec 64}
    (hs : X.Shared lines' d.dmem q) : ¬ scratchRet m0 (S + frameBytes) q := fun hst ↦ by
  rcases Mle.FillTab.Disp.shared_iff.mp hs with hf | ⟨i, hi, hin⟩
  · exact hpre.stackX q hst (h.fixed hf)
  · exact born_not_scratchRet hpre (h.born i hi q hin) hst

/-- **A shared byte is not `out`'s.** -/
theorem RunAt.notOut (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (h : RunAt rt S σ X lines D m0 bl σc lines' d) {q : BitVec 64}
    (hs : X.Shared lines' d.dmem q) : ¬ InRange (reg m0 .rdi) 24 q := fun ho ↦ by
  obtain ⟨j, hj, rfl⟩ := Mle.EqTabSer.eq_add_of_inRange ho
  rcases Mle.FillTab.Disp.shared_iff.mp hs with hf | ⟨i, hi, hin⟩
  · exact hpre.outS j hj (h.fixed hf)
  · rcases h.born i hi _ hin with h' | h' | h'
    · exact (hpre.out.2.2.2.2 j hj).1 h'
    · exact not_isNone_of_isSome (hpre.out.1 j hj) h'
    · exact (hpre.out.2.2.2.2 j hj).2 h'

/-- **Writes of the function's own**, in the frame, `out` or the run's blocks: the run's state is
kept. -/
theorem RunAt.write (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (h : RunAt rt S σ X lines D m0 bl σc lines' d) (hk : Kept d.dmem d'.dmem)
    {Wk : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem Wk)
    (hW : ∀ p, Wk p → Fr m0 p ∨ InRange (reg m0 .rdi) 24 p ∨ ∃ b ∈ bl, InRange b.1 b.2 p) :
    RunAt rt S σ X lines D m0 bl σc lines' d' := by
  have hst := hpre.rt.1
  have hf := h.frame
  have hrt : RtAt rt σc d.dmem := hf.rtAt
  have hout : ∀ p, InRange (reg m0 .rdi) 24 p → ¬ σc.own p := fun p hp ho ↦ by
    obtain ⟨i, hi, rfl⟩ := Mle.EqTabSer.eq_add_of_inRange hp
    rcases hf.2.2.2.2.1 _ ho with h' | h' | h'
    · exact (hpre.out.2.2.2.2 i hi).1 h'
    · exact not_isNone_of_isSome (hpre.out.1 i hi) h'
    · exact (hpre.out.2.2.2.2 i hi).2 (h.lineD _ h')
  have f2 : Frame rt σc σc Wk (fun _ ↦ False) d d' := by
    refine Frame.of_same hrt hk hs (fun p hp ↦ ?_) fun l hl i hi hp ↦ ?_
    · rcases hW p hp with h' | h' | ⟨b, hbm, hin⟩
      · exact Frame.not_own hpre.rt hf (fun p hp ↦ hpre.dNotStack p (h.lineD p hp))
          (frame_scratchRet hst h')
      · exact hout p h'
      · exact (Frame.live_off hf (h.blocks b hbm).1 hin).1
    · rcases hW _ hp with h' | h' | ⟨b, hbm, hin⟩
      · exact hpre.rt.2.2.2.2.2 l hl i hi (frame_scratchRet hst h')
      · exact hpre.out.2.2.2.1 l hl i hi h'
      · exact (Frame.live_off hf (h.blocks b hbm).1 hin).2 l hl i hi rfl
  -- A shared byte is not written.
  have hnW : ∀ q, X.Shared lines' d.dmem q → ¬ Wk q := fun q hq hw ↦ by
    rcases hW q hw with h' | h' | ⟨b, hbm, hin⟩
    · exact h.notStack hpre hq (frame_scratchRet hst h')
    · exact h.notOut hpre hq h'
    · exact h.blOff b hbm q hin hq
  have harr : 2 ≤ X.T → ∀ q, InRange X.wp (workerBytes * X.T) q → d'.dmem.get? q = d.dmem.get? q :=
    fun hT q hq ↦ hs q (hnW q (Mle.FillTab.Disp.shared_of_array hT hq))
  refine ⟨Frame.drop_born ((hf.trans f2).mono (fun _ h ↦ h) fun _ h ↦ h.elim id False.elim)
      fun p hp ↦ ?_, h.blocks, h.lineD, h.keep, h.fresh,
    h.disp.of_kept hk fun q hq ↦ hs q (hnW q hq),
    h.born, fun b hb p hp ↦ by
      rw [Mle.FillTab.Disp.shared_congr harr]; exact h.blOff b hb p hp,
    fun hT ↦ (h.since hT).trans (h.disp.since_write hT hk fun q hq ↦ hs q (hnW q hq))⟩
  rcases hW p hp with h' | h' | ⟨b, hbm, hin⟩
  · exact .inl (.inl (frame_scratch hst h'))
  · exact .inl (.inr (.inl h'))
  · exact .inr ((h.blocks b hbm).2 p hin)

/-- **A run of the function's own code**: from `d` to `d'`, mapped memory kept and the writes in
the frame or in the run's blocks. -/
theorem Run.step (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (h : Run rt S σ X lines D m0 bl d) (hk : Kept d.dmem d'.dmem) {Wk : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem Wk)
    (hW : ∀ p, Wk p → Fr m0 p ∨ ∃ b ∈ bl, InRange b.1 b.2 p) : Run rt S σ X lines D m0 bl d' :=
  let ⟨σc, l', h⟩ := h
  ⟨σc, l', h.write hpre hk hs fun p hp ↦ (hW p hp).imp_right .inr⟩

/-- **A call into the runtime** from `d1`, RSP `128` below the entry's: its effect a `Frame` that
writes the callees' stack and gives `G` (bytes the runtime's, unmapped or old lines' at the entry,
none shared); each live block still live or given back whole, no new one with a shared byte (`hnew`); the new blocks `bl'` live, born the
same way, none of the entry's live blocks and none shared. -/
theorem RunAt.call (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (h : RunAt rt S σ X lines D m0 bl σc lines' d1)
    (hr : rspOf d1 = rspOf m0 - BitVec.ofNat 64 frameBytes) {σ2 : RtState}
    {G : BitVec 64 → Prop} (hf : Frame rt σc σ2 (scratch d1 S) G d1 d2)
    (hG : ∀ p, G p → (σ.own p ∨ (m0.dmem.get? p).isNone ∨ oldLine X lines p) ∧
      ¬ X.Shared lines' d1.dmem p)
    (hlive : ∀ b ∈ σc.live, b ∈ σ2.live ∨ (0 < b.2 ∧ ∀ p, InRange b.1 b.2 p → G p))
    (hnew : ∀ b ∈ σ2.live, b ∈ σc.live ∨ ∀ p, InRange b.1 b.2 p → ¬X.Shared lines' d1.dmem p)
    ⦃bl' : List (BitVec 64 × Nat)⦄
    (hbl : ∀ b ∈ bl', b ∈ σ2.live ∧
      (∀ p, InRange b.1 b.2 p → σ.own p ∨ (m0.dmem.get? p).isNone ∨ oldLine X lines p) ∧
      (∀ b' ∈ σ.live, 0 < b'.2 → (∀ i < X.T, b' ≠ lineBlock (lines i)) → b ≠ b') ∧
      ∀ p, InRange b.1 b.2 p → ¬ X.Shared lines' d1.dmem p) :
    RunAt rt S σ X lines D m0 bl' σ2 lines' d2 := by
  have hsc : ∀ p, scratch d1 S p → scratchRet m0 (S + frameBytes) p := fun p hp ↦ by
    have := (scratch_below hpre.rt.1.1 hr hp).1
    unfold scratch at this
    unfold scratchRet
    unfold InRange at this ⊢
    omega
  -- What the call changes is none of the shared bytes.
  have hnS : ∀ q, (σc.own q ∨ scratch d1 S q ∨ G q ∨ (d1.dmem.get? q).isNone) →
      ¬ X.Shared lines' d1.dmem q := fun q hq hs ↦ by
    rcases hq with hq | hq | hq | hq
    · exact (h.disp.own q hs).1 hq
    · exact h.notStack hpre hs (hsc q hq)
    · exact (hG q hq).2 hs
    · exact not_isNone_of_isSome (h.disp.mapped q hs) hq
  have hsame := hf.2.2.2.1
  have harr : 2 ≤ X.T → ∀ q, InRange X.wp (workerBytes * X.T) q →
      d2.dmem.get? q = d1.dmem.get? q :=
    fun hT q hq ↦ hsame q fun hc ↦ hnS q hc (Mle.FillTab.Disp.shared_of_array hT hq)
  have hF : Frame rt σ σ2 (W S D m0) (oldLine X lines) m0 d2 :=
    Frame.drop_gift ((h.frame.trans hf).mono (fun p hp ↦ hp.elim id fun h' ↦
      .inl (scratch_below hpre.rt.1.1 hr h').1) fun _ h ↦ h) fun p hp ↦ (hG p hp).1
  refine ⟨hF,
    fun b hb ↦ ⟨(hbl b hb).1, (hbl b hb).2.1⟩, h.lineD, fun b hb hpos hnl ↦ ?_,
    fun b hb ↦ (hbl b hb).2.2.1,
    h.disp.of_run hf (fun q hq ↦ hsame q fun hc ↦ hnS q hc hq) (fun q hq ↦ (hG q hq).2) (fun i hi hpos ↦ ?_) hnew,
    h.born, fun b hb p hp ↦ by
      rw [Mle.FillTab.Disp.shared_congr harr]; exact (hbl b hb).2.2.2 p hp,
    fun hT ↦ since_give (h.since hT) hf (fun q hq ↦ .inl (hG q hq).1) (PoolAt.array (h.disp.pool hT).pool).2
      fun q hq ↦ hsame q fun hc ↦ hnS q hc (Mle.FillTab.Disp.shared_of_workers hT hq)⟩
  · rcases hlive b (h.keep b hb hpos hnl) with h' | ⟨-, hg⟩
    · exact h'
    · exact absurd (hG _ (hg _ (inRange_first hpos))).1 (live_first hpre hb hpos hnl)
  · rcases hlive _ ((h.disp.tls i hi).2.1 hpos) with h' | ⟨hpos', hg⟩
    · exact h'
    · have h0 := inRange_first hpos'
      exact ((hG _ (hg _ h0)).2 (.inl (.inr (.inr ⟨i, hi, h0⟩)))).elim

end

end ProverX64V3Clmul.KeccakGkr.SlotWeights
