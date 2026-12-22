module

public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Contract
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Rt
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Call

/-!
# `slot_weights`' effect on the runtime, from its entry

From its entry `m0` to each later state `d`, `slot_weights` keeps `Run bl d`: a `Frame` from `m0`
that writes the stack below the entry's RSP, `out` and the pool's memory `D` (`W`, `SwPost`'s),
gives the runtime `D`, and holds the heap blocks `bl` live, each block's bytes the runtime's,
unmapped or `D`'s at the entry (`eq`'s table, the output).

- `Frame.drop_born`: writes to bytes that were the runtime's, unmapped or given need not be named.
- `Run.step`: a run of the function's own code, writing its frame and its blocks.
- `frame_scratch`, `frame_scratchRet`: the function's frame is on the entry's stack.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotWeights

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr
open ProverAsm.Model.KeccakGkr (Shape)
open ProverX64V3Clmul.Mle.FillTab (Disp)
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

/-- **The run so far**: a `Frame` from the entry `m0` that writes `W` and gives `D`, the blocks `bl`
live, each block's bytes the runtime's, unmapped or `D`'s at the entry. -/
def Run [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (D : BitVec 64 → Prop)
    (m0 : MachineData) (bl : List (BitVec 64 × Nat)) (d : MachineData) : Prop :=
  ∃ σc : RtState, Frame rt σ σc (W S D m0) D m0 d ∧ ∀ b ∈ bl, b ∈ σc.live ∧
    ∀ p, InRange b.1 b.2 p → σ.own p ∨ (m0.dmem.get? p).isNone ∨ D p

end

public section

variable [Kraken.Labels] {rt : Runtime} {σ σc : RtState} {W0 W' G : BitVec 64 → Prop}
  {m0 d d' : MachineData}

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
  refine ⟨hk, hinv, hla, fun p hp ↦ hs p fun h' ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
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

/-- **A run of the function's own code**: from `d` to `d'`, mapped memory kept and the writes in
the frame or in the run's blocks. -/
theorem Run.step (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    {bl : List (BitVec 64 × Nat)}
    (h : Run rt S σ D m0 bl d) (hk : Kept d.dmem d'.dmem) {Wk : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem Wk)
    (hW : ∀ p, Wk p → Fr m0 p ∨ ∃ b ∈ bl, InRange b.1 b.2 p) : Run rt S σ D m0 bl d' := by
  obtain ⟨σc, hf, hb⟩ := h
  have hst := hpre.rt.1
  have hrt : RtAt rt σc d.dmem := ⟨hf.2.1, hf.2.2.1, hf.2.2.2.2.2⟩
  have f2 : Frame rt σc σc Wk (fun _ ↦ False) d d' := by
    refine Frame.of_same hrt hk hs (fun p hp ↦ ?_) fun l hl i hi hp ↦ ?_
    · rcases hW p hp with h | ⟨b, hbm, hin⟩
      · exact Frame.not_own hpre.rt hf hpre.dNotStack (frame_scratchRet hst h)
      · exact (Frame.live_off hf (hb b hbm).1 hin).1
    · rcases hW _ hp with h | ⟨b, hbm, hin⟩
      · exact hpre.rt.2.2.2.2.2 l hl i hi (frame_scratchRet hst h)
      · exact (Frame.live_off hf (hb b hbm).1 hin).2 l hl i hi rfl
  refine ⟨σc, Frame.drop_born ((hf.trans f2).mono (fun _ h ↦ h) fun _ h ↦ h.elim id False.elim)
    fun p hp ↦ ?_, hb⟩
  rcases hW p hp with h | ⟨b, hbm, hin⟩
  · exact .inl (.inl (frame_scratch hst h))
  · exact .inr ((hb b hbm).2 p hin)

end

end ProverX64V3Clmul.KeccakGkr.SlotWeights
