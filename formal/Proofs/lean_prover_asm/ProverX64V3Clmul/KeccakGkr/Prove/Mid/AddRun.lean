module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddSteps
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueDiv
public import ProverX64V3Clmul.KeccakGkr.Prove.TailPre
public import NativeRustcProverX64.Transcript.Proof.Common

/-!
# `Witness::prove`'s run across `add_scalar`'s writes to the transcript's state (x86-64)

`add_scalar` is inlined in `prove`: it reads the sponge's tag and count, calls `duplex` and stores
the scalar into the sponge's slot, all in the transcript's first `240` bytes (its
`FiatShamirState`).

- `load_count`, `ground_none_of_load`: the count and the tag of a sponge as a walk loads them;
- `psAt_state`: the transcript after a change of its state's bytes, to a sponge `sp'`;
- `RunAt.state`, `MidRunS.state`, `PAcc.state`: the run across writes on the stack and in the
  transcript's state;
- `RunAt.toRunT`: the run as `RunT`, before the proof grew (its block and bytes the entry's).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement.Transcript (StateBytes stateSize)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.Runtime (not_inRange_of_apart)

/-! ## The sponge's tag and count -/

public section

section
open LeanVM.Protocol LeanVM.Protocol.KeccakHash NativeRustc

/-- **The count of a sponge** as an environment loads it: the number of waiting scalars. -/
theorem load_count {env : Env} {r : Nat} {s : Sponge} (h : FsAt env.mem0 (env.base r) s) :
    env.load r 232 8 = BitVec.ofNat 64 s.pending.length := by
  obtain ⟨B, hB, hat⟩ := h
  have hd : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 232) (B.drop 232) := fun i hi ↦ by
    rw [List.length_drop] at hi
    rw [add_add_ofNat, List.getElem_drop]
    exact hat (232 + i) (by omega)
  rw [NativeProver.Transcript.drop_count hB] at hd
  rw [NativeRustcProverX64.Transcript.load_word hd]
  rfl

/-- **A sponge whose tag loads as `0`** has no grind's challenge waiting. -/
theorem ground_none_of_load {env : Env} {r : Nat} {s : Sponge} (h : FsAt env.mem0 (env.base r) s)
    (h0 : env.load r 0 8 = 0) : s.ground = none := by
  obtain ⟨B, hB, hat⟩ := h
  cases hg : s.ground with
  | none => rfl
  | some x =>
    exfalso
    have ht : B.take 8 = wordBytes 1 := by
      obtain ⟨_, spare, _, rfl⟩ := hB
      rw [hg, NativeProver.Transcript.groundBytes_some, List.append_assoc, List.append_assoc,
        List.take_left' (length_wordBytes 1)]
    have h8 : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 0) (B.take 8) := fun i hi ↦ by
      rw [List.length_take] at hi
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, List.getElem_take]
      exact hat i (by omega)
    rw [ht] at h8
    rw [NativeRustcProverX64.Transcript.load_word h8] at h0
    exact absurd h0 (by decide)

end

end

/-! ## The transcript across a change of its state -/

public section

/-- Offset `i` from `a` is in the `n` bytes from `a` exactly when `i < n`. -/
theorem inRange_add_iff {a : BitVec 64} {i n : Nat} (hi : i < 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 i) ↔ i < n := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

/-- The state's bytes are the transcript's. -/
theorem inRange_state {a p : BitVec 64} (h : InRange a stateSize p) : InRange a psSize p :=
  Nat.lt_of_lt_of_le h (by decide)

/-- **The transcript after a change of its state's bytes** (its first `240`) to a state of `sp'`,
the rest of its bytes and its blocks as they were. -/
theorem psAt_state {σ σ' : RtState} {d d' : DataMem} {a : BitVec 64} {sp sp' : Sponge}
    {pf : List UInt8} {os : List (List UInt8)} {h : PsHeap} (hp : ProverStateAt σ d a sp pf os h)
    (hk : Kept d d') {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → (∀ i, stateSize ≤ i → i < psSize → p ≠ a + BitVec.ofNat 64 i) ∧
      ¬InRegions h.blocks p)
    (hl : ∀ b ∈ h.blocks, b ∈ σ'.live) (hfs : FsAt d' a sp') :
    ProverStateAt σ' d' a sp' pf os h := by
  obtain ⟨-, hpv, hov, hobl, hsl, hslots, hdis⟩ := hp
  have agA : ∀ i, stateSize ≤ i → i < psSize →
      d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) :=
    fun i h1 h2 ↦ hs _ fun hw ↦ (hW _ hw).1 i h1 h2 rfl
  have agB : ∀ b ∈ h.blocks, ∀ i < b.2,
      d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i) :=
    fun b hb i hi ↦ hs _ fun hw ↦ (hW _ hw).2 ⟨b, hb, inRange_of_lt _ hi⟩
  refine ⟨hfs,
    bytesVecAt_keep hpv hk (fun i hi ↦ by
        rw [add_add_ofNat]; exact agA _ (by simp only [proofOff, stateSize]; omega)
          (by simp only [proofOff, psSize]; omega))
      (fun b hb ↦ agB b (by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb)))
      fun b hb ↦ hl b (by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb)),
    vecHdrAt_agree hov fun i hi ↦ by
      rw [add_add_ofNat]
      exact agA _ (by simp only [openingsOff, stateSize]; omega)
        (by simp only [openingsOff, psSize]; omega),
    blocksLive_keep hobl hk fun b hb ↦ hl b (by
      simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inr hb)),
    hsl, fun i hi hs' ↦ ?_, hdis⟩
  have hle := hov.2.2.2
  have hcap : h.openings.cap ≠ 0 := fun h0 ↦ by
    rw [h0, show (0 : BitVec 64).toNat = 0 from rfl] at hle; omega
  have hb1 : h.openings.block vecSize = [(h.openings.ptr, vecSize * h.openings.cap.toNat)] := by
    unfold VecHdr.block; split
    · exact absurd ‹_› hcap
    · rfl
  have hob : (h.openings.ptr, vecSize * h.openings.cap.toNat) ∈ h.blocks := by
    simp [PsHeap.blocks, hb1]
  have hsb : ∀ b ∈ h.slots[i].block 1, b ∈ h.blocks := fun b hb ↦ by
    simp only [PsHeap.blocks, List.mem_append, List.mem_flatMap]
    exact .inr ⟨_, List.getElem_mem hs', hb⟩
  refine bytesVecAt_keep (hslots i hi hs') hk (fun j hj ↦ ?_) (fun b hb ↦ agB b (hsb b hb))
    fun b hb ↦ hl b (hsb b hb)
  rw [add_add_ofNat]
  exact agB _ hob _ (by simp only [vecSize] at *; omega)

end

/-! ## The run across `add_scalar`'s writes -/

public section

variable [Kraken.Labels] {c : Call} {lines : Nat → BitVec 64 × Nat} {bl : List Region}
  {sp sp' : Sponge} {σc : RtState} {d d' : MachineData} {g : Nat → BitVec 64}

/-- A byte written on the stack or in the transcript's state is no byte of the transcript past its
state, and none of its blocks'. -/
theorem stateW_off (he : Entry c) {p : BitVec 64}
    (hp : scratchRet c.m0 c.n p ∨ InRange (reg c.m0 .rdx) stateSize p) :
    (∀ i, stateSize ≤ i → i < psSize → p ≠ reg c.m0 .rdx + BitVec.ofNat 64 i) ∧
      ¬InRegions c.h.blocks p := by
  rcases hp with hp | hp
  · exact ⟨fun i _ h2 he' ↦ (he.psBytes_off (.inl (by rw [he']; exact inRange_of_lt _ h2))).1 hp,
      fun hb ↦ (he.psBytes_off (.inr hb)).1 hp⟩
  · refine ⟨fun i h1 h2 he' ↦ ?_, fun ⟨b, hb, hin⟩ ↦ ?_⟩
    · rw [he', inRange_add_iff (by simp only [psSize] at h2; omega)] at hp
      omega
    · obtain ⟨hnwL, -, -, hpwL⟩ := he.apartRest
      exact not_inRange_of_apart ((List.pairwise_cons.mp (List.pairwise_cons.mp hpwL).2).1 b hb)
        (hnwL _ (.tail _ (.head _))) (hnwL b (.tail _ (.tail _ hb))) hin (inRange_state hp)

/-- **The run across writes on the stack and in the transcript's state**, which becomes a state of
`sp'`. -/
theorem RunAt.state (he : Entry c) (h : RunAt c lines bl sp σc d) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p ∨ InRange (reg c.m0 .rdx) stateSize p)
    (hfs : FsAt d'.dmem (reg c.m0 .rdx) sp') : RunAt c lines bl sp' σc d' := by
  have hrt : RtAt c.rt σc d.dmem := ⟨h.frame.2.1, h.frame.2.2.1, h.frame.2.2.2.2.2⟩
  have hG : ∀ p, oldLine c p → ¬scratchRet c.m0 c.n p := fun _ hp ↦ (he.oldLine_off hp).1
  have f2 : Frame c.rt σc σc W (fun _ ↦ False) d d' := by
    refine Frame.of_same hrt hk hs (fun p hp ho ↦ ?_) fun l hl i hi hp ↦ ?_
    · rcases hW p hp with hst | hin
      · exact Frame.not_own he.rt h.frame hG hst ho
      · exact (h.off_of_born he (.inl ho)).2 (.inl (inRange_state hin))
    · rcases hW _ hp with hst | hin
      · exact he.rt.2.2.2.2.2 l hl i hi hst
      · exact he.gotApart.2 l hl i hi (inRange_state hin)
  -- A shared byte, or a byte of the transcript past its state, is not written.
  have hnS : ∀ q, c.X.Shared lines d.dmem q → ¬W q := fun q hq hw ↦ by
    rcases hW q hw with hst | hin
    · exact h.stackX q (.inl hst) hq
    · exact h.stackX q (.inr (.inl (inRange_state hin))) hq
  have hsh : ∀ q, c.X.Shared lines d'.dmem q ↔ c.X.Shared lines d.dmem q :=
    Disp.shared_congr fun hT q hq ↦ hs q (hnS q (Disp.shared_of_array hT hq))
  refine ⟨ProverX64V3Clmul.KeccakGkr.SlotWeights.Frame.drop_born ((h.frame.trans f2).mono (fun _ h ↦ h) fun _ h ↦ h.elim id False.elim)
      fun p hp ↦ ?_, h.keep, h.blocks,
    fun b hb p hp ↦ by rw [hsh]; exact h.blOff b hb p hp,
    ProverX64V3Clmul.Mle.FillTab.DispAt.of_agree h.disp hk (fun q hq ↦ hs q (hnS q hq))
      (fun q hq ↦ (h.disp.own q hq).1) fun i hi ↦ (h.disp.tls i hi).2.1,
    h.linesFrom, fun q hq ↦ by rw [hsh]; exact h.stackX q hq,
    psAt_state h.ps hk hs (fun p hp ↦ stateW_off he (hW p hp)) (h.psLive he) hfs,
    fun hT q hq ↦ (hs q (hnS q (Disp.shared_of_array hT hq))).trans (h.arr hT q hq)⟩
  rcases hW p hp with hst | hin
  · exact .inl (.inl hst)
  · exact .inl (.inr (.inl (inRange_state hin)))

/-- **The blocks of the run across writes on the stack and in the transcript's state.** -/
theorem RunAt.agree_state (he : Entry c) (h : RunAt c lines bl sp σc d) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p ∨ InRange (reg c.m0 .rdx) stateSize p) :
    AgreeBl bl d.dmem d'.dmem := .of_forall fun b hb ↦ .of_get fun i hi ↦ by
  have hin := inRange_of_lt b.1 hi
  refine hs _ fun hx ↦ ?_
  rcases hW _ hx with hst | hst
  · exact he.block_not_stack h hb hin hst
  · exact (h.blOff b hb _ hin).2 (.inl (inRange_state hst))

/-- **`MidRunS` across writes on the stack and in the transcript's state.** -/
theorem MidRunS.state (he : Entry c) (h : MidRunS c bl sp d) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p ∨ InRange (reg c.m0 .rdx) stateSize p)
    (hfs : FsAt d'.dmem (reg c.m0 .rdx) sp') : MidRunS c bl sp' d' := by
  obtain ⟨⟨lines, σc, hr⟩, hpos, hdj⟩ := h
  exact ⟨⟨lines, σc, hr.state he hk hs hW hfs⟩, hpos, hdj⟩

/-- **`PAcc` across writes on the stack and in the transcript's state** that keep the first claim's
`mu`. -/
theorem PAcc.state (he : Entry c) (h : PAcc c sp g d) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p ∨ InRange (reg c.m0 .rdx) stateSize p)
    (hfs : FsAt d'.dmem (reg c.m0 .rdx) sp')
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) 384) (hdf : d'.df = false) :
    PAcc c sp' g d' := by
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := h.run
  have hag : AgreeBl (blk1239 c g) d.dmem d'.dmem := hr.agree_state he hs hW
  have hmuL : 24 * (firstM c).mu.length = 384 := by
    rw [show (firstM c).mu = muM c from rfl, muM_length he]
  exact ⟨h.k.keep (hag.of_sub fun b hb ↦ by simp [blk1239, hb]) (by rw [hmuL]; exact hmu) hdf,
    h.ai.keep hag, h.acc, h.run.state he hk hs hW hfs⟩

/-- **The run as `RunT`**, the proof's block and bytes the entry's. -/
theorem RunAt.toRunT (h : RunAt c lines bl sp σc d) : RunT c lines bl sp c.pf c.h.proof σc d where
  frame := h.frame.mono (fun _ hp ↦ .inl hp) fun _ hp ↦ .inl hp
  keep := fun b hb hpos _ hnl ↦ h.keep b hb hpos hnl
  blocks := fun b hb ↦ ⟨(h.blocks b hb).1, fun p hp ↦ ((h.blocks b hb).2 p hp).elim .inl
    fun h' ↦ .inr (h'.elim .inl fun h'' ↦ .inr (.inl h''))⟩
  blOff := fun b hb p hp ↦ ⟨(h.blOff b hb p hp).1, fun h' ↦ (h.blOff b hb p hp).2 (.inl h'),
    fun h' ↦ (h.blOff b hb p hp).2 (.inr h')⟩
  disp := h.disp
  linesFrom := fun i hi p hp ↦ (h.linesFrom i hi p hp).elim .inl
    fun h' ↦ .inr (h'.elim .inl fun h'' ↦ .inr (.inl h''))
  stackX := fun q hq ↦ h.stackX q (hq.elim .inl fun h' ↦ .inr (h'.elim .inl .inr))
  ps := h.ps
  pvFrom := fun _ hp ↦ .inr (.inr (.inr hp))
  arr := h.arr

end

end ProverX64V3Clmul.KeccakGkr.Prove
