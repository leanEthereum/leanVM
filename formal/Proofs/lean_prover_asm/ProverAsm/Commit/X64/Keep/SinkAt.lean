module

public import ProverAsm.Commit.X64.Keep.BlockSegs
public import ProverAsm.Commit.X64.Keep.SinkRep
public import ProverAsm.Commit.X64.Keep.Hold

/-!
# A sink call's boundaries that do not depend on its code

The boundaries of a sink call (`SinkCodeSteps.At`) that hold for any sink, and how they survive other claims'
steps (`SinkCodeSteps.stable`):

- `otherStep_loc`: another claim's step keeps the claim's own local state;
- `CallRet`: the call has returned to its caller, the runtime in some state with the job's heap live, as
  `SinkCodeSteps.done` asks; `CallRet.stable`: it survives a step of another claim;
- `RetAt`: the boundary after the call's return, with the claim at the start of the next block and the
  representation; `RetAt.stable`, `RetAt.done` (`SinkCodeSteps.done`);
- `runSteps_liftDone`: for the Merkle sink, the segments left after the call returned with its task done are
  nothing on the model (`MerkleInst.cstep_done`), so a returned call is at every later boundary.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **Another claim's step keeps the claim's own local state**: the other claim is of another worker. -/
theorem otherStep_loc {Loc : Type} {T n : Nat} {steps : Claim → List (DataMem × Loc → DataMem × Loc)}
    {c : Claim} {s s' : DataMem × (Claim → Loc)} (h : OtherStep T n steps c s s') : s'.2 c = s.2 c := by
  rcases h with rfl | ⟨c', -, hcc, f, -, rfl⟩
  · rfl
  · have hne : c ≠ c' := fun e ↦ hcc.1 (by rw [e])
    simp [liftStep, hne]

section
variable [Kraken.Labels] {rt : Runtime} {H : DataMem → List (BitVec 64 × Nat)} {m0 : MachineData}
  {st : MachineState} {X : RtState → RtState → Prop}

/-- **The call returned** from its entry `m0`: at its return address with RSP `8` above, the callee-saved
registers and mapped memory kept, the direction flag clear, and the runtime in some state with the job's heap
live (`SinkCodeSteps.done`'s machine part). -/
def CallRet (rt : Runtime) (H : DataMem → List (BitVec 64 × Nat)) (m0 : MachineData) (st : MachineState) :
    Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Saved m0 st.data ∧ st.data.df = false ∧
    ∃ σ', RtAt rt σ' st.data.dmem ∧ ∀ b ∈ H st.data.dmem, b ∈ σ'.live

/-- **A returned call stays returned** when another claim's step changes memory to `M'`, keeping mapped
memory mapped and the runtime in some state with the job's heap live (`SinkCodeSteps.stable`'s hypotheses). -/
theorem CallRet.stable (h : CallRet rt H m0 st) {M' : DataMem} (hk : Kept st.data.dmem M')
    (hrt : ∀ σ₀, RtAt rt σ₀ st.data.dmem → (∀ b ∈ H st.data.dmem, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ H M', b ∈ σ₁.live) ∧ X σ₀ σ₁) :
    CallRet rt H m0 ⟨{ st.data with dmem := M' }, st.pc⟩ := by
  obtain ⟨hpc, hrsp, ⟨hsv, hkp⟩, hdf, σ₀, hσ, hH⟩ := h
  obtain ⟨σ₁, h1, h2, -⟩ := hrt σ₀ hσ hH
  exact ⟨hpc, hrsp, ⟨hsv, fun q hq ↦ hk q (hkp q hq)⟩, hdf, σ₁, h1, h2⟩

/-- **The boundary after the call's return**: the call returned (`CallRet`), the claim at the start of block
`i + 1` (`Bl`), and memory representing the model's state (`Rep`). -/
def RetAt {Loc : Type} (rt : Runtime) (H : DataMem → List (BitVec 64 × Nat))
    (Rep : DataMem → DataMem × (Claim → Loc) → Prop) (Bl : Claim → Nat → Loc → Prop) (c : Claim) (i : Nat)
    (m0 : MachineData) (st : MachineState) (s : DataMem × (Claim → Loc)) : Prop :=
  CallRet rt H m0 st ∧ Bl c (i + 1) (s.2 c) ∧ Rep st.data.dmem s

section
variable {Loc : Type} {Rep : DataMem → DataMem × (Claim → Loc) → Prop} {Bl : Claim → Nat → Loc → Prop}
  {c : Claim} {i : Nat} {s s' : DataMem × (Claim → Loc)}

/-- `RetAt` survives another claim's step (`SinkCodeSteps.stable`). -/
theorem RetAt.stable {T n : Nat} {steps : Claim → List (DataMem × Loc → DataMem × Loc)}
    (h : RetAt rt H Rep Bl c i m0 st s) (ho : OtherStep T n steps c s s') {M' : DataMem} (hR : Rep M' s')
    (hk : Kept st.data.dmem M')
    (hrt : ∀ σ₀, RtAt rt σ₀ st.data.dmem → (∀ b ∈ H st.data.dmem, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ H M', b ∈ σ₁.live) ∧ X σ₀ σ₁) :
    RetAt rt H Rep Bl c i m0 ⟨{ st.data with dmem := M' }, st.pc⟩ s' :=
  ⟨h.1.stable hk hrt, by rw [otherStep_loc ho]; exact h.2.1, hR⟩

/-- `RetAt` is `SinkCodeSteps.done`'s conclusion. -/
theorem RetAt.done (h : RetAt rt H Rep Bl c i m0 st s) :
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Saved m0 st.data ∧ st.data.df = false ∧
      Bl c (i + 1) (s.2 c) ∧ ∃ σ', RtAt rt σ' st.data.dmem ∧ ∀ b ∈ H st.data.dmem, b ∈ σ'.live :=
  let ⟨⟨h1, h2, h3, h4, h5⟩, hb, _⟩ := h
  ⟨h1, h2, h3, h4, hb, h5⟩

end

end

/-! ## The call's entry -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {sink : Sink} {J : BitVec 64 → Prop}
  {H : DataMem → List (BitVec 64 × Nat)} {j : SinkJob} {f : Nat} {xs : List K} {m0 : MachineData}

/-- **The call's machine precondition survives a change of memory**: memory `M'` that keeps mapped memory
mapped and the call's rows, the runtime at `σ₁` with the job's heap live (`stable`'s runtime clause), owning
none of the call's stack, rows or job bytes it did not own, and the heap's new blocks off the stack and rows,
keeps `SinkCallAt` at `σ₁`. Another claim's step and the call's own writes are such changes. -/
theorem SinkCallAt.drift {σ₀ σ₁ : RtState} {m : MachineData} (hc : SinkCallAt rt S sink J H σ₀ f xs m)
    {M' : DataMem} (hk : Kept m.dmem M')
    (hsame : ∀ q, InRange (reg m .rdx) (8 * xs.length) q → M'.get? q = m.dmem.get? q)
    (hrt : RtAt rt σ₁ M') (hH : ∀ b ∈ H M', b ∈ σ₁.live)
    (hown : ∀ q, σ₁.own q → σ₀.own q ∨
      ¬ (scratchRet m S q ∨ InRange (reg m .rdx) (8 * xs.length) q ∨ JobByte J H m.dmem q))
    (hgain : ∀ b ∈ H M', b ∈ H m.dmem ∨
      ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m S q ∨ InRange (reg m .rdx) (8 * xs.length) q)) :
    SinkCallAt rt S sink J H σ₁ f xs { m with dmem := M' } := by
  obtain ⟨⟨hstk, -, -, hso, -, hgo⟩, hdi, hsi, hcx, hks, hdf, hal, hsJ, hJo, -, hoff, hrown, hrgot, hrJ,
    hrH, hHS⟩ := hc
  have hrow : ∀ i < 8 * xs.length, InRange (reg m .rdx) (8 * xs.length) (off (reg m .rdx) i) :=
    fun _ hi ↦ Runtime.inRange_add hi
  refine ⟨⟨⟨hstk.1, hstk.2.1, fun i hi ↦ hk _ (hstk.2.2 i hi)⟩, hrt.1, hrt.2.1,
      fun p hp ho ↦ (hown p ho).elim (hso p hp) fun h ↦ h (.inl hp), hrt.2.2, hgo⟩,
    hdi, hsi, hcx, ksAt_agree hks fun x hx ↦ hsame x hx, hdf, hal, hsJ,
    fun p hj ↦ ⟨fun ho ↦ (hown p ho).elim (hJo p hj).1 fun h ↦ h (.inr (.inr (.inl hj))), (hJo p hj).2⟩,
    hH, hoff, fun i hi ho ↦ (hown _ ho).elim (hrown i hi) fun h ↦ h (.inr (.inl (hrow i hi))), hrgot, hrJ,
    fun i hi b hb hin ↦ (hgain b hb).elim (fun hb0 ↦ hrH i hi b hb0 hin) fun h ↦ h _ hin (.inr (hrow i hi)),
    fun b hb p hp hs ↦ (hgain b hb).elim (fun hb0 ↦ hHS b hb0 p hp hs) fun h ↦ h p hp (.inl hs)⟩

/-- **The call at its entry**, from `m0`, its memory changed by other claims since: at the sink's entry with
`m0`'s registers, the call's machine precondition (`SinkCallAt`) and the runtime handing out only `Fresh`
memory (`RtFresh`), at some runtime state `σ₀`, which other claims' steps move. -/
def EntryAt (rt : Runtime) (S : Nat) (sink : Sink) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat))
    (j : SinkJob) (f : Nat) (xs : List K) (m0 : MachineData) (st : MachineState) : Prop :=
  ∃ d, st = ⟨{ m0 with dmem := d }, sink.entry⟩ ∧
    ∃ σ₀, SinkCallAt rt S sink J H σ₀ f xs { m0 with dmem := d } ∧ RtFresh j σ₀ d

/-- `SinkCodeSteps.start`'s machine part: the call's entry is `EntryAt`. -/
theorem entryAt_start {σ : RtState} (hc : SinkCallAt rt S sink J H σ f xs m0) (hf : RtFresh j σ m0.dmem) :
    EntryAt rt S sink J H j f xs m0 ⟨m0, sink.entry⟩ := by
  refine ⟨m0.dmem, by cases m0; rfl, σ, ?_, hf⟩
  cases m0
  exact hc

/-- **The entry survives another claim's step** (`SinkCodeSteps.stable`'s hypotheses on the memory and the
runtime). -/
theorem EntryAt.stable {st : MachineState} (h : EntryAt rt S sink J H j f xs m0 st) {M' : DataMem}
    (hk : Kept st.data.dmem M')
    (hsame : ∀ q, scratchRet m0 S q ∨ InRange (reg m0 .rdx) (8 * xs.length) q →
      M'.get? q = st.data.dmem.get? q)
    (hrt : ∀ σ₀, RtAt rt σ₀ st.data.dmem → (∀ b ∈ H st.data.dmem, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ H M', b ∈ σ₁.live) ∧
        (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m0 S q ∨
          InRange (reg m0 .rdx) (8 * xs.length) q ∨ JobByte J H st.data.dmem q)) ∧
        RtFresh j σ₁ M' ∧
        ∀ b ∈ H M', b ∈ H st.data.dmem ∨ ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m0 S q ∨
          InRange (reg m0 .rdx) (8 * xs.length) q)) :
    EntryAt rt S sink J H j f xs m0 ⟨{ st.data with dmem := M' }, st.pc⟩ := by
  obtain ⟨d, rfl, σ₀, hc, -⟩ := h
  obtain ⟨⟨-, hinv, hla, -, hgs, -⟩, -, -, -, -, -, -, -, -, hHl, -⟩ := id hc
  obtain ⟨σ₁, h1, h2, h3, h4, h5⟩ := hrt σ₀ ⟨hinv, hla, hgs⟩ hHl
  exact ⟨M', rfl, σ₁, SinkCallAt.drift (m := { m0 with dmem := d }) hc hk (fun q hq ↦ hsame q (.inr hq)) h1 h2
    h3 h5, h4⟩

end

/-! ## The Merkle sink: nothing left after the task is done -/

section
variable {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {Arena : BitVec 64 → Prop}
  {fa : DataMem → BitVec 64} {c : Claim} {t : Nat}

/-- **A claim's steps of a task it holds done are nothing on the model's whole state**: each lifted step
(`liftStep`) of `cstep … t` leaves a state whose claim `c` holds `t` done unchanged. -/
theorem runSteps_liftDone {s : DataMem × (Claim → MLoc)} (h : s.2 c t = some .done) :
    ∀ n, runSteps ((List.replicate n (cstep cx p base uptr N cut Arena fa c t)).map (liftStep c)) s = s
  | 0 => rfl
  | n + 1 => by
    have e : liftStep c (cstep cx p base uptr N cut Arena fa c t) s = s := by
      have hc := cstep_done (cx := cx) (p := p) (base := base) (uptr := uptr) (N := N) (cut := cut)
        (Arena := Arena) (fa := fa) (c := c) (s := (s.1, s.2 c)) h
      simp only [liftStep, hc]
      refine Prod.ext rfl (funext fun c' ↦ ?_)
      by_cases e : c' = c
      · subst e; simp
      · simp [e]
    rw [List.replicate_succ, List.map_cons, runSteps, e]
    exact runSteps_liftDone h n

/-- Every segment of the Merkle sink's block (`mSegs`) is a run of one task's steps. -/
theorem mSegs_replicate (first0 : Nat) (i b : Nat) :
    ∃ n, (mSegs (cstep cx p base uptr N cut Arena fa) first0 c i).getD b [] =
      List.replicate n (cstep cx p base uptr N cut Arena fa c (first0 + i)) := by
  simp only [mSegs, blockSegs]
  rcases b with _ | b
  · exact ⟨4, rfl⟩
  · simp only [List.getD_cons_succ]
    by_cases hb : b < 63
    · refine ⟨2, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hb),
        List.getElem?_replicate_of_lt hb]
      rfl
    · by_cases hb' : b = 63
      · subst hb'; exact ⟨1, rfl⟩
      · refine ⟨0, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
        rfl

/-- **After the call returned with its task done, a segment is nothing on the model.** -/
theorem mSeg_done (first0 : Nat) {i b : Nat} {s : DataMem × (Claim → MLoc)} (h : s.2 c (first0 + i) = some .done) :
    runSteps (((mSegs (cstep cx p base uptr N cut Arena fa) first0 c i).getD b []).map (liftStep c)) s = s := by
  obtain ⟨n, e⟩ := mSegs_replicate (cx := cx) (p := p) (base := base) (uptr := uptr) (N := N) (cut := cut)
    (Arena := Arena) (fa := fa) (c := c) first0 i b
  rw [e]
  exact runSteps_liftDone h n

end

/-! ## The Merkle sink: a call returned with its task done -/

section
variable [Kraken.Labels] {rt : Runtime} {H : DataMem → List (BitVec 64 × Nat)}
  {Rep : DataMem → DataMem × (Claim → MLoc) → Prop} {first0 : Nat} {c : Claim} {i : Nat} {m0 : MachineData}
  {st : MachineState} {s : DataMem × (Claim → MLoc)}

/-- **The call returned with its block's task done**: `RetAt` with the claim at the start of block `i + 1`
(`mBl`), and task `first0 + i` held done. Every later boundary of the call is this one. -/
def RetDone (rt : Runtime) (H : DataMem → List (BitVec 64 × Nat))
    (Rep : DataMem → DataMem × (Claim → MLoc) → Prop) (first0 : Nat) (c : Claim) (i : Nat) (m0 : MachineData)
    (st : MachineState) (s : DataMem × (Claim → MLoc)) : Prop :=
  RetAt rt H Rep (mBl first0) c i m0 st s ∧ s.2 c (first0 + i) = some .done

/-- `RetDone` survives another claim's step (`SinkCodeSteps.stable`). -/
theorem RetDone.stable {X : RtState → RtState → Prop} {T n : Nat}
    {steps : Claim → List (DataMem × MLoc → DataMem × MLoc)} {s' : DataMem × (Claim → MLoc)}
    (h : RetDone rt H Rep first0 c i m0 st s) (ho : OtherStep T n steps c s s') {M' : DataMem}
    (hR : Rep M' s') (hk : Kept st.data.dmem M')
    (hrt : ∀ σ₀, RtAt rt σ₀ st.data.dmem → (∀ b ∈ H st.data.dmem, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ H M', b ∈ σ₁.live) ∧ X σ₀ σ₁) :
    RetDone rt H Rep first0 c i m0 ⟨{ st.data with dmem := M' }, st.pc⟩ s' :=
  ⟨h.1.stable ho hR hk hrt, by rw [otherStep_loc ho]; exact h.2⟩

/-- **From `RetDone` every segment is nothing**: the machine stays where it is, at `RetDone` of the segment's
result, which is the model's state itself (`mSeg_done`). -/
theorem RetDone.seg {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {Arena : BitVec 64 → Prop} {fa : DataMem → BitVec 64} (h : RetDone rt H Rep first0 c i m0 st s) (b : Nat) :
    RetDone rt H Rep first0 c i m0 st
      (runSteps (((mSegs (cstep cx p base uptr N cut Arena fa) first0 c i).getD b []).map (liftStep c)) s) := by
  rw [mSeg_done first0 h.2]
  exact h

end

end

end ProverAsm.Commit.X64.Keep
