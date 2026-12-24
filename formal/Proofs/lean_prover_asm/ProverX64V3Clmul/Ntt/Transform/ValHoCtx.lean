module

public import ProverX64V3Clmul.Ntt.Transform.ValHoJob
public import ProverX64V3Clmul.Ntt.Transform.ValLinMap
public import ProverX64V3Clmul.Ntt.Transform.Run

/-!
# The hand-over's job's context at its dispatch's head (`c1231`)

`HandOver.HoJobAt`'s fields on the sink and the job's regions, for `Call.hoArgs`, from `transform`'s precondition
(`Pre`) and a call of its contract (`Call.Of`):

- `Pre.heapReads`: the heap reads only the sink's bytes and its blocks (`TransformPre`'s `HeapReads`);
- `Pre.win_off_J`: the window's words are none of the sink's bytes (`transformWrites`);
- `Call.ho_seq`: the sink's calls compose in a row, the window the caller's bytes (`SinkSeq.of_composes`);
- `Call.ho_nw`: the job's regions do not wrap;
- `Call.ho_rsJ`: the job's regions are none of the sink's bytes, for the sink's `call` slot off them (`hslot`, a
  clause of the held draft R1'(a) rev 3, a named hypothesis here).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs

@[expose] public section

section
variable [Host] {c : Call}

/-- **The job's heap reads only the sink's bytes and its blocks** (`TransformPre`). -/
theorem Pre.heapReads (h : Pre c) : HeapReads c.J c.H := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, hR, -⟩ := h.pre
  exact hR

/-- **The window's words are none of the sink's bytes**: `transform` writes them (`transformWrites`). -/
theorem Pre.win_off_J (h : Pre c) {p : BitVec 64} (hp : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) p) :
    ¬ c.J p := by
  obtain ⟨-, -, -, -, -, -, hW, -⟩ := h.pre
  exact hW p (wr_tw (.inr (.inl hp)))

/-- **The sink's calls compose in a row** for the hand-over's job, the window's words the caller's bytes. -/
theorem Call.ho_seq (h : Pre c) (hcomp : c.j.Composes c.J c.H)
    (hwF : ∀ p, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) p → ¬ c.j.Fresh p) :
    SinkSeq c.hoArgs.j c.hoArgs.J c.hoArgs.H (InRange c.hoArgs.w (8 * (c.hoArgs.held * c.hoArgs.numNtts))) :=
  SinkSeq.of_composes hcomp h.heapReads (fun _ hp ↦ h.win_off_J hp) hwF

/-- **The job's regions do not wrap**: the frame's (`StackOk`), the sink's `call` slot (`VtableSlotAt`), the
window's words (`WindowAt`). -/
theorem Call.ho_nw (h : Pre c) : ∀ r ∈ c.hoArgs.rs, NoWrap r.1 r.2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, hvt, -⟩ := h.pre
  intro r hr
  simp only [HandOver.HoArgs.rs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.frame_nw (o := 176) (n := 8) (by decide) (by decide)
  · exact h.frame_nw (o := 88) (n := 16) (by decide) (by decide)
  · exact h.frame_nw (o := 296) (n := 8) (by decide) (by decide)
  · exact h.frame_nw (o := 216) (n := 24) (by decide) (by decide)
  · exact h.frame_nw (o := 328) (n := 32) (by decide) (by decide)
  · exact h.frame_nw (o := 128) (n := 8) (by decide) (by decide)
  · exact h.frame_nw (o := 152) (n := 1) (by decide) (by decide)
  · have hn := hvt.2
    unfold NoWrap at hn ⊢
    show (c.a.sink.vtable + BitVec.ofNat 64 vtableCall).toNat + 8 ≤ 2 ^ 64
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show vtableCall < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · exact h.win_noWrap

/-- **The job's regions are none of the sink's bytes**: the frame's (`TransformPre`), the window's words
(`Pre.win_off_J`), the sink's `call` slot by `hslot` (the held draft R1'(a) rev 3's clause: the slot off `J`). -/
theorem Call.ho_rsJ (h : Pre c)
    (hslot : ∀ p, InRange (c.a.sink.vtable + BitVec.ofNat 64 vtableCall) 8 p → ¬ c.J p) :
    ∀ p, InRegions c.hoArgs.rs p → ¬ c.hoArgs.J p := by
  rintro p ⟨r, hr, hin⟩
  simp only [HandOver.HoArgs.rs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.frame_off_J (h.frame_sr (o := 176) (n := 8) (by decide) hin)
  · exact h.frame_off_J (h.frame_sr (o := 88) (n := 16) (by decide) hin)
  · exact h.frame_off_J (h.frame_sr (o := 296) (n := 8) (by decide) hin)
  · exact h.frame_off_J (h.frame_sr (o := 216) (n := 24) (by decide) hin)
  · exact h.frame_off_J (h.frame_sr (o := 328) (n := 32) (by decide) hin)
  · exact h.frame_off_J (h.frame_sr (o := 128) (n := 8) (by decide) hin)
  · exact h.frame_off_J (h.frame_sr (o := 152) (n := 1) (by decide) hin)
  · exact hslot p hin
  · exact h.win_off_J hin

/-- **A safe byte meets `HoJobAt.rsOff`**: none of the dispatch's writes (the call's stack or a shared byte) and
off the kit's lowest `24` frame bytes (the call's stack). -/
theorem Call.ArgSafe.rsOff {q : BitVec 64} (hs : c.ArgSafe q) (hS : fsz + 8 ≤ c.S) {w0 : Nat} {bs : List Nat}
    {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hd : c.DoneAt bs σc lines d)
    (hI : ProverX64V3Clmul.DispKit.HeadInv hoK (c.kctx w0) σc lines d) :
    ¬ ProverX64V3Clmul.DispKit.DispW hoK (c.kctx w0) d q ∧ ¬ InRange (c.kctx w0).base 24 q := by
  have nstk := hs.notStk hS (K := hoK) rfl w0
  refine ⟨fun hw ↦ ?_, fun hin ↦ nstk (hI.fr.frame_stk (by unfold InRange at hin ⊢; show _ < 640; omega))⟩
  rcases HandOver.dispW_stk hI hw with h' | h'
  · exact nstk h'
  · exact hs.notShared hd w0 h'

/-- The sink's `call` slot's address: the word at `vtableCall` in the sink's vtable. -/
abbrev Call.slotA (c : Call) : BitVec 64 := c.a.sink.vtable + BitVec.ofNat 64 vtableCall

/-- **The slot's facts of the held draft R1'(a) rev 4** (`docs/ai/prover-fv/drafts/sink-r1prime.diff`: the sink's
`call` slot among `TransformPre`'s regions), the ones the proof uses: the slot and `IN_TASK`'s byte as `Regions`
(a sublist of rev 4's list: the slot is its second entry, `IN_TASK`'s byte is in `inlineDispatchRegions`), the slot
apart from the workers' scratches (rev 4's `ScratchPre`) and from the bytes a dispatch reads (rev 4's
`SharedApart`). A named hypothesis until rev 4 is approved. -/
structure Call.SlotR4 (c : Call) : Prop where
  regions : Regions c.σ c.m0 c.S [(c.slotA, 8), (c.itA, 1)]
  scratch : ScratchPre c.T c.sc [(c.slotA, 8)]
  shared : ∀ q, DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q → ¬ InRange c.slotA 8 q

/-- **The slot's bytes are safe** (`Call.ArgSafe`) under rev 4's facts: mapped by `TransformPre`'s `VtableSlotAt`,
the rest by `Call.SlotR4`. -/
theorem Call.SlotR4.argSafe (h : Pre c) (hs : c.SlotR4) {q : BitVec 64} (hq : InRange c.slotA 8 q) :
    c.ArgSafe q := by
  obtain ⟨-, -, hRt, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, hvt, -⟩ := h.pre
  have hr := hs.regions.1 _ List.mem_cons_self
  have hI := (hs.regions.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
  have hap := (List.pairwise_cons.mp hs.regions.2).1 _ List.mem_cons_self
  obtain ⟨i, hi, rfl⟩ := inRange_off hq
  refine ⟨hr.2.1 i hi, hvt.1.1 i hi, fun hsc ↦ hs.scratch _ hsc ⟨_, List.mem_cons_self, hq⟩,
    fun hd ↦ hs.shared _ hd hq, fun hst ↦ not_both_of_apart hr.1.2 hr.1.1 ?_ hq hst, fun he ↦ ?_⟩
  · have := hRt.1.2.1
    have := hRt.1.1
    have := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf c.m0) (n := c.S) hRt.1.1
    unfold NoWrap
    omega
  · refine not_both_of_apart hap hr.1.1 hI.1 hq ?_
    rw [he]
    unfold InRange
    simp

/-- **Conditional negative test** of rev 4: a state of the OLD text (`Pre c`) whose slot's first byte is `IN_TASK`
has a slot that is not safe, and rev 4's facts exclude it. CONDITIONAL until `Pre c` and the overlap are jointly
witnessed: no clause of the old text relates the slot to `IN_TASK`; `IN_TASK`'s byte is `0` (`InlineDispatchPre`)
and the slot's word holds the sink's entry, so a joint witness needs an entry whose low byte is `0`. -/
theorem Call.slot_inTask_not_argSafe (_h : Pre c) (hov : c.slotA = c.itA) : ¬ c.ArgSafe c.slotA ∧ ¬ c.SlotR4 := by
  refine ⟨fun hs ↦ hs.it hov, fun hs ↦ ?_⟩
  have hr := (hs.regions.1 _ List.mem_cons_self).1
  have hI := (hs.regions.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
  have hap := (List.pairwise_cons.mp hs.regions.2).1 _ List.mem_cons_self
  refine not_both_of_apart hap hr.1 hI.1 (q := c.slotA) (by unfold InRange; simp) ?_
  rw [hov]
  unfold InRange
  simp

/-- **The job's regions but the environment's word meet `HoJobAt.rsOff`** at the hand-over's head: the captures in
`transform`'s frame (the kit's `96` to `368`, `HandOver.frame_rsOff`), the window's words (safe), and the sink's
`call` slot by rev 4's facts (`Call.SlotR4.argSafe`, a named hypothesis: the held draft R1'(a) rev 4). -/
theorem Call.ho_rsOff (h : Pre c) (hS : fsz + 8 ≤ c.S) {w0 : Nat} {bs : List Nat} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hd : c.DoneAt bs σc lines d)
    (hI : ProverX64V3Clmul.DispKit.HeadInv hoK (c.kctx w0) σc lines d) (hs4 : c.SlotR4) :
    ∀ q, InRegions c.hoArgs.rs.tail q →
      ¬ ProverX64V3Clmul.DispKit.DispW hoK (c.kctx w0) d q ∧ ¬ InRange (c.kctx w0).base 24 q := by
  have fr : ∀ {o n : Nat}, 88 ≤ o → o + n ≤ 360 → (o < 104 → o + n ≤ 104) → (104 ≤ o → 128 ≤ o) →
      ∀ {q}, InRange (c.tpB + BitVec.ofNat 64 o) n q →
        ¬ ProverX64V3Clmul.DispKit.DispW hoK (c.kctx w0) d q ∧ ¬ InRange (c.kctx w0).base 24 q := by
    intro o n h1 h2 h3 h4 q hq
    obtain ⟨o', h5, h6, rfl⟩ := h.frameByte (by omega) hq
    rw [← kbase_off (fun _ ↦ c.tpB) o']
    exact HandOver.frame_rsOff hI (by omega) (by omega) (by omega)
  rintro q ⟨r, hr, hin⟩
  simp only [HandOver.HoArgs.rs, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fr (o := 88) (n := 16) (by decide) (by decide) (by decide) (by decide) hin
  · exact fr (o := 296) (n := 8) (by decide) (by decide) (by decide) (by decide) hin
  · exact fr (o := 216) (n := 24) (by decide) (by decide) (by decide) (by decide) hin
  · exact fr (o := 328) (n := 32) (by decide) (by decide) (by decide) (by decide) hin
  · exact fr (o := 128) (n := 8) (by decide) (by decide) (by decide) (by decide) hin
  · exact fr (o := 152) (n := 1) (by decide) (by decide) (by decide) (by decide) hin
  · exact (hs4.argSafe h hin).rsOff hS hd hI
  · exact (h.argSafe (.inl hin)).rsOff hS hd hI

omit [Host] in
/-- **The job's environment is the site's** (`hoK.e`, the kit's `184`), the kit's frame at the cut's ghosts
(`kbase g`) and region `0` at `transform`'s frame. -/
theorem Call.ho_envEq [Kraken.Labels] {kc : ProverX64V3Clmul.DispKit.DispCtx} {g : Nat → BitVec 64}
    (hb : kc.base = kbase g) (h17 : g 17 = c.tpB) : c.hoArgs.env = hoK.e kc := by
  have e : kbase g = kbase (fun _ ↦ c.tpB) := by unfold kbase; rw [h17]
  show c.tpB + BitVec.ofNat 64 176 = kc.base + BitVec.ofNat 64 184
  rw [hb, e]
  exact (kbase_off (fun _ ↦ c.tpB) 176).symm

end

end

end ProverX64V3Clmul.Ntt.Transform
