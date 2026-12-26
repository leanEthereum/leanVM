module

public import ProverX64V3Clmul.Mle.FillTab.Head
public import ProverX64V3Clmul.Mle.FillTab.There

/-!
# `fill_eq_table`'s run between its entry and its return (x86-64)

From the entry `m0` (`FillTabPre`) to a later state `m`, the runtime at `σc` and the workers'
scratches holding `linesc`, the run keeps `Mid`:

- its effect a `Frame` from `m0` that writes the stack, `out`, the dispatch's bytes (`Disp.W`) and
  the bytes the runtime owned or that were unmapped at `m0` (`Born`: what `low` and `high` are made
  of), and gives the runtime the dispatch's bytes and `Born`;
- the live blocks of `m0` of at least one byte live, but the scratches' lines;
- the scratches' lines in the memory the runtime could change at `m0` (`RtMem`);
- the dispatch's shared memory (`DispAt`), its workers' array as at `m0`;
- the frame's saved words (`Saves`);
- the hole's unmapped bytes unmapped (`HoleKept`).

`Mid.post` turns it into `FillTabPost` at the return (`Frame.drop_born`). `Mid.writes` carries it
across the function's own writes, `Mid.call` across a runtime call's `RtPostFree`. The C library may
unmap its own pages and what it is given, so a byte stays mapped where it is mapped, not the
runtime's and not shared at `m0` (`Mid.kept_at`, `Mid.kept_atW`).
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym.Cfg (RtPostFree)
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.KeccakGkr (Frame Frame.trans Frame.mono scratch_iff inRange_num)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add toNat_sub_of eq_add_of_inRange)

@[expose] public section

variable [Kraken.Labels]

/-- The bytes the runtime owned or that were unmapped at `m0`: the blocks handed out later are
made of them. -/
def Born (σ : RtState) (m0 : MachineData) (q : BitVec 64) : Prop :=
  σ.own q ∨ (m0.dmem.get? q).isNone

/-- What the run may write: the stack, `out`, the dispatch's bytes and `Born`. -/
def Wf (S : Nat) (σ : RtState) (X : Disp) (lines : Nat → BitVec 64 × Nat) (r : List E)
    (m0 : MachineData) (q : BitVec 64) : Prop :=
  scratch m0 S q ∨ InRange (reg m0 .rdx) (24 * 2 ^ r.length) q ∨ X.W lines m0.dmem q ∨ Born σ m0 q

/-- What the run gives the runtime: the scratches' lines and `Born`, the memory the runtime could
change at `m0` (`RtMem`, `gf_iff`). -/
def Gf (σ : RtState) (X : Disp) (lines : Nat → BitVec 64 × Nat) (m0 : MachineData)
    (q : BitVec 64) : Prop :=
  (∃ i < X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) ∨ Born σ m0 q

/-- **The run's state at `m`** from the entry `m0`, the runtime at `σc`, the scratches `linesc`. -/
structure Mid (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp) (lines : Nat → BitVec 64 × Nat)
    (r : List E) (m0 : MachineData) (σc : RtState) (linesc : Nat → BitVec 64 × Nat)
    (m : MachineData) : Prop where
  frame : Frame rt σ σc (Wf S σ X lines r m0) (Gf σ X lines m0) m0 m
  live : ∀ b ∈ σ.live, 0 < b.2 → (∀ i < X.T, b ≠ lineBlock (lines i)) → b ∈ σc.live
  newLines : ∀ i < X.T, ∀ q, InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 q →
    Gf σ X lines m0 q
  disp : DispAt X σc linesc m.dmem
  since : 2 ≤ X.T → CallSince X.T X.p X.wp [] σ lines m0.dmem σc linesc m.dmem
  saves : Saves m0 m.dmem
  hole : HoleKept m0 m

omit [Kraken.Labels] in
theorem gf_iff {σ : RtState} {X : Disp} {lines : Nat → BitVec 64 × Nat} {m0 : MachineData}
    {q : BitVec 64} : Gf σ X lines m0 q ↔ RtMem σ X.T lines m0.dmem q := by
  unfold Gf Born RtMem
  constructor
  · rintro (h | h | h)
    · exact .inr (.inr h)
    · exact .inl h
    · exact .inr (.inl h)
  · rintro (h | h | h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact .inl h

end

/-! ## The frame's bookkeeping -/

public section

variable [Kraken.Labels] {rt : Runtime} {σ σc σc' : RtState} {W G : BitVec 64 → Prop}
  {m m' m0 : MachineData}

/-- **`Born` drops out**: writes to and gifts of bytes the runtime owned or that were unmapped at
the start are already in a `Frame`. -/
theorem Frame.drop_born
    (h : Frame rt σ σc (fun q ↦ W q ∨ Born σ m0 q) (fun q ↦ G q ∨ Born σ m0 q) m0 m) :
    Frame rt σ σc W G m0 m := by
  obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := h
  refine ⟨hk.shrink fun q h' ↦ ?_, hinv, hla, fun q hq ↦ hs q fun h' ↦ hq ?_, fun q hq ↦ ?_, hgs⟩
  · rcases h' with h' | h' | h' | h'
    · exact .inl (.inl h')
    · exact .inl (.inr h')
    · exact .inl (.inl h')
    · exact .inr fun hm ↦ absurd h' (KeccakGkr.not_isNone_of_isSome hm)
  · rcases h' with h' | (h' | h' | h') | (h' | h' | h') | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inl h'
    · exact .inr (.inr (.inr h'))
    · exact .inr (.inr (.inl h'))
    · exact .inl h'
    · exact .inr (.inr (.inr h'))
    · exact .inr (.inr (.inr h'))
  · rcases ho q hq with h' | h' | h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr h')
    · exact .inl h'
    · exact .inr (.inl h')

/-- A byte mapped at the start, not the runtime's and not given to it, is not the runtime's
later. -/
theorem Frame.not_own (h : Frame rt σ σc W G m0 m) {q : BitVec 64} (hm : (m0.dmem.get? q).isSome)
    (ho : ¬ σ.own q) (hg : ¬ G q) : ¬ σc.own q := fun hq ↦ by
  rcases h.2.2.2.2.1 q hq with h' | h' | h'
  · exact ho h'
  · exact KeccakGkr.not_isNone_of_isSome hm h'
  · exact hg h'

end

/-! ## The entry's facts in `Mid`'s terms -/

public section

variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {r : List E} {m0 : MachineData}

/-- The dispatch's shared bytes, at `m0`, are none of the stack's. -/
theorem FillTabPre.not_shared_of_scratch (hpre : FillTabPre rt S Sc σ X lines r m0) {q : BitVec 64}
    (hq : scratch m0 S q) : ¬ X.Shared lines m0.dmem q :=
  hpre.stack q (by unfold scratch at hq; unfold scratchRet InRange at *; omega)

/-- A byte of the stack: mapped, not the runtime's, not shared, off the GOT. -/
theorem FillTabPre.stack_byte (hpre : FillTabPre rt S Sc σ X lines r m0) {q : BitVec 64}
    (hq : scratchRet m0 S q) : (m0.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ X.Shared lines m0.dmem q ∧
      GotApart q 1 := by
  obtain ⟨⟨-, -, hmap⟩, -, -, hown, -, hgoff⟩ := hpre.rt
  refine ⟨?_, hown q hq, hpre.stack q hq, fun l hl i hi hin ↦ ?_⟩
  · have := hmap _ hq
    unfold scratchRet InRange at hq
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  · exact hgoff l hl i hi (by rw [eq_of_inRange_one hin]; exact hq)

/-- The scratches' lines at `m0`, among the bytes the runtime may change, are shared. -/
theorem rtMem_of_shared_lines {q : BitVec 64}
    (h : ∃ i < X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) {d : DataMem} :
    X.Shared lines d q :=
  .inl (.inr (.inr h))

/-- **A byte off the runtime's state at `m0`** (mapped, not owned, not shared) is in no scratch's
lines at `m`. -/
theorem Mid.not_line {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {m : MachineData}
    (h : Mid rt S σ X lines r m0 σc linesc m) {q : BitVec 64} (hm : (m0.dmem.get? q).isSome)
    (ho : ¬ σ.own q) (hs : ¬ X.Shared lines m0.dmem q) :
    ¬ ∃ i < X.T, InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 q := by
  rintro ⟨i, hi, hin⟩
  rcases h.newLines i hi q hin with h' | h' | h'
  · exact hs (.inl (.inr (.inr h')))
  · exact ho h'
  · exact KeccakGkr.not_isNone_of_isSome hm h'

/-- **A byte off the runtime's state at `m0`** (mapped, not owned, not written by the dispatch) stays
mapped: the runtime may unmap only its own and the scratches' old lines. -/
theorem Mid.kept_atW {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {m : MachineData}
    (h : Mid rt S σ X lines r m0 σc linesc m) {q : BitVec 64} (hm : (m0.dmem.get? q).isSome)
    (ho : ¬ σ.own q) (hs : ¬ X.W lines m0.dmem q) : (m.dmem.get? q).isSome :=
  KeccakGkr.Frame.kept_at h.frame hm ho fun hg ↦ hg.elim (fun hl ↦ hs (.inr (.inr hl))) fun hb ↦
    hb.elim ho (KeccakGkr.not_isNone_of_isSome hm)

/-- `Mid.kept_atW` for a byte not shared at `m0`. -/
theorem Mid.kept_at {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {m : MachineData}
    (h : Mid rt S σ X lines r m0 σc linesc m) {q : BitVec 64} (hm : (m0.dmem.get? q).isSome)
    (ho : ¬ σ.own q) (hs : ¬ X.Shared lines m0.dmem q) : (m.dmem.get? q).isSome :=
  h.kept_atW hm ho fun hw ↦ hs (.inl hw)

/-- A byte unmapped at `m` is one that the runtime could change at `m0`. -/
theorem Mid.gf_of_none {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {m : MachineData}
    (h : Mid rt S σ X lines r m0 σc linesc m) {q : BitVec 64} (hn : (m.dmem.get? q).isNone) :
    Gf σ X lines m0 q := by
  rcases KeccakGkr.Frame.none_at h.frame hn with (h' | h') | h'
  · exact .inr (.inl h')
  · exact h'
  · exact .inr (.inr h')

/-- Before the scratches' lines change, a byte unmapped at `m` was the runtime's or unmapped at `m0`:
the lines are mapped. -/
theorem Mid.born_of_none {σc : RtState} {m : MachineData} (h : Mid rt S σ X lines r m0 σc lines m)
    {q : BitVec 64} (hn : (m.dmem.get? q).isNone) : Born σ m0 q :=
  (h.gf_of_none hn).resolve_left fun hl ↦
    KeccakGkr.not_isNone_of_isSome (h.disp.mapped q (.inl (.inr (.inr hl)))) hn

/-- The workers' entries at `m`, in terms of `m0`'s. -/
theorem Mid.started {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {m : MachineData}
    (h : Mid rt S σ X lines r m0 σc linesc m) (hT : 2 ≤ X.T) : X.Started m0.dmem m.dmem :=
  .of_since (h.since hT) ((h.since hT).threads.2.symm.trans h.disp.thr)

/-- `CallSince` at the end of a run with a `Frame` from `m0`, to another runtime state and other lines at the same memory. -/
theorem since_next {σ1 σ2 : RtState} {l1 l2 : Nat → BitVec 64 × Nat} {d : DataMem} {W : BitVec 64 → Prop} {m : MachineData}
    (L : CallSince X.T X.p X.wp [] σ lines m0.dmem σ1 l1 d) (hf : Frame rt σ σ2 W (Gf σ X lines m0) m0 m)
    (hl : ∀ i < X.T, ∀ q, InRange (lineBlock (l2 i)).1 (lineBlock (l2 i)).2 q → Gf σ X lines m0 q) :
    CallSince X.T X.p X.wp [] σ lines m0.dmem σ2 l2 d :=
  L.at_end (fun q hq ↦ .inl ((hf.2.2.2.2.1 q hq).elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inl h)) gf_iff.mp))
    (fun i hi q hq ↦ .inl (gf_iff.mp (hl i hi q hq))) hf.2.2.2.2.2.2

/-- **Shared at `m`, shared at `m0`**: but for the scratches' new lines. -/
theorem Mid.shared {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {m : MachineData}
    (h : Mid rt S σ X lines r m0 σc linesc m) {q : BitVec 64} (hq : X.Shared linesc m.dmem q) :
    X.Shared lines m0.dmem q ∨ ∃ i < X.T, InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 q := by
  rcases Disp.shared_since h.started hq with (h1 | h1 | h1) | h1
  · exact .inl (.inl (.inl h1))
  · exact .inl (.inl (.inr (.inl h1)))
  · exact .inr h1
  · exact .inl (.inr h1)

/-- A byte off the runtime's state at `m0` (mapped, not owned, not shared there) is not shared at
`m`. -/
theorem Mid.not_shared {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {m : MachineData}
    (h : Mid rt S σ X lines r m0 σc linesc m) {q : BitVec 64} (hm : (m0.dmem.get? q).isSome)
    (ho : ¬ σ.own q) (hs : ¬ X.Shared lines m0.dmem q) : ¬ X.Shared linesc m.dmem q := fun hq ↦
  (h.shared hq).elim hs (h.not_line hm ho hs)

/-- A byte off the runtime's state at `m0` is not the runtime's at `m`. -/
theorem Mid.not_own {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {m : MachineData}
    (h : Mid rt S σ X lines r m0 σc linesc m) {q : BitVec 64} (hm : (m0.dmem.get? q).isSome)
    (ho : ¬ σ.own q) (hs : ¬ X.Shared lines m0.dmem q) : ¬ σc.own q :=
  Frame.not_own h.frame hm ho fun hg ↦ hg.elim (fun hw ↦ hs (.inl (.inr (.inr hw)))) fun hb ↦ hb.elim ho
    (KeccakGkr.not_isNone_of_isSome hm)

/-- `Mid.not_line` from a byte the dispatch does not write at `m0` (`X.W`): only a written byte is a line. -/
theorem Mid.not_lineW {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {m : MachineData}
    (h : Mid rt S σ X lines r m0 σc linesc m) {q : BitVec 64} (hm : (m0.dmem.get? q).isSome)
    (ho : ¬ σ.own q) (hs : ¬ X.W lines m0.dmem q) :
    ¬ ∃ i < X.T, InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 q := by
  rintro ⟨i, hi, hin⟩
  rcases h.newLines i hi q hin with h' | h' | h'
  · exact hs (.inr (.inr h'))
  · exact ho h'
  · exact KeccakGkr.not_isNone_of_isSome hm h'

/-- **Not written at `m0`, not written at `m`**, for a byte off the runtime's state at `m0`. -/
theorem Mid.not_W {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {m : MachineData}
    (h : Mid rt S σ X lines r m0 σc linesc m) {q : BitVec 64} (hm : (m0.dmem.get? q).isSome)
    (ho : ¬ σ.own q) (hs : ¬ X.W lines m0.dmem q) : ¬ X.W linesc m.dmem q := fun hq ↦ by
  rcases Disp.W_since h.started hq with h1 | h1 | h1
  · exact hs (.inl h1)
  · exact hs (.inr (.inl h1))
  · exact h.not_lineW hm ho hs h1

/-- `Mid.not_own` from a byte the dispatch does not write at `m0` (`X.W`). -/
theorem Mid.not_ownW {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {m : MachineData}
    (h : Mid rt S σ X lines r m0 σc linesc m) {q : BitVec 64} (hm : (m0.dmem.get? q).isSome)
    (ho : ¬ σ.own q) (hs : ¬ X.W lines m0.dmem q) : ¬ σc.own q :=
  Frame.not_own h.frame hm ho fun hg ↦ hg.elim (fun hw ↦ hs (.inr (.inr hw))) fun hb ↦ hb.elim ho
    (KeccakGkr.not_isNone_of_isSome hm)

end

/-! ## Across the function's own writes -/

public section

variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {r : List E} {m0 : MachineData} {σc : RtState}
  {linesc : Nat → BitVec 64 × Nat} {m m' : MachineData}

/-- **A byte the run does not write** keeps its value from `m0`. -/
theorem Mid.keep (h : Mid rt S σ X lines r m0 σc linesc m) {q : BitVec 64}
    (hm : (m0.dmem.get? q).isSome) (ho : ¬ σ.own q) (hw : ¬ Wf S σ X lines r m0 q) :
    m.dmem.get? q = m0.dmem.get? q :=
  KeccakGkr.Frame.get_eq h.frame ho hw (fun hg ↦ hg.elim (fun hl ↦ hw (.inr (.inr (.inl (.inr (.inr hl))))))
    fun hb ↦ hw (.inr (.inr (.inr hb)))) hm

/-- **The pool ready for a dispatch at a later state of the run.** -/
theorem Mid.there (h : Mid rt S σ X lines r m0 σc linesc m) (hpre : FillTabPre rt S Sc σ X lines r m0) (hT : 2 ≤ X.T) : X.There σc linesc m.dmem := by
  have h0 := hpre.there hT
  refine h0.next (h0.entryOk hpre.rt hpre.disp hpre.stack (hpre.disp.vtOk hpre.stack)) hT (h.since hT) h.disp h.live fun q hq ↦ ?_
  have hs : X.Shared lines m0.dmem q := Disp.shared_of_ro hT hq
  refine h.keep (hpre.disp.mapped q hs) (hpre.disp.own q hs).1 fun hw ↦ ?_
  rcases hw with hw | hw | hw | hw
  · exact hpre.stack q (by unfold scratch InRange at hw; unfold scratchRet InRange; omega) hs
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hw
    exact (hpre.out.2.2.2.2 j hj).2 hs
  · exact h0.ro_not_W hpre.disp hT hq hw
  · exact hw.elim (hpre.disp.own q hs).1 (KeccakGkr.not_isNone_of_isSome (hpre.disp.mapped q hs))

/-- An area's byte is mapped, not the runtime's and not shared at `m0`. -/
theorem Area.off {a : BitVec 64} {n : Nat} (ha : Area S σ X lines m0 a n) {i : Nat} (hi : i < n) :
    (m0.dmem.get? (a + BitVec.ofNat 64 i)).isSome ∧ ¬ σ.own (a + BitVec.ofNat 64 i) ∧
      ¬ X.Shared lines m0.dmem (a + BitVec.ofNat 64 i) :=
  ⟨ha.1 i hi, (ha.2.2.2.2 i hi).1, (ha.2.2.2.2 i hi).2⟩

/-- A read-only area's byte is mapped, not the runtime's and not written by the dispatch at `m0`. -/
theorem AreaRo.off {a : BitVec 64} {n : Nat} (ha : AreaRo S σ X lines m0 a n) {i : Nat} (hi : i < n) :
    (m0.dmem.get? (a + BitVec.ofNat 64 i)).isSome ∧ ¬ σ.own (a + BitVec.ofNat 64 i) ∧
      ¬ X.W lines m0.dmem (a + BitVec.ofNat 64 i) :=
  ⟨ha.1 i hi, (ha.2.2.2.2 i hi).1, (ha.2.2.2.2 i hi).2⟩

omit [Kraken.Labels] in
/-- **A block made of `Born` bytes is apart** from a run of bytes mapped and not the runtime's at
`m0`. -/
theorem born_apart {a b : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n') (hnw : NoWrap a n)
    (ha : ∀ i < n, Born σ m0 (a + BitVec.ofNat 64 i))
    (hb : ∀ j < n', (m0.dmem.get? (b + BitVec.ofNat 64 j)).isSome ∧ ¬ σ.own (b + BitVec.ofNat 64 j)) :
    Apart a n b n' :=
  EqTabSer.apart_of_out hn hn' hnw fun j hj hin ↦ by
    obtain ⟨i, hi, he⟩ := eq_add_of_inRange hin
    rcases ha i hi with h | h
    · exact (hb j hj).2 (he ▸ h)
    · exact KeccakGkr.not_isNone_of_isSome (hb j hj).1 (he ▸ h)

/-- A `Born` byte is none of `m0`'s scratches' lines. -/
theorem FillTabPre.born_not_line (hpre : FillTabPre rt S Sc σ X lines r m0) {q : BitVec 64}
    (hb : Born σ m0 q) : ¬ ∃ i < X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q :=
  fun hl ↦ hb.elim (hpre.disp.own q (.inl (.inr (.inr hl)))).1
    (KeccakGkr.not_isNone_of_isSome (hpre.disp.mapped q (.inl (.inr (.inr hl)))))

/-- **A byte of a block made of `Born` bytes**, off the scratches' lines at `m`, is not shared
there. -/
theorem Mid.born_not_shared (h : Mid rt S σ X lines r m0 σc linesc m)
    (hpre : FillTabPre rt S Sc σ X lines r m0) {q : BitVec 64} (hb : Born σ m0 q)
    (hl : ¬ ∃ i < X.T, InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 q) :
    ¬ X.Shared linesc m.dmem q := fun hq ↦
  (h.shared hq).elim (fun hs ↦ hb.elim (hpre.disp.own q hs).1
    (KeccakGkr.not_isNone_of_isSome (hpre.disp.mapped q hs))) hl

/-- **A live block of `m0` is none of the scratches' lines at `m`**, of at least one byte and none
of `m0`'s lines. -/
theorem Mid.live_ne_line (h : Mid rt S σ X lines r m0 σc linesc m)
    (hpre : FillTabPre rt S Sc σ X lines r m0) {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    (hpos : 0 < b.2) (hne : ∀ i < X.T, b ≠ lineBlock (lines i)) :
    ∀ i < X.T, b ≠ lineBlock (linesc i) := by
  intro i hi he
  obtain ⟨hown, hdis, hmap⟩ := hpre.rt.2.2.1
  have hin : InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 b.1 := by
    rw [← he]; unfold InRange; simp only [BitVec.sub_self, BitVec.toNat_zero]; exact hpos
  have h0 : b.1 + BitVec.ofNat 64 0 = b.1 := BitVec.add_zero _
  rcases h.newLines i hi _ hin with ⟨j, hj, hl⟩ | ho | hn
  · -- `b.1` is in line `j` of `m0`: a live block apart from `b`.
    have hlj : 0 < (lineBlock (lines j)).2 := by unfold InRange at hl; omega
    have hlive : lineBlock (lines j) ∈ σ.live :=
      (hpre.disp.tls j hj).2.1 (by unfold lineBlock lineBytes at hlj; simp at hlj; omega)
    have hap := @List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ Or.symm h⟩ hdis _ hb _ hlive (hne j hj)
    have hnw := (hmap b hb).2.1
    unfold InRange at hl
    unfold NoWrap at hnw
    have := (hmap _ hlive).2.1
    unfold NoWrap at this
    rw [BitVec.toNat_sub] at hl
    omega
  · exact hown b hb 0 hpos (by rw [h0]; exact ho)
  · exact KeccakGkr.not_isNone_of_isSome (by have := (hmap b hb).1 0 hpos; rwa [h0] at this) hn

/-- The frame's region is mapped at `m`. -/
theorem Mid.fb_mapped (h : Mid rt S σ X lines r m0 σc linesc m)
    (hpre : FillTabPre rt S Sc σ X lines r m0) : Mapped m.dmem (fb m0) 248 := fun i hi ↦
  have hb := hpre.stack_byte (hpre.fb_scratch (inRange_add (by decide) hi))
  h.kept_at hb.1 hb.2.1 hb.2.2.1

omit [Kraken.Labels] in
/-- `Saves` survives memory that agrees on the pushed words and the return address. -/
theorem Saves.of_agree {d d' : DataMem} (h : Saves m0 d)
    (hag : ∀ q, InRange (fb m0 + BitVec.ofNat 64 192) 56 q → d'.get? q = d.get? q) :
    Saves m0 d' := by
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ (h.push j hj).of_agree fun i hi ↦ ?_⟩
  · rw [← h.ret j hj]
    refine hag _ ?_
    have e : rspOf m0 + BitVec.ofNat 64 j = fb m0 + BitVec.ofNat 64 192 + BitVec.ofNat 64 (48 + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 192 + (48 + j) = 240 + j by omega,
        BitVec.ofNat_add, ← BitVec.add_assoc]
      unfold fb stackBelow levelBytes
      rw [BitVec.sub_add_cancel]
    rw [e]
    exact inRange_add (by decide) (by omega)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine hag _ ?_
    rw [show 192 + 8 * j + i = 192 + (8 * j + i) by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact inRange_add (by decide) (by omega)

/-- **`Mid` across the function's own writes** `A`: mapped bytes the run may write, not the runtime's
now, off its GOT and not shared, and none of the saved words. -/
theorem Mid.writes (h : Mid rt S σ X lines r m0 σc linesc m) (hk : Kept m.dmem m'.dmem)
    {A : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem A) (hAm : ∀ q, A q → (m.dmem.get? q).isSome)
    (hA : ∀ q, A q → Wf S σ X lines r m0 q ∧ ¬ σc.own q ∧ GotApart q 1 ∧ ¬ X.Shared linesc m.dmem q ∧
      ¬ InRange (fb m0 + BitVec.ofNat 64 192) 56 q) :
    Mid rt S σ X lines r m0 σc linesc m' := by
  have hrt : RtAt rt σc m.dmem := h.frame.rtAt
  have hf : Frame rt σc σc A (fun _ ↦ False) m m' :=
    ⟨Kept.off hk, rt.inv_frame σc _ _ hrt.1 fun q hq ↦ hs q fun hA' ↦ (hA q hA').2.1 hq,
      LiveApart.of_kept hrt.2.1 hk, fun q hq ↦ hs q fun h' ↦ hq (.inr (.inl h')), fun q hq ↦ .inl hq,
      GotSlots.of_sameOutside hrt.2.2 hs fun l hl i hi hq ↦
        (hA _ hq).2.2.1 l hl i hi (inRange_self _), rfl, rfl⟩
  have harr : ∀ q, ¬ A q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦ hs q hq
  refine ⟨(h.frame.trans hf).mono (fun q hq ↦ hq.elim id fun hA' ↦ (hA q hA').1) fun q hq ↦
      hq.elim id False.elim, h.live, h.newLines,
    h.disp.of_kept hk fun q hq ↦ harr q fun hA' ↦ (hA q hA').2.2.2.1 hq,
    fun hT ↦ (h.since hT).trans (h.disp.since_write hT hk fun q hq ↦ harr q fun hA' ↦ (hA q hA').2.2.2.1 hq),
    h.saves.of_agree fun q hq ↦ harr q fun hA' ↦ (hA q hA').2.2.2.2 hq,
    h.hole.trans (HoleKept.of_sameOutside hs hAm)⟩

/-- **`Mid` at the start**: memory changed only in the frame's `240` bytes below the entry's RSP,
the saved words in place. -/
theorem Mid.start (hpre : FillTabPre rt S Sc σ X lines r m0) (hk : Kept m0.dmem m.dmem)
    (hs : SameOutside m0.dmem m.dmem (InRange (fb m0) 240)) (hsv : Saves m0 m.dmem) :
    Mid rt S σ X lines r m0 σ lines m := by
  obtain ⟨hS, -, hR, hR8, hfb, hsb⟩ := hpre.geo
  unfold levelBytes at hS
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hfr : ∀ q, InRange (fb m0) 240 q → scratch m0 S q := fun q hq ↦ by
    rw [inRange_num hfb (by omega)] at hq
    rw [scratch_iff (by omega)]
    omega
  have hfr' : ∀ q, InRange (fb m0) 240 q → scratchRet m0 S q := fun q hq ↦ by
    have := hfr q hq
    unfold scratch at this; unfold scratchRet InRange at *; omega
  refine ⟨frame_of_same (G := fun _ ↦ False) hpre.rt hk (fun q hq ↦ hs q hq) (fun q hq ↦ (hpre.stack_byte (hfr' q hq)).2.1)
      (fun l hl i hi hq ↦ hpre.rt.2.2.2.2.2 l hl i hi (hfr' _ hq)) |>.mono (fun q hq ↦ .inl (hfr q hq))
      fun _ h ↦ False.elim h,
    fun b hb _ _ ↦ hb, fun i hi q hq ↦ .inl ⟨i, hi, hq⟩,
    hpre.disp.of_kept hk fun q hq ↦ hs q fun hin ↦ (hpre.stack_byte (hfr' q hin)).2.2.1 hq,
    fun hT ↦ hpre.disp.since_write hT hk fun q hq ↦ hs q fun hin ↦ (hpre.stack_byte (hfr' q hin)).2.2.1 hq,
    hsv, HoleKept.of_sameOutside hs fun q hq ↦ (hpre.stack_byte (hfr' q hq)).1⟩

/-- **`Mid` at the return**, no block newly live but the scratches' lines: `FillTabPost`. -/
theorem Mid.post (h : Mid rt S σ X lines r m0 σc linesc m)
    (hsv : ∀ r, calleeSaved r = true → m.regs.get64 r = m0.regs.get64 r) (hdf : m.df = false)
    (hnew : NewLiveIn σ σc X.T lines linesc [])
    (hval : ∀ x < 2 ^ r.length,
      EAt m.dmem (reg m0 .rdx + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight r x)) :
    FillTabPost rt S σ X lines r m0 m :=
  ⟨SavedOff.of hsv (h.frame.1.mono fun _ hq ↦ hq.elim .inl gf_iff.mp), hdf, h.hole, hval, σc, linesc,
    Frame.drop_born (h.frame.mono (fun q hq ↦ by
      rcases hq with hq | hq | hq | hq
      · exact .inl (.inl hq)
      · exact .inl (.inr (.inl hq))
      · exact .inl (.inr (.inr hq))
      · exact .inr hq) fun _ h ↦ h),
    h.live, fun i hi q hq ↦ gf_iff.mp (h.newLines i hi q hq), h.disp, h.since, hnew⟩

/-- A byte of the stack at `m0` is mapped, not the runtime's and not shared at `m`. -/
theorem Mid.stack (h : Mid rt S σ X lines r m0 σc linesc m) (hpre : FillTabPre rt S Sc σ X lines r m0)
    {q : BitVec 64} (hq : scratchRet m0 S q) :
    (m.dmem.get? q).isSome ∧ ¬ σc.own q ∧ ¬ X.Shared linesc m.dmem q ∧ GotApart q 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hpre.stack_byte hq
  exact ⟨h.kept_at h1 h2 h3, h.not_own h1 h2 h3, h.not_shared h1 h2 h3, h4⟩

/-- The callees' stack, below the frame, is the entry's. -/
theorem FillTabPre.callee_scratch (hpre : FillTabPre rt S Sc σ X lines r m0) {m : MachineData}
    (hrsp : rspOf m = fb m0) {q : BitVec 64} (hq : scratchRet m Sc q) : scratchRet m0 S q ∧
      (q.toNat < (fb m0).toNat → scratch m0 S q) := by
  obtain ⟨hS, hSc, hR, hR8, hfb, hsb⟩ := hpre.geo
  unfold levelBytes at hS
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  rw [KeccakGkr.scratchRet_iff (by rw [hrsp, hfb]; omega) (by rw [hrsp, hfb]; omega), hrsp, hfb] at hq
  rw [hpre.scratchRet_iff, scratch_iff (by omega), hfb]
  omega

/-- The callees' stack of `T ≤ S - 240` bytes, below the frame, is the entry's. -/
theorem FillTabPre.callee_scratchRet (hpre : FillTabPre rt S Sc σ X lines r m0) {m : MachineData}
    (hrsp : rspOf m = fb m0) {T : Nat} (hT : T + levelBytes ≤ S) {q : BitVec 64}
    (hq : scratchRet m T q) : scratchRet m0 S q := by
  obtain ⟨-, -, hR, hR8, hfb, hsb⟩ := hpre.geo
  unfold levelBytes at hT
  rw [KeccakGkr.scratchRet_iff (by rw [hrsp, hfb]; omega) (by rw [hrsp, hfb]; omega), hrsp, hfb] at hq
  rw [hpre.scratchRet_iff]
  omega

/-- **The runtime's precondition for a callee** with `T ≤ S - 240` bytes of stack below the frame. -/
theorem Mid.rtPre (h : Mid rt S σ X lines r m0 σc linesc m) (hpre : FillTabPre rt S Sc σ X lines r m0)
    (hrsp : rspOf m = fb m0) {T : Nat} (hT : T + levelBytes ≤ S) : RtPre rt T σc m := by
  obtain ⟨hS, hSc, hR, hR8, hfb, hsb⟩ := hpre.geo
  unfold levelBytes at hS hT
  have hst : ∀ q, scratchRet m T q → scratchRet m0 S q := fun q hq ↦
    hpre.callee_scratchRet hrsp hT hq
  refine ⟨⟨by rw [hrsp, hfb]; omega, by rw [hrsp, hfb]; omega, fun i hi ↦ ?_⟩, h.frame.2.1,
    h.frame.2.2.1, fun q hq ↦ (h.stack hpre (hst q hq)).2.1, h.frame.2.2.2.2.2.1,
    fun l hl i hi hq ↦ hpre.rt.2.2.2.2.2 l hl i hi (hst _ hq)⟩
  exact (h.stack hpre (hst _ (inRange_add (by omega) hi))).1

/-- **`Mid` across a runtime call** from `m` (RSP the frame's base) with `Sc` bytes of stack: its
`RtPostFree` to `σc'`, which may unmap what it is given, the hole left alone, the bytes it is given
`Born` and not shared, the live blocks of `m0` and the scratches' lines live in `σc'`, each new block
from the runtime's memory or from unmapped memory. -/
theorem Mid.call (h : Mid rt S σ X lines r m0 σc linesc m) (hpre : FillTabPre rt S Sc σ X lines r m0)
    (hrsp : rspOf m = fb m0) {σc' : RtState} {G : BitVec 64 → Prop} {m' : MachineData}
    (hpost : RtPostFree rt Sc σc σc' G m m') (hhk : HoleKept m m')
    (hG : ∀ q, G q → Born σ m0 q ∧ ¬ X.Shared linesc m.dmem q)
    (hlive : ∀ b ∈ σ.live, 0 < b.2 → (∀ i < X.T, b ≠ lineBlock (lines i)) → b ∈ σc'.live)
    (hll : ∀ i < X.T, 0 < (linesc i).2 → lineBlock (linesc i) ∈ σc'.live)
    (hnew : ∀ b ∈ σc'.live, b ∈ σc.live ∨ ∀ q, InRange b.1 b.2 q → σc.own q ∨ (m.dmem.get? q).isNone) :
    Mid rt S σ X lines r m0 σc' linesc m' := by
  have hf := KeccakGkr.Frame.of_postRel hpost fun _ h ↦ h
  obtain ⟨hS, -, hR, hR8, hfb, hsb⟩ := hpre.geo
  unfold levelBytes at hS
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hsc : ∀ q, scratch m Sc q → scratchRet m0 S q ∧ scratch m0 S q := fun q hq ↦ by
    rw [scratch_iff (by rw [hrsp, hfb]; omega), hrsp, hfb] at hq
    rw [hpre.scratchRet_iff, scratch_iff (by omega)]
    omega
  -- A shared byte is kept by the call.
  have hkeep : ∀ q, X.Shared linesc m.dmem q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦
    Frame.get_eq hf (h.disp.own q hq).1 (fun hs ↦ (h.stack hpre (hsc q hs).1).2.2.1 hq)
      (fun hg ↦ (hG q hg).2 hq) (h.disp.mapped q hq)
  have hfr : Frame rt σ σc' (Wf S σ X lines r m0) (Gf σ X lines m0) m0 m' :=
    (h.frame.trans hf).mono (fun q hq ↦ hq.elim id fun hs ↦ .inl (hsc q hs).2)
      fun q hq ↦ hq.elim id fun hg ↦ .inr (hG q hg).1
  refine ⟨hfr, hlive, h.newLines,
    h.disp.of_frame hf hkeep (fun q hg ↦ (hG q hg).2) (fun i hi q hq hg ↦ by
        obtain ⟨hm, ho, -⟩ := (hpre.disp.tls i hi).2.2.2.2.2.1 q hq
        exact (hG q hg).1.elim ho (KeccakGkr.not_isNone_of_isSome hm)) hll hnew,
    fun hT ↦ since_next ((h.since hT).step_to
      (hfr.1.mono fun q hq ↦ .inl (hq.elim .inl gf_iff.mp)) (PoolAt.array (h.disp.pool hT).pool).2
      fun q hq ↦ hkeep q (Disp.shared_of_workers hT hq)) hfr h.newLines,
    h.saves.of_agree fun q hq ↦ ?_, h.hole.trans hhk⟩
  -- The saved words are above the callee's stack.
  have hq0 : scratchRet m0 S q := by
    rw [hpre.scratchRet_iff]
    rw [Runtime.inRange_iff (by rw [toNat_add (by omega), hfb]; omega), toNat_add (by omega), hfb] at hq
    omega
  have hst := h.stack hpre hq0
  refine Frame.get_eq hf hst.2.1 (fun hs ↦ ?_) (fun hg ↦ ?_) hst.1
  · rw [scratch_iff (by rw [hrsp, hfb]; omega), hrsp, hfb] at hs
    rw [Runtime.inRange_iff (by rw [toNat_add (by omega), hfb]; omega), toNat_add (by omega), hfb] at hq
    omega
  · obtain ⟨hb, -⟩ := hG q hg
    obtain ⟨h1, h2, -, -⟩ := hpre.stack_byte hq0
    exact hb.elim h2 (KeccakGkr.not_isNone_of_isSome h1)

/-- **`Mid` across writes to the frame's first `192` bytes** (the locals and the calls' return
slot, below the saved words). -/
theorem Mid.frame_writes (h : Mid rt S σ X lines r m0 σc linesc m)
    (hpre : FillTabPre rt S Sc σ X lines r m0) (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem (InRange (fb m0) 192)) : Mid rt S σ X lines r m0 σc linesc m' := by
  obtain ⟨hS, -, hR, hR8, hfb, hsb⟩ := hpre.geo
  unfold levelBytes at hS
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  refine h.writes hk hs (fun q hq ↦ (h.stack hpre (hpre.fb_scratch (q := q)
    (by unfold InRange at hq ⊢; omega))).1) fun q hq ↦ ?_
  rw [inRange_num hfb (by omega)] at hq
  have hq0 : scratchRet m0 S q := by rw [hpre.scratchRet_iff]; omega
  obtain ⟨-, h2, h3, h4⟩ := h.stack hpre hq0
  refine ⟨.inl (by rw [scratch_iff (by omega)]; omega), h2, h4, h3, fun hin ↦ ?_⟩
  rw [Runtime.inRange_iff (by rw [toNat_add (by omega), hfb]; omega), toNat_add (by omega), hfb] at hin
  omega

/-- **The frame above the return slot survives a call** from the frame's base: a runtime call's
`RtPostFree`, given only `Born` bytes. -/
theorem Mid.frame_keep (h : Mid rt S σ X lines r m0 σc linesc m)
    (hpre : FillTabPre rt S Sc σ X lines r m0) (hrsp : rspOf m = fb m0) {T : Nat}
    (hT : T + levelBytes ≤ S) {σc' : RtState} {G : BitVec 64 → Prop} {m' : MachineData}
    (hpost : RtPostFree rt T σc σc' G m m') (hG : ∀ q, G q → Born σ m0 q) {q : BitVec 64}
    (hq : InRange (fb m0 + 8#64) 232 q) : m'.dmem.get? q = m.dmem.get? q := by
  obtain ⟨hS, -, hR, hR8, hfb, hsb⟩ := hpre.geo
  unfold levelBytes at hS hT
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  rw [Runtime.inRange_iff (by rw [toNat_add (by omega), hfb]; omega), show (8#64 : BitVec 64) =
    BitVec.ofNat 64 8 from rfl, toNat_add (by omega), hfb] at hq
  have hq0 : scratchRet m0 S q := by rw [hpre.scratchRet_iff]; omega
  have hst := h.stack hpre hq0
  obtain ⟨h1, h2, -, -⟩ := hpre.stack_byte hq0
  refine KeccakGkr.Frame.get_eq (KeccakGkr.Frame.of_postRel hpost fun _ h ↦ h) hst.2.1 (fun hs ↦ ?_)
    (fun hg ↦ (hG q hg).elim h2 (KeccakGkr.not_isNone_of_isSome h1)) hst.1
  rw [scratch_iff (by rw [hrsp, hfb]; omega), hrsp, hfb] at hs
  omega

end

/-! ## The walks from the frame -/

public section

variable [Host] {k : Nat}

omit [Host] in
/-- A walk whose writes are in region `0`'s first `N` bytes, region `0` the frame's, writes no
byte outside them. -/
theorem not_written_below {m0 : MachineData} {env : NativeRustcX64.Sym.Env} {S' : NativeRustcX64.Sym.SState}
    {N : Nat} (hb : env.regions[0]? = some (fb m0, 248))
    (hwr : ∀ w ∈ S'.mem, w.r = 0 ∧ w.off + w.n ≤ N) (hN : N ≤ 248)
    (hfb : (fb m0).toNat + 248 ≤ 2 ^ 64) {a : BitVec 64} (ha : ¬ InRange (fb m0) N a) :
    ¬ NativeRustcX64.Sym.Written env S' a := by
  rintro ⟨w, hw, b, sz, hb', h1, h2⟩
  obtain ⟨hr, hn⟩ := hwr w hw
  rw [hr, hb] at hb'
  cases hb'
  exact ha ((Runtime.inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)

/-- **A walk from the frame** (`frS`: region `0` the frame's `248` bytes from `fb m0`, RSP its
offset `8`), in the environment of the machine state, with any variables and return address. -/
theorem fr_then {code : List Directive} {jt : List (Nat × Nat)} {cs : List Nat} {i : Nat}
    {lv : List NativeRustcX64.Sym.Leaf} (hp : Placed code k)
    (hw : NativeRustcX64.Sym.run code jt cs i frS = some lv) {m0 : MachineData} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hrsp : rspOf st.data = fb m0 + 8#64)
    (hmap : Mapped st.data.dmem (fb m0) 248) (hnw : NoWrap (fb m0) 248) (vars : Nat → BitVec 64)
    (ret : BitVec 64) {R : MachineState → Prop}
    (hret : NativeRustcX64.Sym.AllOf (fun lf ↦ lf.stop.RetOk
      (NativeRustcX64.Sym.Env.ofMachine st.data [(fb m0, 248)] vars ret) k) lv)
    (cont : NativeRustcX64.Sym.AllOf (fun lf ↦ ∀ st', lf.Holds
      (NativeRustcX64.Sym.Env.ofMachine st.data [(fb m0, 248)] vars ret) k st' →
        Kept st.data.dmem st'.data.dmem →
        (∀ q, ¬ NativeRustcX64.Sym.Written
          (NativeRustcX64.Sym.Env.ofMachine st.data [(fb m0, 248)] vars ret) lf.S q →
          st'.data.dmem.get? q = st.data.dmem.get? q) →
        Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st := by
  have hwf := (NativeRustcX64.Sym.Env.wf_of
    (env := NativeRustcX64.Sym.Env.ofMachine st.data [(fb m0, 248)] vars ret)
      ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)).toWFRo
  exact NativeRustcX64.Sym.walk_cases hp hw hwf (fun _ h ↦ NativeRustcX64.Sym.mem_of_allOf hret h) hpc
    (NativeRustcX64.Sym.match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show reg st.data .rsp = fb m0 + BitVec.ofInt 64 8
      exact hrsp, trivial⟩ trivial trivial trivial) fun lf hlf st' hh ↦
    NativeRustcX64.Sym.mem_of_allOf cont hlf st' hh (hh.1.kept_ro hwf) fun q hq ↦ hh.1.get?_mem0_ro hwf hq

/-- **A walk from the frame with a GOT slot**: region `0` the frame, RSP its offset `8`, region `1`
(read-only) the GOT slot of `l`, holding `l`'s address. -/
theorem got_then (l : Label) {code : List Directive} {jt : List (Nat × Nat)} {cs : List Nat}
    {i : Nat} {lv : List NativeRustcX64.Sym.Leaf} (hp : Placed code k)
    (hw : NativeRustcX64.Sym.run code jt cs i
      ((NativeRustcX64.Sym.initRo [1] [frameBytes, 8] [(.rsp, .ptr 0 8)]
        (aliases := [(.label (gotLabel l), 1, 0)])).withKnownBytes 1 0 8 (.label l)) = some lv)
    {m0 : MachineData} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hrsp : rspOf st.data = fb m0 + 8#64)
    (hmap : Mapped st.data.dmem (fb m0) 248) (hnw : NoWrap (fb m0) 248)
    (hgot : WordAt st.data.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat)
    (hgnw : NoWrap (gotAddr l) 8) (hap : Apart (fb m0) 248 (gotAddr l) 8)
    (vars : Nat → BitVec 64) (ret : BitVec 64) {R : MachineState → Prop}
    (hret : NativeRustcX64.Sym.AllOf (fun lf ↦ lf.stop.RetOk
      { NativeRustcX64.Sym.Env.ofMachine st.data [(fb m0, 248), (gotAddr l, 8)] vars ret with
        roRegions := [1] } k) lv)
    (cont : NativeRustcX64.Sym.AllOf (fun lf ↦ ∀ st', lf.Holds
      { NativeRustcX64.Sym.Env.ofMachine st.data [(fb m0, 248), (gotAddr l, 8)] vars ret with
        roRegions := [1] } k st' → Kept st.data.dmem st'.data.dmem →
        (∀ q, ¬ NativeRustcX64.Sym.Written
          { NativeRustcX64.Sym.Env.ofMachine st.data [(fb m0, 248), (gotAddr l, 8)] vars ret with
            roRegions := [1] } lf.S q → st'.data.dmem.get? q = st.data.dmem.get? q) →
        Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st := by
  let env : NativeRustcX64.Sym.Env :=
    { NativeRustcX64.Sym.Env.ofMachine st.data [(fb m0, 248), (gotAddr l, 8)] vars ret with
      roRegions := [1] }
  have hwf : env.WFRo := by
    refine NativeRustcX64.Sym.Env.wf_of_ro ⟨⟨hmap, hnw⟩, ⟨hgot.1, hgnw⟩, trivial⟩
      fun q q' b b' n n' hq hne h1 h2 ↦ ?_
    have hq2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, NativeRustcX64.Sym.Env.ofMachine, List.length_cons, List.length_nil] at hq2 hq2'
    have hq0 : q = 0 := by simp only [env, List.mem_singleton] at hq; omega
    subst hq0
    obtain rfl : q' = 1 := by omega
    simp only [env, NativeRustcX64.Sym.Env.ofMachine, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact hap
  have hm0 : NativeRustcX64.Sym.Match env
      ((NativeRustcX64.Sym.initRo [1] [frameBytes, 8] [(.rsp, .ptr 0 8)]
        (aliases := [(.label (gotLabel l), 1, 0)])).withKnownBytes 1 0 8 (.label l)) st.data := by
    have h0 := NativeRustcX64.Sym.match_ofMachine_ro (m := st.data)
      (regions := [(fb m0, 248), (gotAddr l, 8)]) (vars := vars) (ret := ret) (ro := [1])
      (sregions := [248, 8]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := [(.label (gotLabel l), 1, 0)]) ⟨rfl, rfl, trivial⟩
      ⟨by show reg st.data .rsp = fb m0 + BitVec.ofInt 64 8; exact hrsp, trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    refine h0.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label l) fun i hi ↦ ?_
    rw [show env.mem0 = st.data.dmem from rfl, show env.base 1 = gotAddr l from rfl,
      Nat.zero_add, hgot.byte hi]
    rw [NativeRustcX64.Sym.eval, NativeRustcX64.Sym.byteOf, Nat.pow_mul]
  exact NativeRustcX64.Sym.walk_cases hp hw hwf (fun _ h ↦ NativeRustcX64.Sym.mem_of_allOf hret h) hpc
    hm0 fun lf hlf st' hh ↦
      NativeRustcX64.Sym.mem_of_allOf cont hlf st' hh (hh.1.kept_ro hwf) fun q hq ↦ hh.1.get?_mem0_ro hwf hq

end

end ProverX64V3Clmul.Mle.FillTab
