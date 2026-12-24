module

public import ProverX64V3Clmul.Ntt.Transform.ValHoBf

/-!
# The hand-over's job's facts at its dispatch's head

`Call.ho_jobAt`: `HandOver.HoJobAt` for `Call.hoArgs` at the head of the hand-over's dispatch (`c1231`), the kit's
context `transform`'s (`Call.kctx w0`), the runtime and the scratches those of `Call.DoneAt` there, from the cut's
facts, `TransformPre` (`Pre`), the contract's call (`Call.Of`) and the kit's facts (`KitAt`).

Proved here: the job's runtime and workers, its environment (`Call.ho_envEq`), its task count (`Call.ho_tasks`),
its numbers (`Pre.ho_nums`), the sink's stack within the kit's (`TransformFits`), the regions' wrap and their
separation from the sink's bytes (`Call.ho_nw`, `Call.ho_rsJ`), the sink's contract, steps and composition
(`Call.Of`), the job's invariant's frame words (`Call.ho_env`) and its window mapped, the heap in place, the job's
bytes off the runtime's state (`Call.offRt_head`), the runtime's memory in `Fresh` (`Call.DoneAt.rtMem`), the job's
regions off the dispatch's writes (`Call.ho_rsOff`) and the `SCRATCH` cells off them (`Pre.cell_off`).

Named hypotheses (each with its owner):
- `hslot`: the sink's `call` slot off `J` (the held draft R1'(a) rev 3's (4));
- `hs4`: the slot's facts of the held draft R1'(a) rev 4 (`Call.SlotR4`);
- `hrest`: the rest of the job's invariant at the head: the slot's word as at the entry, the sink's invariant, the
  heap's blocks off the job's regions (to prove from the dispatches' frames and rev 3's (2) and (4));
- `hready`: the tasks' readiness at the head (to prove from `TransformPre`'s `j.Ready` and the window holding the
  model's codeword, `Call.s4`);
- `hbf`: the sink's bytes and the heap's blocks among the output's bytes (`Call.hoBf` holds them by definition).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit

@[expose] public section

section
variable [Host] {c : Call}

/-- **A byte off the runtime's state at a dispatch's head** (`OffRt`): none of the runtime's and mapped at the
entry, in no worker's `SCRATCH` cell or line there, apart from the GOT slots. The head's runtime and lines come from
the entry's (`Call.DoneAt.rtMem`). -/
theorem Call.offRt_head {bs : List Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hd : c.DoneAt bs σc lines d) {q : BitVec 64} (ho : ¬ c.σ.own q) (hm : (c.m0.dmem.get? q).isSome)
    (hcell : ∀ i < c.T, ¬ InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q)
    (hline : ∀ i < c.T, ¬ InRange (lineBlock (c.sc.lines i)).1 (lineBlock (c.sc.lines i)).2 q)
    (hg : GotApart q 1) : OffRt σc c.T c.sc.tbs c.sc.off lines q := by
  have nrt : ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem q := by
    rintro (h1 | h1 | ⟨i, hi, h1⟩)
    · exact ho h1
    · exact not_isNone_of_isSome hm h1
    · exact hline i hi h1
  exact ⟨fun h1 ↦ nrt (hd.rtMem (.inl h1)), hg, fun i hi hin ↦ hin.elim (hcell i hi)
    fun h1 ↦ nrt (hd.rtMem (.inr (.inr ⟨i, hi, h1⟩)))⟩

/-- A safe byte (`Call.ArgSafe`) is in no worker's `SCRATCH` cell or line at the entry. -/
theorem Call.ArgSafe.noScr {q : BitVec 64} (hs : c.ArgSafe q) :
    (∀ i < c.T, ¬ InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q) ∧
      ∀ i < c.T, ¬ InRange (lineBlock (c.sc.lines i)).1 (lineBlock (c.sc.lines i)).2 q :=
  ⟨fun i hi h1 ↦ hs.scr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h1⟩,
    fun i hi h1 ↦ hs.scr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩⟩

/-- A byte safe from the dispatches (`Call.Safe`, `transform`'s frame's) is in no worker's `SCRATCH` cell or line at
the entry and apart from the GOT slots. -/
theorem Call.Safe.noScr {q : BitVec 64} (hs : c.Safe q) :
    (∀ i < c.T, ¬ InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q) ∧
      (∀ i < c.T, ¬ InRange (lineBlock (c.sc.lines i)).1 (lineBlock (c.sc.lines i)).2 q) ∧ GotApart q 1 := by
  refine ⟨fun i hi h1 ↦ hs.scr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h1⟩,
    fun i hi h1 ↦ hs.scr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩, fun l hl i hi hin ↦ hs.got l hl i hi ?_⟩
  exact (eq_of_inRange_one hin).symm

/-- **The job's bytes are off the runtime's state at the head** (`HoJobAt.offRt`): the frame's regions (safe bytes
of `transform`'s stack), the sink's `call` slot (safe by rev 4's facts, apart from the GOT slots), the window's words
(safe), and the sink's bytes (`SinkAdmissible`: none of the runtime's and in no scratch at the entry, mapped). -/
theorem Call.ho_offRt (h : Pre c) (hs4 : c.SlotR4) {bs : List Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat}
    {d : MachineData} (hd : c.DoneAt bs σc lines d) :
    ∀ p, c.hoArgs.Jc p → OffRt σc c.T c.sc.tbs c.sc.off lines p := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hAdm, -, -, -, -, hJm, -⟩ := h.pre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hJoff, -, -⟩ := hAdm
  have fr : ∀ {o n : Nat}, o + n ≤ 632 → ∀ {q}, InRange (c.tpB + BitVec.ofNat 64 o) n q →
      OffRt σc c.T c.sc.tbs c.sc.off lines q := fun hon _ hq ↦
    let hs := h.safe_stack (h.frame_sr hon hq)
    let ⟨hc, hl, hg⟩ := hs.noScr
    c.offRt_head hd hs.own hs.mapped hc hl hg
  rintro p (⟨r, hr, hin⟩ | hJ)
  · simp only [HandOver.HoArgs.rs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fr (o := 176) (n := 8) (by decide) hin
    · exact fr (o := 88) (n := 16) (by decide) hin
    · exact fr (o := 296) (n := 8) (by decide) hin
    · exact fr (o := 216) (n := 24) (by decide) hin
    · exact fr (o := 328) (n := 32) (by decide) hin
    · exact fr (o := 128) (n := 8) (by decide) hin
    · exact fr (o := 152) (n := 1) (by decide) hin
    · have hs := hs4.argSafe h hin
      have hg : GotApart p 1 := gotApart_one (hs4.regions.1 _ List.mem_cons_self).2.2 hin
      exact c.offRt_head hd hs.own hs.mapped hs.noScr.1 hs.noScr.2 hg
    · have hs := h.argSafe (.inl hin)
      exact c.offRt_head hd hs.own hs.mapped hs.noScr.1 hs.noScr.2 (h.win_got hin)
  · obtain ⟨ho, hg, hsc⟩ := hJoff p hJ
    exact c.offRt_head hd ho (hJm p hJ) (fun i hi h1 ↦ hsc i hi (.inl h1)) (fun i hi h1 ↦ hsc i hi (.inr h1)) hg

/-- **The hand-over's job's facts at its dispatch's head** (`HandOver.HoJobAt`) for `Call.hoArgs`, the kit's context
`Call.kctx w0`, the runtime and the scratches of `Call.DoneAt` there; the named hypotheses as in the module's
docstring. -/
theorem Call.ho_jobAt (h : Pre c) {rt : Runtime} {S Ss : Nat} {cell tb : BitVec 64} {off : Nat}
    (hc : c.Of rt S Ss cell tb off) (hS : fsz + 8 ≤ c.S) {k : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st) (h17 : g 17 = c.tpB) (hho : c.HoAt g)
    {Bf : BitVec 64 → Prop}
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData →
      Prop}
    {PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop} {w0 : Nat} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} {n Sd Sw : Nat}
    (hK : KitAt hoK k c.Out Bf Val PreD g (g 8) c.rt c.tpX (c.kctx w0) σc lines n Sd Sw st.data)
    (hd : c.DoneAt [] σc lines st.data) (hJH : c.HeapAt σc lines st.data)
    (hslot : ∀ p, InRange c.slotA 8 p → ¬ c.J p) (hs4 : c.SlotR4)
    (hrest : VtableSlotAt st.data.dmem c.a.sink.vtable vtableCall c.a.sink.entry ∧ c.j.Inv st.data.dmem ∧
      ∀ b ∈ c.H st.data.dmem, ∀ i < b.2, ¬ InRegions c.hoArgs.rs (b.1 + BitVec.ofNat 64 i))
    (hready : c.hoArgs.Ready ⟨0, n, 0⟩ st.data.dmem)
    (hbf : ∀ q, c.J q ∨ ProverAsm.Statement.Commit.X64.HeapAt c.H st.data.dmem q → Bf q) :
    HandOver.HoJobAt c.hoArgs (c.kctx w0) σc lines n Bf st.data := by
  have hnf := hho.2.2.2.2.2.2.2.1
  obtain ⟨-, hlr, hdh, hdf, hfh⟩ := h.ho_nums hnf
  obtain ⟨hE, hW, hU, hB⟩ := c.ho_env hA h17 hho (fun _ _ ↦ rfl)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hFr, -⟩ := h.pre
  have hK0 : Kept c.m0.dmem st.data.dmem := hd.choose_spec.2.2.2
  refine ⟨rfl, rfl, rfl, rfl, c.ho_envEq hK.base h17, c.ho_tasks hA hho hK.cnt hK.nLt, hlr, hdh, hdf, hfh, ?_,
    Call.ho_nw h, Call.ho_rsJ h hslot, ?_, hc.steps, c.ho_seq h hc.composes.1 hc.composes.2, h.heapReads,
    ⟨hE, hW, hU, hB, fun i hi ↦ hK0 _ (h.entry_win_mapped (ProverAsm.Commit.X64.inRange_add _ hi)), hrest⟩,
    hready, hJH.1, c.ho_offRt h hs4 hd, fun p hp ↦ hFr p (hd.rtMem hp), hbf, Call.ho_rsOff h hS hd hK.inv hs4,
    fun i hi q hq hw ↦ ?_⟩
  · -- the sink's stack within the kit's
    have hf := hc.fits
    rw [← hc.hS, ← hc.hSs] at hf
    show c.Ss + 8 ≤ c.S - fsz
    unfold TransformFits drainFrame at hf
    unfold fsz
    omega
  · have hs := hc.sink
    rw [← hc.hrt, ← hc.hSs] at hs
    exact hs
  · obtain ⟨h1, h2⟩ := h.cell_off hS (K := hoK) rfl hd w0 i hi q hq
    rcases HandOver.dispW_stk hK.inv hw with h' | h'
    · exact h1 h'
    · exact h2 h'

end

end

end ProverX64V3Clmul.Ntt.Transform
