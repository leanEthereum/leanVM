module

public import X86.Pilot.ProjXIx
public import X86.Pilot.ProjDisp
public import X86.Pilot.DispatchAllocProject

/-!
# `Terms::project`'s task semantics from `New_call_35`: a task's entry

At a task's entry `m1` over `fam X m p` from a dispatch entry `md` (`DAt`): the closure at `B + 56` with `project`'s
words (`m1_rdi`, `m1_cw`), the outputs at `p` (`outB_eq`, `m1_outE`), the entry read as the canonical one (`cg`),
`DispatchAllocProject`'s view of the call (`toV`, `atD`), and `RO` of a range of inputs (`ro_of`).
-/

namespace X86.Pilot.ProjX

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)
open X86.End (stackWin)

@[expose] public section

variable [AllocModel] [XHost] {D : Nat} {m md m1 : MachineData} {p : BitVec 64} {s e : Nat}

omit [AllocModel] [XHost] in
theorem inRk {a : BitVec 64} {n k : Nat} (hk : k < n) : InRange a n (a + BitVec.ofNat 64 k) := by
  unfold InRange
  rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hk

section
variable (h : Proj.Pre D X m)
include h

theorem b24 : NoWrap (Proj.B m + BitVec.ofNat 64 24) 88 ∧
    (Proj.B m + BitVec.ofNat 64 24).toNat = (Proj.B m).toNat + 24 := by
  obtain ⟨-, b0n, -, -, -⟩ := Proj.reg0 h
  have e24 := frame_nat b0n (o := 24) (by decide)
  refine ⟨?_, e24⟩
  unfold NoWrap at b0n ⊢
  omega

/-- A byte of the closure's range is a byte of the frame. -/
theorem inB {q : BitVec 64} (hq : InRange (Proj.B m + BitVec.ofNat 64 24) 88 q) : InRange (Proj.B m) 168 q := by
  obtain ⟨-, b0n, -, -, -⟩ := Proj.reg0 h
  obtain ⟨hn, e24⟩ := b24 h
  have := inN hn hq
  unfold NoWrap at b0n
  exact (inRange_iff b0n).mpr (by omega)

/-- A byte of the frame is in `project`'s stack. -/
theorem inK {q : BitVec 64} (hq : InRange (Proj.B m) 168 q) : InRange (Proj.K D X m) (Proj.Z D X + 8) q := by
  have hN := Proj.nums h
  have zR := hN.zR
  have bN := hN.bN
  have z456 := hN.z456
  obtain ⟨-, b0n, -, -, -⟩ := Proj.reg0 h
  unfold NoWrap at b0n
  have := inN b0n hq
  exact (Proj.inStk h (by omega_only [this, bN, zR, z456]) (by omega_only [this, bN, zR, z456])).2

/-- A range of the frame: mapped, not wrapping, apart from the registry. -/
theorem frame_rg {o n : Nat} (hn : 0 < n) (ho : o + n ≤ 168) :
    Mapped m.dmem (Proj.B m + BitVec.ofNat 64 o) n ∧ NoWrap (Proj.B m + BitVec.ofNat 64 o) n ∧
      Apart (Proj.B m + BitVec.ofNat 64 o) n base size := by
  obtain ⟨b0m, b0n, b0g, -, -⟩ := Proj.reg0 h
  have eo := frame_nat b0n (o := o) (by omega)
  refine ⟨fun i hi => ?_, ?_, frame_apart_out b0g b0n ho hn⟩
  · rw [← add_ofNat_add]
    exact b0m (o + i) (by omega)
  · unfold NoWrap at b0n ⊢
    omega

end

section
variable (h : Proj.Pre D X m) (hD : Proj.DAt D X m p md)
include h hD

omit h in
theorem outB_eq : DispatchAllocProject.outB md = p := by
  unfold DispatchAllocProject.outB DispatchAllocProject.cw
  rw [hD.data, ← add_ofNat_add]
  exact hD.words (104, p) (by simp [Proj.clW])

/-- The closure `dispatch` passes is inside the family's closure range. -/
theorem cloIn {q : BitVec 64} (hq : InRange (dataOf md) 56 q) : InRange (Proj.B m + BitVec.ofNat 64 24) 88 q := by
  obtain ⟨hn, e24⟩ := b24 h
  obtain ⟨-, n56, -⟩ := frame_rg h (o := 56) (n := 56) (by decide) (by decide)
  rw [hD.data] at hq
  have := inN n56 hq
  obtain ⟨-, b0n, -, -, -⟩ := Proj.reg0 h
  have e56 := frame_nat b0n (o := 56) (by decide)
  exact (inRange_iff hn).mpr (by omega)

/-- **`DispatchAllocProject`'s view** of a task's entry. -/
theorem toV (hi : TaskInA (Proj.fam X m p) md s e m1) (V : MachineData → Nat → Nat → BitVec 64) :
    TaskInA (DispatchAllocProject.fam V) md s e m1 := by
  have hout : ∀ q, (DispatchAllocProject.fam V).out md s e q → (Proj.fam X m p).out md s e q := fun q hq => by
    show InRange (p + BitVec.ofNat 64 (24 * s)) _ q
    have : InRange (DispatchAllocProject.outD md s) (24 * (e - s)) q := hq
    unfold DispatchAllocProject.outD at this
    rwa [outB_eq hD] at this
  have hro : ∀ q, (DispatchAllocProject.fam V).ro md q → (Proj.fam X m p).ro md q :=
    fun q hq => Or.inl (cloIn h hD hq)
  exact ⟨⟨hi.toIn.data, hi.toIn.start, hi.toIn.stop, hi.toIn.stack, hi.toIn.align, hi.toIn.df,
    fun q hq => hi.toIn.shared q (hq.imp (hro q) (hout q)),
    fun q hw hq => hi.toIn.apart q hw (hq.imp (hro q) (hout q))⟩, hi.regApart,
    fun q hq => hi.reg q (hq.imp (hro q) (hout q))⟩

/-- **`DispatchAllocProject`'s facts at the call.** -/
theorem atD (ht : 0 < Proj.tot m) : DispatchAllocProject.At md := by
  obtain ⟨-, hF, -⟩ := hD.parts ht
  obtain ⟨cM, cN, cG⟩ := frame_rg h (o := 56) (n := 56) (by decide) (by decide)
  have hd := hD.data
  have hob := outB_eq hD
  have hn := hD.n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd]; exact cM.of_kept hD.kept
  · rw [hd]; exact cN
  · rw [hob, hn]; exact hF.2.2.1
  · rw [hob, hn]; exact hF.1
  · rw [hob, hn, hd]; exact Proj.apart_ns (by omega) (by decide) hF.2.1 cM
  · rw [hob, hn]; exact hF.2.2.2
  · rw [hd]; exact cG

section
variable (hi : TaskInA (Proj.fam X m p) md s e m1)
include hi

omit h in
theorem m1_rdi : NC35Model.clOf m1 = Proj.B m + BitVec.ofNat 64 56 := hi.toIn.data.trans hD.data

omit h hD in
/-- The closure's range in the task's memory as at the dispatch entry. -/
theorem m1_clo {q : BitVec 64} (hq : InRange (Proj.B m + BitVec.ofNat 64 24) 88 q) :
    m1.dmem.get? q = md.dmem.get? q := hi.toIn.shared q (Or.inl (Or.inl hq))

theorem m1_cw : CW m m1.dmem := fun j hj => by
  obtain ⟨hn, -⟩ := b24 h
  have hw : (24 + 8 * j, (cWs m)[j]'(by simp [cWs]; omega)) ∈ Proj.clW m p := by
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
    all_goals first | omega | simp [Proj.clW, cWs]
  have hw2 := hD.words _ hw
  dsimp only at hw2
  rw [← hw2, add_ofNat_add]
  exact word_of_agree hn (o := 8 * j) (by omega) fun q hq => m1_clo hi hq

theorem m1_outP : NC35Model.outP m1 = p := by
  obtain ⟨hn, -⟩ := b24 h
  unfold NC35Model.outP NC35Model.cw
  rw [m1_rdi hD hi, ← add_ofNat_add, show 56 + 48 = 24 + 80 from rfl, add_ofNat_add,
    word_of_agree hn (o := 80) (by omega) fun q hq => m1_clo hi hq, ← add_ofNat_add]
  exact hD.words (104, p) (by simp [Proj.clW])

theorem m1_outE (b : Nat) : NC35Model.outE m1 b = p + BitVec.ofNat 64 (24 * b) := by
  unfold NC35Model.outE
  rw [m1_outP h hD hi]

theorem m1_sOf (hs : s < e) (he : e ≤ nOf md) : NC35Model.sOf m1 = s :=
  DispatchAllocProject.sOf_eq (toV h hD hi NC35Body.V35) hs he

theorem m1_eOf (he : e ≤ nOf md) : NC35Model.eOf m1 = e :=
  DispatchAllocProject.eOf_eq (toV h hD hi NC35Body.V35) he

/-- An input of the family: the task's byte is the dispatch entry's, data memory. -/
theorem ro_m1 {q : BitVec 64} (hq : (Proj.fam X m p).ro md q) :
    m1.dmem.get? q = md.dmem.get? q ∧ (md.dmem.get? q).isSome :=
  ⟨hi.toIn.shared q (Or.inl hq), hD.kept q (Proj.ro_some h hq).1⟩

omit h hD hi in
/-- The task's stack is the family's window. -/
theorem zW {q : BitVec 64} (hz : InRange (NC35Model.Z m1) (stack + 8200) q) :
    InRange (stackWin (Proj.fam X m p).S m1) ((Proj.fam X m p).S + 8) q := by
  show InRange (stackWin (stack + 8192) m1) (stack + 8192 + 8) q
  rw [DispatchAllocProject.e8]
  exact hz

/-- **`RO` of a nonempty range of inputs.** -/
theorem ro_of (hs : s < e) (he : e ≤ nOf md) {a : BitVec 64} {n : Nat} (hn : 0 < n) (hnw : NoWrap a n)
    (hreg : Apart a n base size) (hin : ∀ q, InRange a n q → (Proj.fam X m p).ro md q) : NC35Body.RO m1 a n := by
  refine ⟨fun k hk => ?_, hnw, ?_, hreg, ?_⟩
  · obtain ⟨e1, e2⟩ := ro_m1 h hD hi (hin _ (inRk hk))
    rw [e1]
    exact e2
  · exact apart_of_notIn hn (by omega) fun q hq hz => hi.toIn.apart q (zW hz) (Or.inl (hin q hq))
  · rw [m1_sOf h hD hi hs he, m1_eOf h hD hi he, m1_outE h hD hi]
    exact apart_of_notIn hn (by omega) fun q hq ho => (Proj.dsub h hD s e q hs he ho).2 (hin q hq)

/-- **The task's entry reads as the canonical one.** -/
theorem cg (hR : BR (mC m)) : Cg m1 (mC m) := by
  obtain ⟨hcw, hcell⟩ := cg_cw (m1_rdi hD hi) (mC_rdi m) (m1_cw h hD hi) (mC_cw m)
  refine ⟨(m1_rdi hD hi).trans (mC_rdi m).symm, hcw, hcell, fun o ho hf k hk => ?_, hR.tag, hR.pcl, hR.gam,
    hR.eh, hR.xr⟩
  have hq : X.ro m ((NC35Body.oAt (mC m) o).1 + BitVec.ofNat 64 k) := ⟨o, ho, hf, inRk hk⟩
  obtain ⟨r1, r2, -, r4⟩ := h.ro _ hq
  rw [(ro_m1 h hD hi (Or.inr hq)).1, hD.same _ fun hx => by
    rcases hx with hx | hx | hx
    · exact r2 (hx.mono (by omega))
    · exact r4 hx
    · rw [hx] at r1; exact absurd r1 (by decide)]
  exact (mC_out m fun hx => r2 (inK h (inB h (hx.mono (by omega))))).symm

end

end

end

end X86.Pilot.ProjX
