module

public import ProverAsm.Layout.FillJob.Tramp.Ctx
public import ProverAsm.Witness.X64.Tramp.RtTrack
public import ProverAsm.Runtime.FirstDispatch
public import ProverAsm.Layout.FillJob.Post

/-!
# The fills' trampolines: what the entry gives

From the trampoline's precondition and the job's invariant (`Ok`): the windows' layout (`Ok.layout`), the claim's
stack and the job's bytes off each other and off the runtime, which bytes are outer memory (`Ok.notOut_stack`,
`Ok.notOut_reads`, `Ok.notOut_got`), and the memory facts surviving a write in the claim's stack and the windows of
the height (`MemOk.frame`, `WinMem.frame`).
-/

namespace ProverAsm.Contract.Layout.FillTramp

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Contract.Layout
open ProverAsm.Witness.X64.Tramp (inRange_one)
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

section
variable [Kraken.Labels] {O : Offs} {x : Ctx}

/-! ## The job's invariant -/

theorem Ok.layout (hx : Ok O x) : FillLayout x.kind x.a :=
  FillLayout.of_columnsOut hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Ok.wins (hx : Ok O x) : ∀ w ∈ x.a.windows, w.2 = 0 ∨ w.2 = x.a.height := hx.inv.2.2.2.2.1

theorem Ok.readsMapped (hx : Ok O x) {p : BitVec 64} (h : FillReads x.kind x.y x.a p) :
    (x.m0.dmem.get? p).isSome :=
  hx.inv.2.2.2.2.2.2.2.2.2.2.1 p h

theorem Ok.readsT56 (hx : Ok O x) {p : BitVec 64}
    (h : InRegions (fillEnvRegions x.kind x.y ++ fillRodata) p ∨ x.a.reads p) : ¬ T56 p :=
  hx.inv.2.2.2.2.2.2.2.2.2.2.2.1 p h

theorem Ok.winNotReads (hx : Ok O x) {p : BitVec 64} (h : InRegions (fillColRegions x.kind x.a) p) :
    ¬ FillReads x.kind x.y x.a p :=
  hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p h

/-- A window of the height is one of the job's windows. -/
theorem Ok.winJ (hx : Ok O x) {p : BitVec 64} (h : InRegions (fillColRegions x.kind x.a) p) : x.J p := by
  obtain ⟨i, hi, hne, o, ho, rfl⟩ := inRegions_fillColRegions h
  have hh : x.a.windows[i].2 = x.a.height := (hx.wins _ (List.getElem_mem hi)).resolve_left hne
  refine .inl ⟨(x.a.windows[i].1, 8 * x.a.windows[i].2), List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩, ?_⟩
  have hnw := hx.layout.noWrap _ (fillAddrs_mem (kind := x.kind) hi hne)
  show (_ - _ : BitVec 64).toNat < _
  rw [sub_add_toNat hnw ho, hh]
  exact ho

/-- A byte of the job's windows is one of a window of the height. -/
theorem Ok.regionsWin (hx : Ok O x) {p : BitVec 64} (h : InRegions x.a.regions p) :
    InRegions (fillColRegions x.kind x.a) p := by
  obtain ⟨r, hr, hin⟩ := h
  simp only [FillArgs.regions, List.mem_map] at hr
  obtain ⟨w, hw, rfl⟩ := hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  rcases hx.wins _ hw with h0 | hh
  · simp only [InRange, h0, Nat.mul_zero] at hin; omega
  · have hne : x.a.windows[i].2 ≠ 0 := by
      intro h0; simp only [InRange, h0, Nat.mul_zero] at hin; omega
    have hp : p = x.a.windows[i].1 + BitVec.ofNat 64 (p - x.a.windows[i].1).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [hp]
    exact fillColRegions_of hi hne (by simp only [InRange] at hin; rw [hh] at hin; exact hin) hx.layout

theorem Ok.jMapped (hx : Ok O x) {p : BitVec 64} (h : x.J p) : (x.m0.dmem.get? p).isSome := by
  rcases h with h | h
  · obtain ⟨i, hi, hne, o, ho, rfl⟩ := inRegions_fillColRegions (hx.regionsWin h)
    have m := fillAddrs_mem (kind := x.kind) hi hne
    exact (hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.1.1 _ m).1 o ho
  · exact hx.readsMapped h

/-! ## The claim's stack -/

theorem Ok.lo_toNat (hx : Ok O x) : x.lo.toNat = x.rsp0.toNat - x.S := by
  have := hx.stack.1
  simp only [Ctx.lo, Ctx.rsp0] at *
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := (rspOf x.m0).isLt; omega)]

theorem Ok.rsp0_lt (hx : Ok O x) : x.rsp0.toNat + 8 ≤ 2 ^ 64 := hx.stack.2.1

/-- A byte between the claim's stack's bottom and its return address is on it. -/
theorem Ok.stackOf (hx : Ok O x) {p : BitVec 64} (h1 : x.lo.toNat ≤ p.toNat) (h2 : p.toNat < x.rsp0.toNat + 8) :
    scratchRet x.m0 x.S p := by
  have hlo := hx.lo_toNat
  simp only [scratchRet, InRange]
  rw [BitVec.toNat_sub]
  simp only [Ctx.lo, Ctx.rsp0] at *
  have := (rspOf x.m0 - BitVec.ofNat 64 x.S).isLt
  omega

/-- A byte of the claim's stack is between its bottom and its return address. -/
theorem Ok.ofStack (hx : Ok O x) {p : BitVec 64} (h : scratchRet x.m0 x.S p) :
    x.lo.toNat ≤ p.toNat ∧ p.toNat < x.rsp0.toNat + 8 := by
  have hlo := hx.lo_toNat
  have hs := hx.stack.1
  have ht := hx.rsp0_lt
  simp only [scratchRet, InRange] at h
  rw [BitVec.toNat_sub] at h
  simp only [Ctx.lo, Ctx.rsp0] at *
  have := (rspOf x.m0 - BitVec.ofNat 64 x.S).isLt
  have := p.isLt
  omega

theorem Ok.stackMapped (hx : Ok O x) {p : BitVec 64} (h : scratchRet x.m0 x.S p) : (x.m0.dmem.get? p).isSome := by
  have hs := hx.stack.2.2
  have e : p = rspOf x.m0 - BitVec.ofNat 64 x.S + BitVec.ofNat 64 (p - (rspOf x.m0 - BitVec.ofNat 64 x.S)).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [e]
  exact hs _ h

/-- **Off the runtime at the entry, mapped**: no byte the runtime may change. -/
theorem notRtMem {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat}
    {d : DataMem} {p : BitVec 64} (h : OffRt σ T tbs off lines p) (hm : (d.get? p).isSome) :
    ¬ RtMem σ T lines d p := by
  rintro (h1 | h1 | ⟨i, hi, h1⟩)
  · exact h.1 h1
  · rw [Option.isNone_iff_eq_none.mp h1] at hm; cases hm
  · exact h.2.2 i hi (.inr h1)

theorem Ok.stackRt (hx : Ok O x) {p : BitVec 64} (h : scratchRet x.m0 x.S p) :
    ¬ RtMem x.σ0 x.T x.lines x.m0.dmem p :=
  notRtMem (hx.offRt p (.inr h)) (hx.stackMapped h)

theorem Ok.jRt (hx : Ok O x) {p : BitVec 64} (h : x.J p) : ¬ RtMem x.σ0 x.T x.lines x.m0.dmem p :=
  notRtMem (hx.offRt p (.inl h)) (hx.jMapped h)

omit [Kraken.Labels] in
theorem t56J [Kraken.Labels] {x : Ctx} {p : BitVec 64} (h : T56 p) : x.J p := .inr (.inr (.inr h))

/-- The frame's region's address. -/
theorem Ok.fr_toNat (hx : Ok O x) : (x.fr O).toNat = x.rsp0.toNat - O.fsz := by
  have hs := hx.stack.1
  have hb := hx.big
  simp only [Ctx.fr, Ctx.rsp0] at *
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by
    have := (rspOf x.m0).isLt; omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
    have := (rspOf x.m0).isLt; omega)]

theorem Ok.lo_le_fr (hx : Ok O x) : x.lo.toNat + x.Sb + x.Sm + 16 ≤ (x.fr O).toNat := by
  have := hx.fr_toNat; have := hx.lo_toNat; have := hx.big; have := hx.stack.1
  simp only [Ctx.rsp0] at *; omega

/-! ## The outer memory -/

/-- The outer stack lies in the claim's stack. -/
theorem Ok.lowStack (hx : Ok O x) {p : BitVec 64}
    (h : InRange x.lo (x.fr O - x.lo).toNat p) : scratchRet x.m0 x.S p := by
  have hf := hx.lo_le_fr
  have hfr := hx.fr_toNat
  simp only [InRange] at h
  rw [BitVec.toNat_sub, BitVec.toNat_sub] at h
  have := p.isLt; have := x.lo.isLt; have := (x.fr O).isLt
  exact hx.stackOf (by omega) (by omega)

/-- A byte between the claim's stack's bottom and RSP at the entry is on its scratch stack (`RtFrame`'s). -/
theorem Ok.scratchOf (hx : Ok O x) {p : BitVec 64} (h1 : x.lo.toNat ≤ p.toNat) (h2 : p.toNat < x.rsp0.toNat) :
    scratch x.m0 x.S p := by
  have hlo := hx.lo_toNat
  simp only [scratch, InRange]
  rw [BitVec.toNat_sub]
  simp only [Ctx.lo, Ctx.rsp0] at *
  have := (rspOf x.m0 - BitVec.ofNat 64 x.S).isLt
  omega

/-- The outer stack lies in the claim's scratch stack. -/
theorem Ok.lowScratch (hx : Ok O x) {p : BitVec 64}
    (h : InRange x.lo (x.fr O - x.lo).toNat p) : scratch x.m0 x.S p := by
  have hf := hx.lo_le_fr
  have hfr := hx.fr_toNat
  have := hx.fsz56
  simp only [InRange] at h
  rw [BitVec.toNat_sub, BitVec.toNat_sub] at h
  have := p.isLt; have := x.lo.isLt; have := (x.fr O).isLt
  exact hx.scratchOf (by omega) (by omega)

/-- **A byte of the claim's stack above the outer stack is no outer memory.** -/
theorem Ok.notOut_stack (hx : Ok O x) {p : BitVec 64} (h : scratchRet x.m0 x.S p)
    (hlow : ¬ InRange x.lo (x.fr O - x.lo).toNat p) : ¬ x.Out O p := by
  rintro (h1 | h1 | h1 | h1)
  · exact hlow h1
  · exact hx.stackRt h h1
  · exact hx.stackJ p h (t56J h1)
  · exact hx.stackJ p h (hx.winJ h1)

/-- **A byte the claims read, outside `TABLES`' 56 bytes, is no outer memory.** -/
theorem Ok.notOut_reads (hx : Ok O x) {p : BitVec 64}
    (h : FillReads x.kind x.y x.a p) (h56 : ¬ T56 p) : ¬ x.Out O p := by
  rintro (h1 | h1 | h1 | h1)
  · exact hx.stackJ p (hx.lowStack h1) (.inr h)
  · exact hx.jRt (.inr h) h1
  · exact h56 h1
  · exact hx.winNotReads h1 h

/-- A byte of a GOT slot is no byte of a live block. -/
theorem notLine {σ : RtState} {d : DataMem} (hg : GotSlots σ d) {T : Nat} {lines : Nat → BitVec 64 × Nat}
    (hl : ∀ i < T, 0 < (lines i).2 → lineBlock (lines i) ∈ σ.live) {l : Label} (hm : l ∈ runtimeSyms)
    {j : Nat} (hj : j < 8) : ∀ i < T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 (gotAddr l + BitVec.ofNat 64 j) := by
  intro i hi hin
  by_cases h0 : (lines i).2 = 0
  · simp only [lineBlock, InRange, h0, Nat.mul_zero] at hin; omega
  · exact hg.2.1 _ (hl i hi (by omega)) l hm j hj hin

/-- **A byte of a GOT slot of the runtime is no outer memory.** -/
theorem Ok.notOut_got (hx : Ok O x) {l : Label} (hm : l ∈ runtimeSyms) {j : Nat}
    (hj : j < 8) : ¬ x.Out O (gotAddr l + BitVec.ofNat 64 j) := by
  have hg := hx.rtAt.2.2
  have offJ : ∀ p, x.J p ∨ scratchRet x.m0 x.S p → p ≠ gotAddr l + BitVec.ofNat 64 j := fun p hp e ↦
    (hx.offRt p hp).2.1 l hm j hj (inRange_one.mpr e.symm)
  rintro (h1 | h1 | h1 | h1)
  · exact offJ _ (.inr (hx.lowStack h1)) rfl
  · rcases h1 with h1 | h1 | ⟨i, hi, h1⟩
    · exact (hg.1 l hm).2.2 j hj h1
    · have := (hg.1 l hm).1.1 j hj
      rw [Option.isNone_iff_eq_none.mp h1] at this; cases this
    · exact notLine hg (fun i hi h ↦ (hx.tls i hi).2.1 h) hm hj i hi h1
  · exact offJ _ (.inl (t56J h1)) rfl
  · exact offJ _ (.inl (hx.winJ h1)) rfl

/-! ## The memory facts survive the trampoline's writes -/

/-- A byte of the claim's stack or of the windows of the height. -/
abbrev StkWin (x : Ctx) (p : BitVec 64) : Prop :=
  scratchRet x.m0 x.S p ∨ InRegions (fillColRegions x.kind x.a) p

theorem Ok.stkWin_off (hx : Ok O x) {p : BitVec 64} (h : StkWin x p) :
    OffRt x.σ0 x.T x.tbs x.off x.lines p ∧ (x.m0.dmem.get? p).isSome ∧ ¬ T56 p := by
  rcases h with h | h
  · exact ⟨hx.offRt p (.inr h), hx.stackMapped h, fun h56 ↦ hx.stackJ p h (t56J h56)⟩
  · exact ⟨hx.offRt p (.inl (hx.winJ h)), hx.jMapped (hx.winJ h), fun h56 ↦ hx.winNotReads h (.inr (.inr h56))⟩

/-- **The memory facts survive a write in the claim's stack and the windows of the height.** -/
theorem MemOk.frame (hx : Ok O x) {d d' : MachineData} (h : MemOk x d) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hW : ∀ p, W p → StkWin x p)
    (hdf : d'.df = false) : MemOk x d' := by
  have hoff : ∀ p, W p → OffRt x.σ0 x.T x.tbs x.off x.lines p ∧ (x.m0.dmem.get? p).isSome ∧ ¬ T56 p :=
    fun p hp ↦ hx.stkWin_off (hW p hp)
  have hblk : ∀ p, W p → ¬ InRegions (gPowBlocks d.dmem) p := by
    rintro p hp ⟨b, hb, hin⟩
    obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hin
    rcases hW _ hp with hs' | hw
    · exact h.off b hb j hj hs'
    · exact (gPowBlocks_live h.gp b hb j hj).2 hw
  have hT : ∀ p, T56 p → d'.dmem.get? p = d.dmem.get? p := fun p hp ↦ hs p fun hw ↦ (hoff p hw).2.2 hp
  have hg : gPowBlocks d'.dmem = gPowBlocks d.dmem := gPowBlocks_agree hT
  obtain ⟨σ, hrt, htls, hjh, hown, hlive, hnew, hfresh⟩ := h.rt
  have notOwn : ∀ p, W p → ¬ σ.own p := fun p hp ho ↦
    notRtMem (hoff p hp).1 (hoff p hp).2.1 (hown p ho)
  refine ⟨⟨σ, ⟨x.rt.inv_frame σ _ _ hrt.1 fun p hp ↦ hs p fun h ↦ notOwn p h hp,
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
      ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2 hs fun l hl i hi hw ↦
        (hoff _ hw).1.2.1 l hl i hi (inRange_one.mpr rfl)⟩,
    fun i hi ↦ ⟨(htls i hi).1.of_sameOutside hk hs fun j hj _ hw ↦ (hoff _ hw).1.2.2 i hi (.inl (by
        rw [InRange, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        simp only [scratchCellBytes] at hj ⊢
        omega)), (htls i hi).2.1, (htls i hi).2.2.1, (htls i hi).2.2.2⟩,
    fun b hb ↦ hjh b (hg ▸ hb), hown, hlive, (fun p hp ↦ by rw [hg]; exact hnew p hp), hfresh⟩,
    gPowTablesMem_agree h.gp fun p hp ↦ hs p fun hw ↦ hp.elim (fun h56 ↦ (hoff p hw).2.2 h56) (hblk p hw),
    fun hne ↦ hg.trans (h.built hne), by rw [hg]; exact h.off, hdf,
    fun hne p hp ↦ (hs p fun hw ↦ hp.elim (fun h56 ↦ (hoff p hw).2.2 h56)
      fun hb ↦ hblk p hw (by rw [h.built hne]; exact hb)).trans (h.kept hne p hp),
    fun h0 b hb ↦ h.freshB h0 b (hg ▸ hb), fun p hp hn ↦ ?_⟩
  -- the hole: a byte written was data memory at the entry
  have h0 := h.hole p hp hn
  rw [hs p fun hw ↦ by have := (hoff p hw).2.1; rw [Option.isNone_iff_eq_none.mp hn] at this; cases this]
  exact h0

omit [Kraken.Labels] in
/-- **The windows survive a write off them.** -/
theorem WinMem.frame {kind : TableKind} {a : FillArgs} {W : Nat → Nat → Prop} {dS d d' : DataMem}
    (h : WinMem kind a W dS d) {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hR : ∀ p, R p → ¬ InRegions (fillColRegions kind a) p) (hl : FillLayout kind a) : WinMem kind a W dS d' := by
  intro i hi hne o ho
  have hne' := hne
  rw [winAt_eq hi] at hne'
  rw [← h i hi hne o ho, winAt_eq hi]
  exact hs _ fun hr ↦ hR _ hr (fillColRegions_of hi hne' ho hl)

end

end

end ProverAsm.Contract.Layout.FillTramp
