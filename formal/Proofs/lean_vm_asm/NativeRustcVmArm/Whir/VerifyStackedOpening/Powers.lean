module

public import NativeRustcVmArm.Whir.VerifyStackedOpening.Sample

/-!
# `verify_stacked_opening`: the scales, the first term

`b11` stores the count at the scales and calls `powers` on the challenge into them; `b12`
reads the count back, `b13` the first scale, `b15` the ring switch's target and calls `EW::mul`:
the first term of the batched target. `b16` starts the target's loop over the claims at
`.LVerifyStackedOpening_17` (`b22`, `Tgt 0`), or with no claim goes to
`.LVerifyStackedOpening_21` (`b26`, `AtB26`) (`powers_step`). `Common`: what holds from there
to the ladder.
-/

namespace NativeRustcVmArm.Whir.VerifyStackedOpening

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir NativeRustcVmArm.Vm.VerifyStackedOpening

@[expose] public section

/-- The count of the stack claims. -/
abbrev cntOf (layout : LayoutW) (cs : Array ColumnClaimW) : Nat := placedOf layout cs cs.size + 2

/-- The scales. -/
abbrev scalesOf (s : TState) (layout : LayoutW) (cs : Array ColumnClaimW) : Array EW :=
  powers (sq s).1 (cntOf layout cs)

/-- The caller arguments saved before the first weighted product. -/
abbrev savedArgs (m0 : MachineData) : List (Nat × UInt64) :=
  [(8, m0.regs.X0), (16, m0.regs.X3), (24, m0.regs.X4), (32, m0.regs.X5),
    (40, m0.regs.X6), (48, m0.regs.X2)]

/-- The powers and the transcript after batching. -/
structure Batch [Kraken.Labels] (a : NativeRustcVm.Region) (s : TState) (layout : LayoutW) (cs : Array ColumnClaimW)
    (m0 st : MachineData) : Prop where
  fr : VFr m0 st
  ts : TStateAt st.dmem (tA m0) a (sq s).2
  scw : NativeRustcVm.WordAt st.dmem (scA m0) (cntOf layout cs).toUInt64
  scs : NativeRustcVm.EWsAt st.dmem (scA m0 + BitVec.ofNat 64 8) (scalesOf s layout cs).toList

/-- The common data kept during the accumulation. -/
structure Common [Kraken.Labels] (a : NativeRustcVm.Region) (s : TState) (layout : LayoutW) (cs : Array ColumnClaimW)
    (m0 st : MachineData) : Prop extends Batch a s layout cs m0 st where
  fw : FW st.dmem m0 (savedArgs m0)
  x23 : st.regs.getXReg .X23 = m0.regs.X1
  x20 : (st.regs.getXReg .X20).toBitVec = scA m0 + BitVec.ofNat 64 8
  x26 : st.regs.getXReg .X26 = (cntOf layout cs).toUInt64

/-- A scale or the one-past-end pointer, in the loop and the OOD tail. -/
abbrev scaleAddr (m0 : MachineData) (i : Nat) : BitVec 64 := scA m0 + BitVec.ofNat 64 (8 + 24 * i)

abbrev scaleAt (s : TState) (layout : LayoutW) (cs : Array ColumnClaimW) (i : Nat) : EW :=
  (scalesOf s layout cs).getD i 0

/-- The weighted value of the ring target and the first i column claims. -/
abbrev accOf (s : TState) (layout : LayoutW) (target : EW) (cs : Array ColumnClaimW) (value : EW)
    (i : Nat) : EW := dotL ((scalesOf s layout cs).toList.take (1 + placedOf layout cs i))
      ((valsOf layout target cs value).take (1 + placedOf layout cs i))

/-- The three limbs of the accumulator. -/
abbrev accReg (st : MachineData) : EW :=
  ⟨st.regs.getXReg .X29, st.regs.getXReg .X24, st.regs.getXReg .X19⟩

/-- The target computation after the first i column claims. -/
structure Acc [Kraken.Labels] (a : NativeRustcVm.Region) (s : TState) (layout : LayoutW) (target : EW)
    (cs : Array ColumnClaimW) (value : EW) (m0 : MachineData) (i : Nat) (st : MachineData) : Prop where
  com : Common a s layout cs m0 st
  x27 : (st.regs.getXReg .X27).toBitVec = scaleAddr m0 (1 + placedOf layout cs i)
  x21 : (st.regs.getXReg .X21).toBitVec = scaleAddr m0 (cntOf layout cs)
  acc : accReg st = accOf s layout target cs value i
  accAt : NativeRustcVm.EWAt st.dmem (loc m0 80) (accOf s layout target cs value i)

/-- The accumulation loop at its head, before claim i. -/
structure Tgt [Kraken.Labels] (a : NativeRustcVm.Region) (s : TState) (layout : LayoutW) (target : EW)
    (cs : Array ColumnClaimW) (value : EW) (m0 : MachineData) (i : Nat) (st : MachineData) : Prop
    extends Acc a s layout target cs value m0 i st where
  hi : i < cs.size
  x28 : (st.regs.getXReg .X28).toBitVec = m0.regs.X5.toBitVec + BitVec.ofNat 64 (8 + 904 * i)
  x25 : st.regs.getXReg .X25 = (904 * (cs.size - i)).toUInt64
  x22 : (st.regs.getXReg .X22).toBitVec = m0.regs.X1.toBitVec + BitVec.ofNat 64 128

/-- The column accumulation is complete; the last scale is for the OOD claim. -/
abbrev AtB27 [Kraken.Labels] (a : NativeRustcVm.Region) (s : TState) (layout : LayoutW) (target : EW)
    (cs : Array ColumnClaimW) (value : EW) (m0 st : MachineData) : Prop :=
  Acc a s layout target cs value m0 cs.size st

end

public section

theorem size_scalesOf (s : TState) (layout : LayoutW) (cs : Array ColumnClaimW) :
    (scalesOf s layout cs).size = cntOf layout cs := by
  unfold scalesOf powers
  generalize (sq s).1 = b
  suffices ∀ n (acc : Array EW × EW), ((List.range n).foldl (fun (acc : Array EW × EW) _ ↦
      (acc.1.push acc.2, acc.2 * b)) acc).1.size = acc.1.size + n from by
    simpa using this _ (#[], 1)
  intro n
  induction n with
  | zero => intro acc; simp
  | succ n ih => intro acc; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                 simp [ih]; omega

section
variable [Kraken.Labels] {a : NativeRustcVm.Region} {s : TState} {layout : LayoutW} {target : EW}
  {coefficients point slices : Array EW} {cs : Array ColumnClaimW} {z : Array EW} {value : EW}
  {m0 : MachineData}

omit [Kraken.Labels] in
theorem cnt_bounds (hcs : cs.size ≤ 160) : 2 ≤ cntOf layout cs ∧ cntOf layout cs ≤ 162 := by
  have := (placedOf_le_self (layout := layout) (cs := cs) cs.size).trans hcs
  unfold cntOf; omega

/-- Powers and their count are unchanged by a write to the frame or below it. -/
theorem Batch.keep {st st' : MachineData} (hb : Batch a s layout cs m0 st)
    (h : Parts a s layout target coefficients point slices cs z value m0) (hf' : VFr m0 st')
    {N' : Nat} (hle : 560 + N' ≤ verifyStackedOpeningStack)
    (hs : SameOutside st.dmem st'.dmem fun q ↦ InRange (stackBelow st N') N' q ∨
      InRange (base m0 560) 560 q) (hk : NativeRustcVm.Transcript.Keeps st.dmem st'.dmem) :
    Batch a s layout cs m0 st' := by
  have hbnd := cnt_bounds (layout := layout) h.cl.len_le
  have hscb : scalesBytes = 3896 := rfl
  refine ⟨hf', hb.ts.frame hk (fun q hq ↦ ?_) hs, ?_, ?_⟩
  · rcases hq with hq | hq
    · have htok := h.ctx.tstateOk hb.fr hle
      have hN := h.hN
      have hn : NoWrap (stackBelow st N') N' := by
        rw [stackBelow_eq hb.fr.sp (by omega)]
        exact NativeRustcVm.NoWrap.mono (base_noWrap (m0 := m0) (F := 560 + N') (by omega)) (by omega)
      exact ⟨fun ht ↦ NativeRustcVm.Apart.not_inRange htok.1 h.ts.footprint.1.2 hn ht hq,
        fun hd ↦ NativeRustcVm.Apart.not_inRange htok.2.1 h.ts.footprint.2.1.2 hn hd hq⟩
    · exact h.frame_not_t hq
  · have := h.sc_keep hb.fr hle (o := 0) (bs := NativeRustcVm.wordBytes (cntOf layout cs).toUInt64)
      hs (by rw [NativeRustcVm.length_wordBytes, hscb]; decide)
      (by rw [NativeRustcVm.length_wordBytes]; decide)
      (by rw [NativeRustcVm.addr_add_zero]; exact hb.scw)
    rwa [NativeRustcVm.addr_add_zero] at this
  · exact h.sc_keep hb.fr hle (o := 8) hs
      (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, size_scalesOf, hscb]; omega)
      (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, size_scalesOf]; omega) hb.scs

/-- Read the i-th power. -/
theorem Batch.scale {st : MachineData} (hb : Batch a s layout cs m0 st) {i : Nat}
    (hi : i < cntOf layout cs) : NativeRustcVm.EWAt st.dmem (scaleAddr m0 i) (scaleAt s layout cs i) := by
  have hlist : i < (scalesOf s layout cs).toList.length := by simpa [size_scalesOf] using hi
  have harray : i < (scalesOf s layout cs).size := by simpa [size_scalesOf] using hi
  have he := NativeRustcVm.ewsAt_getElem hb.scs hlist
  rw [NativeRustcVm.addr_add_add] at he
  simp only [scaleAt, Array.getD, harray, ↓reduceDIte]
  rwa [Array.getElem_toList] at he

abbrev commonRegs : List XReg := [.X20, .X23, .X26]

/-- Keep the batching inputs across a step preserving the argument slots and registers. -/
theorem Common.keep {st st' : MachineData} (hc : Common a s layout cs m0 st)
    (hb : Batch a s layout cs m0 st') (hw : FW st'.dmem m0 (savedArgs m0))
    (hk : ∀ r ∈ commonRegs, st'.regs.getXReg r = st.regs.getXReg r) :
    Common a s layout cs m0 st' :=
  ⟨hb, hw, (hk .X23 (by simp [commonRegs])).trans hc.x23,
    (hk .X20 (by simp [commonRegs])) ▸ hc.x20, (hk .X26 (by simp [commonRegs])).trans hc.x26⟩

/-- Keep the batching inputs across a read-only block. -/
theorem Common.same {st st' : MachineData} (hc : Common a s layout cs m0 st) (hf : VFr m0 st')
    (hd : st'.dmem = st.dmem)
    (hk : ∀ r ∈ commonRegs, st'.regs.getXReg r = st.regs.getXReg r) :
    Common a s layout cs m0 st' :=
  hc.keep ⟨hf, hd ▸ hc.ts, hd ▸ hc.scw, hd ▸ hc.scs⟩ (hd ▸ hc.fw) hk

/-- Keep the batching inputs through a multiplication in scratch. -/
theorem Common.call (h : Parts a s layout target coefficients point slices cs z value m0)
    {st st' : MachineData} (hc : Common a s layout cs m0 st) (hf' : VFr m0 st') {o : Nat}
    (ho : o + 24 ≤ 560) (hoa : 56 ≤ o)
    (hs : SameOutside st.dmem st'.dmem (fun q ↦ InRange (stackBelow st ewMulStack) ewMulStack q ∨
      InRange (loc m0 o) 24 q)) (hk : NativeRustcVm.Transcript.Keeps st.dmem st'.dmem)
    (hcs : ∀ r, calleeSaved r = true → st'.regs.getXReg r = st.regs.getXReg r) :
    Common a s layout cs m0 st' := by
  have hle : 560 + ewMulStack ≤ verifyStackedOpeningStack := by rw [stack_eq]; decide
  refine hc.keep (hc.toBatch.keep h hf' hle (NativeRustcVm.SameOutside.mono hs fun _ hq ↦
    hq.elim .inl (fun hq ↦ .inr (NativeRustcVm.InRange.of_sub hq (base_noWrap (by have := h.hS; omega)) ho))) hk)
    (fun p v hp ↦ ?_) (fun r hr ↦ hcs _ (by
      simp only [commonRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl))
  have hp8 : p + 8 ≤ 56 := by simp [savedArgs] at hp; rcases hp with h | h | h | h | h | h <;> omega
  exact Fr.bytes_keep hc.fr h.hN h.ctx.frame_outs hle ho
    (NativeRustcVm.SameOutside.mono hs fun _ hr ↦ hr.elim .inl (fun hq ↦ .inr (.inl hq)))
    (by rw [NativeRustcVm.length_wordBytes]; omega)
    (.inl (by rw [NativeRustcVm.length_wordBytes]; omega)) (hc.fw p v hp)

end

end

end NativeRustcVmArm.Whir.VerifyStackedOpening
