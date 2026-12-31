module

public import NativeRustcVmArm.Whir.VerifyStackedOpening.Exit
public import NativeRustcVmArm.Whir.FoldRounds.Basic

namespace NativeRustcVmArm.Whir.VerifyStackedOpening

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir NativeRustcVmArm.Vm.VerifyStackedOpening
open LeanVM.Parameters

@[expose] public section

/-- The basis slice and input pointers serialized in the frame. -/
def basisWords (layout : LayoutW) (cs : Array ColumnClaimW) (m0 : MachineData) : List (Nat × UInt64) :=
  [(104, UInt64.ofBitVec (scaleAddr m0 0)), (112, (cntOf layout cs).toUInt64),
    (120, m0.regs.X1), (128, m0.regs.X3), (136, m0.regs.X4), (144, m0.regs.X5), (152, m0.regs.X6)]

/-- The accepted ladder, the serialized basis, and the complete target. -/
structure AtB33 [Labels] (a : NativeRustcVm.Region) (s : TState) (layout : LayoutW) (target : EW)
    (cs : Array ColumnClaimW) (value : EW) (ls : List Whir.Level) (m0 st : MachineData) : Prop where
  com : Common a s layout cs m0 st
  fwb : FW st.dmem m0 (basisWords layout cs m0)
  lad : Whir.ladder layout.stackLog m0.regs.X2.toNat = some ls
  len : ls.length ≤ 7
  lv : LevelsAt st.dmem (loc m0 336) ls
  cnt : NativeRustcVm.WordAt st.dmem (loc m0 504) ls.length.toUInt64
  x19 : (st.regs.getXReg .X19).toBitVec = loc m0 328
  x22 : st.regs.getXReg .X22 = layout.stackLog.toUInt64
  claim : NativeRustcVm.EWAt st.dmem (loc m0 80) (claimOf s layout target cs value)

end

public section

section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {layout : LayoutW} {target : EW}
  {coefficients point slices : Array EW} {cs : Array ColumnClaimW} {z : Array EW} {value : EW}
  {m0 : MachineData}

variable (h : Parts a s layout target coefficients point slices cs z value m0)
include h

/-- The frame's byte `o`. -/
theorem Parts.loc_toNat {o : Nat} (ho : o ≤ 608) :
    (loc m0 o).toNat = m0.regs.SP.toNat - 608 + o := by
  have hS := h.hS
  have := base_toNat (m0 := m0) (F := 608) (by omega)
  rw [NativeRustcVm.toNat_add_ofNat (by have := m0.regs.SP.toNat_lt; omega), this]

/-- A window of the frame is in the frame. -/
theorem Parts.win {o n : Nat} (hon : o + n ≤ 608) {q : BitVec 64}
    (hq : InRange (loc m0 o) n q) : InRange (base m0 608) 608 q :=
  NativeRustcVm.InRange.of_sub hq (base_noWrap (by have := h.hS; omega)) hon

/-- A window of the frame, readable in a state of the frame. -/
theorem Parts.loc_readable {O : BitVec 64 → Prop} {st : MachineData} (hf : OFr m0 O st) {o n : Nat}
    (hon : o + n ≤ 608) :
    Readable st (loc m0 o) n := by
  have hS := h.hS
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [NativeRustcVm.addr_add_add]
    exact hf.kept _ (Ring.frame_mapped h.wt.1 (by rw [stack_eq]; decide) (o + i) (by omega))
  · show (loc m0 o).toNat + n ≤ 2 ^ 64
    rw [h.loc_toNat (by omega)]
    have := m0.regs.SP.toNat_lt
    omega

/-- The read-only data for a callee, from a frame with outputs among `outsF`. -/
theorem Parts.rodataAt {O : BitVec 64 → Prop} (hO : ∀ q, O q → outsF m0 q) {st : MachineData}
    (hf : OFr m0 O st) {N' : Nat} (hle : 608 + N' ≤ verifyStackedOpeningStack) :
    RodataAt st N' := by
  have hro := h.wt.2.2.1
  refine rodataAt_callee hro hf.same (fun q hq t ↦ ?_) hf.sp h.hN (by rw [stack_eq]; decide)
    (by omega)
  rcases hq with hq | hq
  · exact rodata_not_stack hro h.hN t hq
  rcases hO q hq with hq | hq | hq
  · exact rodata_not_out h.po.2 h.po.1.2.1 t hq (hro t).2.1
  · exact rodata_not_out h.so.2 h.so.1.2.1 t hq (hro t).2.1
  · exact rodata_not_out h.wt.2.2.2.2 h.ts.footprint.1.2 t hq (hro t).2.1

/-- A window of the frame is apart from the read-only data. -/
theorem Parts.loc_rodata {o n : Nat} (hon : o + n ≤ 608) :
    NativeRustcVm.RodataApart rodataAddr (loc m0 o) n := by
  have hS := h.hS
  have hN := h.hN
  refine rodataApart_stack h.wt.2.2.1 ?_ ?_
  all_goals rw [toNat_stackBelow hN, h.loc_toNat (by omega)]
  all_goals rw [stack_eq]; omega

/-- **The frame's words** across a step writing a window of the frame above them. -/
theorem fw_win {st : MachineData} (hf : VFr m0 st) {N' o' n' : Nat}
    (hle : 608 + N' ≤ verifyStackedOpeningStack) (ho' : o' + n' ≤ 608) {d' : Mem 64}
    (hs : SameOutside st.dmem d' fun q ↦ InRange (stackBelow st N') N' q ∨ InRange (loc m0 o') n' q)
    {L : List (Nat × UInt64)} (hL : ∀ p ∈ L, p.1 + 8 ≤ o') (hw : FW st.dmem m0 L) :
    FW d' m0 L := fun o v hp ↦
  Fr.bytes_keep hf h.hN h.ctx.frame_outs hle ho'
    (NativeRustcVm.SameOutside.mono hs fun _ hq ↦ hq.elim .inl fun hq ↦ .inr (.inl hq)) (o := o)
    (bs := NativeRustcVm.wordBytes v)
    (by rw [NativeRustcVm.length_wordBytes]; have := hL _ hp; omega)
    (.inl (by rw [NativeRustcVm.length_wordBytes]; exact hL _ hp)) (hw o v hp)

/-- The batching context survives writes above the saved arguments. -/
theorem Common.win {st st' : MachineData} (hc : Common a s layout cs m0 st) (hf' : VFr m0 st')
    {N' o' n' : Nat} (hle : 608 + N' ≤ verifyStackedOpeningStack) (ho : 56 ≤ o') (ho' : o' + n' ≤ 608)
    (hs : SameOutside st.dmem st'.dmem fun q ↦ InRange (stackBelow st N') N' q ∨ InRange (loc m0 o') n' q)
    (hk : NativeRustcVm.Transcript.Keeps st.dmem st'.dmem)
    (hr : ∀ r ∈ commonRegs, st'.regs.getXReg r = st.regs.getXReg r) :
    Common a s layout cs m0 st' :=
  hc.keep (hc.toBatch.keep h hf' hle
    (NativeRustcVm.SameOutside.mono hs fun _ hq ↦ hq.elim .inl fun hq ↦ .inr (h.win ho' hq)) hk)
    (fw_win h hc.fr hle ho' hs (fun p hp ↦ by
      simp only [savedArgs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega) hc.fw) hr

/-- The finished target survives writes above its slot. -/
theorem claim_win {st : MachineData} (hf : VFr m0 st) {N' o n : Nat}
    (hle : 608 + N' ≤ verifyStackedOpeningStack) (ho : 104 ≤ o) (hon : o + n ≤ 608) {d' : Mem 64}
    (hs : SameOutside st.dmem d' fun q ↦ InRange (stackBelow st N') N' q ∨ InRange (loc m0 o) n q)
    {e : EW} (he : NativeRustcVm.EWAt st.dmem (loc m0 80) e) : NativeRustcVm.EWAt d' (loc m0 80) e :=
  Fr.bytes_keep hf h.hN h.ctx.frame_outs hle hon
    (NativeRustcVm.SameOutside.mono hs fun _ hh ↦ hh.elim .inl fun hh ↦ .inr (.inl hh))
    (by rw [NativeRustcVm.length_ewBytes]; decide)
    (.inl (by rw [NativeRustcVm.length_ewBytes]; exact ho)) he

end

/-- Bytes copied: what `memcpy` leaves at `dst` holds what was at `src`. -/
theorem bytesAt_copy {d d' : Mem 64} {src dst : BitVec 64} {n o : Nat} {bs : List UInt8}
    (hc : NativeRustcVm.BytesAt d' dst (NativeRustcArm.bytesOf d src n))
    (hb : NativeRustcVm.BytesAt d (src + BitVec.ofNat 64 o) bs) (hl : o + bs.length ≤ n) :
    NativeRustcVm.BytesAt d' (dst + BitVec.ofNat 64 o) bs := by
  intro i hi
  have := hc (o + i) (by simp [NativeRustcArm.bytesOf]; omega)
  rw [NativeRustcVm.addr_add_add, this]
  simp only [NativeRustcArm.bytesOf, List.getElem_map, List.getElem_range]
  rw [← NativeRustcVm.addr_add_add, hb i hi]
  rfl

/-- **Levels copied** by `memcpy`. -/
theorem levelsAt_copy {d d' : Mem 64} {src dst : BitVec 64} {ls : List Whir.Level}
    (hc : NativeRustcVm.BytesAt d' dst (NativeRustcArm.bytesOf d src 168)) (hl : LevelsAt d src ls)
    (hlen : ls.length ≤ 7) : LevelsAt d' dst ls := fun i hi ↦ by
  obtain ⟨h1, h2, h3, h4⟩ := hl i hi
  refine ⟨h1, h2, h3, bytesAt_copy hc h4 ?_⟩
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    NativeRustcVm.length_wordBytes, levelBytes]
  omega

end

end NativeRustcVmArm.Whir.VerifyStackedOpening
