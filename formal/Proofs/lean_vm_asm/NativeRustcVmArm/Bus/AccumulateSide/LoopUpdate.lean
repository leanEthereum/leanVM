module

public import NativeRustcVmArm.Bus.AccumulateSide.LoopKit
public import Bridge.NativeRustcVmArm.Code.Vm.FormBufAddScaled.Names

/-! The owner's form update and its exact memory footprint. -/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcArm.Sym
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm.Transcript (off)
open NativeRustcVm.Bus.AccumulateSide

public section

variable {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}

theorem blk_eq {j : Nat} (hj : j < bl.length) :
    blk (BA L rows bl) j = blockW L.tableLogHeights rows bl[j] := by
  have h := hj
  rw [← BA_size (L := L) (rows := rows)] at h
  change (BA L rows bl).getD j default = _
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]
  simp [BA]

section
variable [Labels] {m0 : MachineData} {Fm : Array (Array FormW)} {SL : BusLayoutW}

theorem blockOwner (h : Pre L rows bl Fm SL m0) {j : Nat} (hj : j < bl.length) :
    (blk (BA L rows bl) j).owner < 6 := by
  rw [blk_eq hj]
  change bl[j].owner < 6
  simpa only [nTables_eq_six] using (h.bown bl[j] (List.getElem_mem hj)).1

/-- The selected form's offset in the forms matrix. -/
abbrev slotOff (m0 : MachineData) (o : Nat) : Nat := formBufBytes * (3 * o + m0.regs.X3.toNat)

/-- The selected form's complete buffer lies in the forms allocation. -/
theorem slot_within (h : Pre L rows bl Fm SL m0) {o : Nat} (ho : o < 6) :
    slotOff m0 o + formBufBytes ≤ formsBytes := by
  have hs := h.side
  rw [slotOff, formsBytes, nTables_eq_six, show formBufBytes = lit% formBufBytes by decide]
  omega

theorem slot_ok (h : Pre L rows bl Fm SL m0) {o : Nat} (ho : o < 6) :
    InOk m0 (off m0.regs.X1.toBitVec (slotOff m0 o)) formBufBytes N :=
  InOk.sub ((h.outputOk (m0.regs.X1.toBitVec, formsBytes) (by simp [written])).1)
    (slot_within h ho) (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (slot_within h ho))

/-- Writes to that slot belong to the forms output, not the scratch output. -/
theorem slot_out (h : Pre L rows bl Fm SL m0) {o : Nat} (ho : o < 6) {q : BitVec 64}
    (hq : InRange (off m0.regs.X1.toBitVec (slotOff m0 o)) formBufBytes q) : outs m0 q :=
  .inl (NativeRustcVm.InRange.of_sub hq
    ((h.outputOk (m0.regs.X1.toBitVec, formsBytes) (by simp [written])).1.1.2) (slot_within h ho))

/-- The owner's form after one turn. -/
theorem slot_next (h : Pre L rows bl Fm SL m0) {j : Nat} (hj : j < bl.length) :
    slotOf (sta SL m0 (BA L rows bl) Fm (j + 1)).1 (blk (BA L rows bl) j).owner m0.regs.X3.toNat =
      (slotOf (sta SL m0 (BA L rows bl) Fm j).1 (blk (BA L rows bl) j).owner m0.regs.X3.toNat).addScaled
        (gf m0 (BA L rows bl) j) (tsl SL m0 j) := by
  have ho := blockOwner h hj
  obtain ⟨hs, hr⟩ := sta_shape h j
  have ho' : (blk (BA L rows bl) j).owner < (sta SL m0 (BA L rows bl) Fm j).1.size := by omega
  have hrow : ((sta SL m0 (BA L rows bl) Fm j).1.getD (blk (BA L rows bl) j).owner #[]).size = 3 := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ho', Option.getD_some]
    exact hr _ ho'
  change slotOf (stAt Fm m0.regs.X3.toNat (BA L rows bl) SL (wA m0) (betaA m0) (ptA m0) (j + 1)).1 _ _ = _
  rw [stAt_succ]
  change slotOf ((sta SL m0 (BA L rows bl) Fm j).1.modify (blk (BA L rows bl) j).owner
    fun row ↦ row.modify m0.regs.X3.toNat fun f ↦ f.addScaled (gf m0 (BA L rows bl) j) (tsl SL m0 j)) _ _ = _
  rw [slotOf_modify, ite_eq_left ⟨rfl, rfl, ho', by rw [hrow]; exact h.side⟩]

/-- The form update fits because the final accumulated forms fit. -/
theorem add_scaled_fits (h : Pre L rows bl Fm SL m0) {j : Nat} (hj : j < bl.length) :
    ((slotOf (sta SL m0 (BA L rows bl) Fm j).1 (blk (BA L rows bl) j).owner m0.regs.X3.toNat).addScaled
      (gf m0 (BA L rows bl) j) (tsl SL m0 j)).size ≤ formCap := by
  rw [← slot_next h hj]
  exact slot_fits h (by omega) (blockOwner h hj) h.side

/-- A table word read in the current body state is the word of the named rodata table. -/
theorem table_word (h : Pre L rows bl Fm SL m0) {m : MachineData}
    (hfr : Fr m0 F N slots keep (outs m0) m) {o c : Nat} (ho : o < 6) (hc : c < 4) :
    NativeRustcVm.wordOf m.dmem (off (rodataAddr .tables) (32 * o + 8 * c)) =
      NativeRustcVm.Tables.TableTerms.tablesWords.getD (4 * o + c) 0 := by
  have hR := callee_rodata h hfr (N' := 0) (by decide)
  have hb := (hR .tables).1
  rw [NativeRustcVm.Tables.TableTerms.tables_bytes] at hb
  have hw : NativeRustcVm.WordsAt m.dmem (rodataAddr .tables)
      NativeRustcVm.Tables.TableTerms.tablesWords := hb
  have hi : 4 * o + c < NativeRustcVm.Tables.TableTerms.tablesWords.length := by
    rw [NativeRustcVm.Tables.TableTerms.tablesWords_length]
    omega
  rw [show 32 * o + 8 * c = 8 * (4 * o + c) by omega]
  rw [NativeRustcVm.wordOf_of_wordAt (hw.getElem hi), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

end

section
variable [Host] {m0 : MachineData} {Fm : Array (Array FormW)} {SL : BusLayoutW}

/-- The slot update consumes the selector by pointer. Only the selected FormBuf is written,
and the caller's scratch remains available for the following padding evaluation. -/
theorem St.addScaledCall (h : Pre L rows bl Fm SL m0) {j : Nat} (hj : j < bl.length)
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    {V : Nat → UInt64} {D : List (Sym × Nat)} (hst : St m0 V D st.data)
    (hD : D.all (fun loc ↦ callOk 0 0 loc.1) = true)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.FormBufAddScaled.entryLabel ∧
      retOf st.data = next)
    (has : ∀ f g, Spec (Labels.label NativeRustcVmArm.Vm.FormBufAddScaled.entryLabel)
      (FormBufAddScaledPre f g) (FormBufAddScaledPost f g))
    (h0 : st.data.regs.X0.toBitVec =
      off m0.regs.X1.toBitVec (slotOff m0 (blk (BA L rows bl) j).owner))
    (hsel : NativeRustcVm.EWAt st.data.dmem st.data.regs.X3.toBitVec (tsl SL m0 j))
    (hg : FormBufAt st.data.dmem m0.regs.X2.toBitVec (gf m0 (BA L rows bl) j))
    (hG : FormsAt st.data.dmem m0.regs.X1.toBitVec (sta SL m0 (BA L rows bl) Fm j).1)
    (hpre : FormBufAddScaledPre
      (slotOf (sta SL m0 (BA L rows bl) Fm j).1 (blk (BA L rows bl) j).owner m0.regs.X3.toNat)
      (gf m0 (BA L rows bl) j) st.data)
    (cont : ∀ m', St m0 V D m' → m'.regs.X0 = 1 →
      FormBufAt m'.dmem m0.regs.X2.toBitVec (gf m0 (BA L rows bl) j) →
      FormsAt m'.dmem m0.regs.X1.toBitVec (sta SL m0 (BA L rows bl) Fm (j + 1)).1 →
      Changes st.data m' formBufAddScaledStack
        (off m0.regs.X1.toBitVec (slotOff m0 (blk (BA L rows bl) j).owner)) formBufBytes →
      Eventually (step1 Host.exe) R ⟨m', next⟩) :
    Eventually (step1 Host.exe) R st := by
  let o := (blk (BA L rows bl) j).owner
  let G := (sta SL m0 (BA L rows bl) Fm j).1
  let other := gf m0 (BA L rows bl) j
  let side := m0.regs.X3.toNat
  let dst := off m0.regs.X1.toBitVec (slotOff m0 o)
  have hdst : st.data.regs.X0.toBitVec = dst := h0
  let f := slotOf G o side
  have ho : o < 6 := blockOwner h hj
  have ho' : o < G.size := by rw [hG.size, nTables_eq_six]; exact ho
  have hside : side < G[o].size := by rw [hG.row_size o ho']; exact h.side
  have hfit : (f.addScaled other (tsl SL m0 j)).size ≤ formCap := add_scaled_fits h hj
  have hforms := (h.outputOk (m0.regs.X1.toBitVec, formsBytes) (by simp [written])).1
  have hs := (h.outputOk (m0.regs.X2.toBitVec, formBufBytes) (by simp [written])).1
  have hap : Apart m0.regs.X1.toBitVec formsBytes m0.regs.X2.toBitVec formBufBytes := by
    have ht := (List.pairwise_cons.mp h.outputApart).2
    exact (List.pairwise_cons.mp ht).1 (m0.regs.X2.toBitVec, formBufBytes) (by simp)
  refine St.call h hst le_as (lo := 0) (n := 0) (by decide) hD (has f other) hpc hpre ?_
    fun m' hm' hq _ ↦ ?_
  · intro m' hq
    have hc : Changes st.data m' formBufAddScaledStack dst formBufBytes := by
      rw [← hdst]
      exact hq.2.1
    exact ⟨NativeRustcVm.SameOutside.mono hc fun _ he ↦
      he.elim (fun hq' ↦ .inr (.inr (slot_out h ho hq'))) .inl, hq.2.2⟩
  · have hc : Changes st.data m' formBufAddScaledStack dst formBufBytes := by
      rw [← hdst]
      exact hq.2.1
    have hr := hq.1
    rw [NativeRustcVm.ewOf_of_ewAt hsel, ite_eq_left hfit, h0] at hr
    have hstack := Bus.Fr.offStack hst.fr h.stack hforms.2 le_as
    have hstackScratch := Bus.Fr.offStack hst.fr h.stack hs.2 le_as
    have hnstack := Bus.stack_noWrap (hst.fr.stackOk h.stack (by decide) le_as)
    have hg' := NativeRustcVm.Tables.FormBufAt.of_same hg (Same.of_sameOutside hc fun i hi hq' ↦ by
      rcases hq' with hq' | hq'
      · exact not_inRange_of_apart (NativeRustcVm.Apart.symm hap) hs.1.2 hforms.1.2 hi
          (NativeRustcVm.InRange.of_sub hq' hforms.1.2 (slot_within h ho))
      · exact not_inRange_of_apart hstackScratch hs.1.2 hnstack hi hq')
    have hbuf := hr.2
    change FormBufAt m'.dmem dst (f.addScaled other (tsl SL m0 j)) at hbuf
    dsimp only [f] at hbuf
    rw [slotOf_eq ho' hside] at hbuf
    have hG' := FormsAt.modify hG ho' hside (fun f ↦ f.addScaled other (tsl SL m0 j)) hbuf
      hforms.1.2 hc fun _ hi ↦ not_inRange_of_apart hstack hforms.1.2 hnstack hi
    refine cont m' hm' hr.1 hg' ?_ hc
    change FormsAt m'.dmem _ (stAt Fm side (BA L rows bl) SL (wA m0) (betaA m0) (ptA m0) (j + 1)).1
    rw [stAt_succ]
    exact hG'

end

end
end NativeRustcVmArm.Bus.AccumulateSide
