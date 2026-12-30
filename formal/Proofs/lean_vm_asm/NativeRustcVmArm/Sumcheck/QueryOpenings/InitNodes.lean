module

public import NativeRustcVmArm.Sumcheck.QueryOpenings.Leaves
public import NativeRustcVmArm.Sumcheck.QueryOpenings.Rows

/-! Hash the row descriptor's leaves into the first of the two Merkle node buffers. -/

namespace NativeRustcVmArm.Sumcheck.QueryOpenings

open NativeRustcArm NativeRustcVmArm.Vm.TStateQueryOpenings
open NativeRustcVmArm.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region WordsAt)

public section

variable [Host] {a : Region} {s : TState} {Q : Array UInt64} {m0 d d' : MachineData}
  {root : RootW} {sr : TState} {rows : RowsW} {k : Nat}

private theorem keepRowsReady (h : QueryOpeningsPre a s Q m0) (hr : RowsReady a m0 root sr rows d)
    (hl : LeafEnd a m0 d d' rows) : RowsReady a m0 root sr rows d' := by
  have ht := hr.ts.footprint.1.2
  have ha := hr.ts.footprint.2.1.2
  have hm := pre_merkle h
  have hok := pre_state_ok h
  have hno : ∀ p, LeafWrites m0 p → ¬ InRange (transcript m0) tstateBytes p ∧ ¬ InRange a.addr a.size p := by
    intro p hp
    rcases hp with hs | hd | hn
    · have hstk := (leafRangeStack h hs).1
      exact ⟨fun hq ↦ leafApartPoint ht (leafFullNw h) hok.1 hq hstk,
        fun hq ↦ leafApartPoint ha (leafFullNw h) hok.2.1 hq hstk⟩
    · have hstk := inRange_frame_stack h.1.2.1 frame_le (inRange_of_off (frame_no_wrap h) (by decide) hd)
      exact ⟨fun hq ↦ leafApartPoint ht (leafFullNw h) hok.1 hq hstk,
        fun hq ↦ leafApartPoint ha (leafFullNw h) hok.2.1 hq hstk⟩
    · have hmw := inRange_of_off hm.2.1 (o := 1784) (n := 8920) (by decide) hn
      exact ⟨fun hq ↦ leafApartPoint hm.2.1 ht hm.2.2.1 hmw hq,
        fun hq ↦ leafApartPoint hm.2.1 ha hm.2.2.2.1 hmw hq⟩
  have hdigest : WordsAt d'.dmem (off (fb m0) 8)
      [root.digest[2], root.digest[1], root.digest[0], root.digest[3]] := by
    apply NativeRustcVm.BytesAt.of_sameOutside hr.digest hl.same
    intro i hi
    change i < ([root.digest[2], root.digest[1], root.digest[0], root.digest[3]].flatMap NativeRustcVm.wordBytes).length at hi
    rw [NativeRustcVm.length_wordsBytes] at hi
    change i < 32 at hi
    rw [off_add]
    exact leafNotFrame h (show 8 + i < frameBytes from Nat.lt_trans (by omega : 8 + i < 40) (by decide))
      (Or.inl (by omega))
  have h19 : d'.regs.X19 = d.regs.X19 := hl.regs .X19 (by simp [leafKeep])
  have h20 : d'.regs.X20 = d.regs.X20 := hl.regs .X20 (by simp [leafKeep])
  have h21 : d'.regs.X21 = d.regs.X21 := hl.regs .X21 (by simp [leafKeep])
  have h22 : d'.regs.X22 = d.regs.X22 := hl.regs .X22 (by simp [leafKeep])
  have h23 : d'.regs.X23 = d.regs.X23 := hl.regs .X23 (by simp [leafKeep])
  have h24 : d'.regs.X24 = d.regs.X24 := hl.regs .X24 (by simp [leafKeep])
  have h25 : d'.regs.X25 = d.regs.X25 := hl.regs .X25 (by simp [leafKeep])
  have h29 : d'.regs.X29 = d.regs.X29 := hl.regs .X29 (by simp [leafKeep])
  exact ⟨hl.body, hr.ts.frame hl.kept hno hl.same, hl.rows_at, hdigest, h19 ▸ hr.x19, h20 ▸ hr.x20,
    h21 ▸ hr.x21, h22 ▸ hr.x22, h23 ▸ hr.x23, h24 ▸ hr.x24, h25 ▸ hr.x25, h29 ▸ hr.x29, hr.width⟩

/-- The state at `b16`, including the empty-position path that skips hashing. -/
theorem initNodes_spec (hp : Placed code k)
    (hleaf : ∀ a q rows, Spec (Labels.label NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.entryLabel)
      (Keccak256WordsLeafPre a q rows) (Keccak256WordsLeafPost rows))
    (hpre : QueryOpeningsPre a s Q m0) {st : MachineState} (hr : RowsReady a m0 root sr rows st.data)
    (hpc : (st.pc = Host.addrOf (k + b13Offset) ∧ rows.positions.size ≠ 0) ∨
      (st.pc = Host.addrOf (k + b16Offset) ∧ rows.positions.size = 0)) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b16Offset) ∧
      RowsReady a m0 root sr rows u.data ∧ NodesAt u.data.dmem (leafNodes m0) (leavesOf rows)) st := by
  rcases hpc with ⟨hc, hn⟩ | ⟨hc, hz⟩
  · refine Eventually.bind (leafLoop hp hleaf hpre hc hr.body hr.rows (Nat.pos_of_ne_zero hn) hr.x20 hr.x22
      (hr.x23.trans hr.width) (by rw [hr.x24, hr.width]) hr.x25) fun u ⟨hcu, hu⟩ ↦ ?_
    exact .done _ ⟨hcu, keepRowsReady hpre hr hu, hu.nodes⟩
  · refine .done _ ⟨hc, hr, ?_⟩
    intro i hi
    rw [leavesOf_length, hz] at hi
    omega

end
end NativeRustcVmArm.Sumcheck.QueryOpenings
