module

public import NativeRustcVmArm.Sumcheck.QueryOpenings.Leaves.Store
import NativeRustcVmArm.Field.LinSound

/-! Hash the leaves in ascending position order before climbing the Merkle levels. -/

namespace NativeRustcVmArm.Sumcheck.QueryOpenings

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateQueryOpenings
open NativeRustcVmArm.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region)

@[expose] public section

/-- The state at `b18`, with every node in the first array and the rows still in place. -/
structure LeafEnd (a : Region) (m0 d d' : MachineData) (rows : RowsW) : Prop where
  body : BodyAt m0 d'
  rows_at : RowsAt d'.dmem (rowDesc m0) a (merkle m0) rows
  nodes : NodesAt d'.dmem (leafNodes m0) (leavesOf rows)
  regs : ∀ r ∈ leafKeep, d'.regs.getXReg r = d.regs.getXReg r
  same : SameOutside d.dmem d'.dmem (LeafWrites m0)
  kept : Kept d.dmem d'.dmem

end

public section

theorem leavesOf_length (rows : RowsW) : (leavesOf rows).length = rows.positions.size := by
  simp [leavesOf]

private theorem leavesOf_at (rows : RowsW) {i : Nat} (hi : i < rows.positions.size) :
    (leavesOf rows)[i]'(by rwa [leavesOf_length]) = ⟨rows.positions[i], hashWords (rows.leafAt i)⟩ := by
  simp [leavesOf]

private theorem nodes_take_succ {d : DataMem} {b : BitVec 64} {ns : List NodeW} {i : Nat}
    (hi : i < ns.length) (h : NodesAt d b (ns.take i))
    (hn : NodeAt d (off b (nodeBytes * i)) ns[i]) : NodesAt d b (ns.take (i + 1)) := by
  intro j hj
  rw [List.length_take] at hj
  by_cases hj' : j < i
  · have hh := h j (by rw [List.length_take]; omega)
    simpa only [List.getElem_take] using hh
  · have he : j = i := by omega
    subst j
    simpa only [List.getElem_take] using hn

variable [Host] {c : Nat} {a : Region} {s : TState} {Q : Array UInt64} {m0 : MachineData}

private theorem node_kept (h : QueryOpeningsPre a s Q m0) {d d' d'' : MachineData} {i j : Nat}
    (hi : i < 226) (hj : j < i)
    (hHash : SameOutside d.dmem d'.dmem (fun p ↦
      InRange (leafStackBase m0) keccak256WordsLeafStack p ∨ InRange (leafDigest m0) 32 p))
    (hStore : SameOutside d'.dmem d''.dmem (InRange (leafSlot m0 i) 40)) {node : NodeW}
    (hn : NodeAt d.dmem (leafSlot m0 j) node) : NodeAt d''.dmem (leafSlot m0 j) node := by
  have hm := pre_merkle h
  have ha := hm.2.2.2.2.1
  have hN : NoWrap (leafNodes m0) 9040 := leafNwOff hm.2.1 (by native_decide) (by native_decide)
  have keep : ∀ o < 40, d''.dmem.get? (off (leafSlot m0 j) o) = d.dmem.get? (off (leafSlot m0 j) o) := by
    intro o ho
    have hin : InRange (leafSlot m0 j) 40 (off (leafSlot m0 j) o) := inRange_off_self ho (by native_decide)
    have hinM := inRange_of_off hm.2.1 (o := 1808) (n := 9040) (by native_decide)
      (inRange_of_off hN (o := 40 * j) (n := 40) (by omega) hin)
    refine (hStore _ ?_).trans (hHash _ ?_)
    · intro hh
      change NativeRustcVm.InRange (off (leafNodes m0) (40 * i)) 40 (off (off (leafNodes m0) (40 * j)) o) at hh
      have he : off (off (leafNodes m0) (40 * j)) o = off (leafNodes m0) (40 * j + o) := off_off _ _ _
      rw [he, inRange_off_iff (by omega) (by omega)] at hh
      omega
    · rintro (hh | hh)
      · exact leafApartPoint hm.2.1 (leafFullNw h) ha hinM (leafRangeStack h hh).1
      · have ht := inRange_of_off (frame_no_wrap h) (o := 80) (n := 32) (by native_decide) hh
        exact leafApartPoint hm.2.1 (leafFullNw h) ha hinM (inRange_frame_stack h.1.2.1 frame_le ht)
  refine ⟨bytesAt_congr hn.1 (fun j hj ↦ keep j (by rw [NativeRustcVm.length_wordBytes] at hj; omega)), ?_⟩
  refine bytesAt_congr hn.2 fun j hj ↦ ?_
  rw [length_flatMap_wordBytes, Vector.length_toList] at hj
  rw [off_add]
  exact keep _ (by omega)

private theorem loopFrom (hp : Placed code c)
    (hleaf : ∀ a q rows, Spec (Labels.label NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.entryLabel)
      (Keccak256WordsLeafPre a q rows) (Keccak256WordsLeafPost rows))
    (h : QueryOpeningsPre a s Q m0) {st : MachineState} (hpc : st.pc = Host.addrOf (c + b16Offset))
    (hb : BodyAt m0 st.data) {rows : RowsW} (hr : RowsAt st.data.dmem (rowDesc m0) a (merkle m0) rows)
    {i : Nat} (hi : i < rows.positions.size)
    (h4 : st.data.regs.X4.toBitVec = BitVec.ofNat 64 i) (h20 : st.data.regs.X20.toNat = rows.positions.size)
    (h21 : st.data.regs.X21.toNat = rows.zeros + rows.row)
    (h22 : st.data.regs.X22.toNat = 8 * (rows.zeros + rows.row))
    (h23 : st.data.regs.X23.toBitVec = leafNodes m0)
    (h24 : st.data.regs.X24.toBitVec = off (leafSlot m0 i) 8)
    (hn : NodesAt st.data.dmem (leafNodes m0) ((leavesOf rows).take i)) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (c + b18Offset) ∧ LeafEnd a m0 st.data u.data rows) st := by
  have hcap : rows.positions.size ≤ queryCap := by simpa only [Array.length_toList] using hr.positions.1
  have hiCap : i < 226 := lt_of_lt_of_le hi hcap
  refine hashLeaf hp hleaf h hpc hb hr hi h4 h21 h22 h23 fun st1 hpc1 hh ↦ ?_
  have h20' : st1.data.regs.X20.toNat = rows.positions.size := by
    rw [show st1.data.regs.X20 = st.data.regs.X20 from hh.regs .X20 (by simp)]; exact h20
  have h24' : st1.data.regs.X24.toBitVec = off (leafSlot m0 i) 8 := by
    rw [show st1.data.regs.X24 = st.data.regs.X24 from hh.regs .X24 (by simp)]; exact h24
  refine storeLeaf hp h hpc1 hh.body hi hcap h20' h24' hh.nextIndex
    (node := ⟨rows.positions[i], hashWords (rows.leafAt i)⟩) hh.keyWord hh.digest fun st2 hpc2 hw ↦ ?_
  have hregs : ∀ r ∈ leafKeep ++ [.X22], st2.data.regs.getXReg r = st.data.regs.getXReg r := by
    intro r hr
    refine (hw.regs r hr).trans (hh.regs r ?_)
    rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_left _ hr
    · simp only [List.mem_singleton] at hr; subst r; simp
  have hs : SameOutside st.data.dmem st2.data.dmem (LeafWrites m0) := by
    have hN : NoWrap (leafNodes m0) 9040 := leafNwOff (pre_merkle h).2.1 (by native_decide) (by native_decide)
    refine (NativeRustcVm.SameOutside.trans hh.same hw.same).mono fun p hq ↦ ?_
    rcases hq with (h' | h') | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (inRange_of_off hN (o := 40 * i) (n := 40) (by omega) h'))
  have hr2 := rows_leaf_keep h hs hr
  have hk2 := kept_trans hh.kept hw.kept
  have hpfx : NodesAt st2.data.dmem (leafNodes m0) ((leavesOf rows).take i) := by
    intro j hj
    have hji : j < i := by rw [List.length_take] at hj; omega
    exact node_kept h hiCap hji hh.same hw.same (hn j hj)
  have hlen : i < (leavesOf rows).length := by rwa [leavesOf_length]
  have hn2 : NodesAt st2.data.dmem (leafNodes m0) ((leavesOf rows).take (i + 1)) :=
    nodes_take_succ hlen hpfx (by rw [leavesOf_at rows hi]; exact hw.node_at)
  by_cases he : i + 1 = rows.positions.size
  · rw [ite_eq_left he] at hpc2
    rw [he, ← leavesOf_length, List.take_length] at hn2
    exact Eventually.done _ ⟨hpc2, hw.body, hr2, hn2, fun r hr ↦ hregs r (List.mem_append_left _ hr), hs, hk2⟩
  · rw [ite_eq_right he] at hpc2
    have ho := loopFrom hp hleaf h hpc2 hw.body hr2 (i := i + 1) (by omega)
      hw.index (by rw [show st2.data.regs.X20 = st.data.regs.X20 from hregs .X20 (by simp)]; exact h20)
      (by rw [show st2.data.regs.X21 = st.data.regs.X21 from hregs .X21 (by simp)]; exact h21)
      (by rw [show st2.data.regs.X22 = st.data.regs.X22 from hregs .X22 (by simp)]; exact h22)
      (by rw [show st2.data.regs.X23 = st.data.regs.X23 from hregs .X23 (by simp)]; exact h23) hw.next hn2
    exact Eventually.mono ho fun u ⟨hu, hf⟩ ↦ ⟨hu, hf.body, hf.rows_at, hf.nodes,
      fun r hr ↦ (hf.regs r hr).trans (hregs r (List.mem_append_left _ hr)),
      (NativeRustcVm.SameOutside.trans hs hf.same).mono (fun _ hx ↦ hx.elim id id), kept_trans hk2 hf.kept⟩
termination_by rows.positions.size - i
decreasing_by omega

/-- Starting at `b15` with at least one position, the leaf loop reaches `b18` with every leaf node. -/
theorem leafLoop (hp : Placed code c)
    (hleaf : ∀ a q rows, Spec (Labels.label NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.entryLabel)
      (Keccak256WordsLeafPre a q rows) (Keccak256WordsLeafPost rows))
    (h : QueryOpeningsPre a s Q m0) {st : MachineState} (hpc : st.pc = Host.addrOf (c + b15Offset))
    (hb : BodyAt m0 st.data) {rows : RowsW} (hr : RowsAt st.data.dmem (rowDesc m0) a (merkle m0) rows)
    (hnonempty : 0 < rows.positions.size) (h19 : st.data.regs.X19.toBitVec = merkle m0)
    (h20 : st.data.regs.X20.toNat = rows.positions.size) (h21 : st.data.regs.X21.toNat = rows.zeros + rows.row)
    (h23 : st.data.regs.X23.toBitVec = leafNodes m0) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (c + b18Offset) ∧ LeafEnd a m0 st.data u.data rows) st := by
  let e := Env.ofMachine st.data []
  have hwf : e.WF := Env.wf_nil _ _
  have hm : Match e regsS st.data := match_ofMachine trivial rfl trivial trivial trivial trivial
  refine exec_at (infix_of b15_in_code (by simp [b15]) hp) exit_b15 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmem, hsp, hregs, h4, h22, h24⟩ := ok_b15
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmem
  have hs : st1.data.regs.SP.toBitVec = st.data.regs.SP.toBitVec := by rw [hm1.sp, hsp]; rfl
  have hb1 : BodyAt m0 st1.data :=
    ⟨⟨hs.trans hb.frame.sp, fun p hp ↦ hd ▸ hb.frame.slot p hp, hd ▸ hb.frame.kept,
      fun r hr hnot ↦ by
        have hall : ∀ r ∈ NativeRustcVmArm.Top.calleeRegs, slots.any (·.2 == r) = true := by native_decide
        have hbad : false = true := hnot.symm.trans (hall r (NativeRustcVmArm.Top.mem_calleeRegs hr))
        cases hbad⟩,
      hd ▸ hb.same⟩
  have h22' : st1.data.regs.X22.toNat = 8 * (rows.zeros + rows.row) := by
    have hh := hm1.regs _ _ h22
    simp only [Sym.eval] at hh
    rw [← UInt64.toNat_toBitVec, show st1.data.regs.X22.toBitVec =
        UnOp.apply (.ubfm 61 60) .W64 st.data.regs.X21.toBitVec from hh,
      NativeRustcVmArm.Field.Lin.ubfm_lsl _ (by native_decide) (by native_decide), BitVec.toNat_shiftLeft,
      UInt64.toNat_toBitVec, h21, Nat.shiftLeft_eq, show (2 : Nat) ^ (64 - 61) = 8 from rfl]
    have := hr.width_le
    have hmax : maxLeafWords = 64 := rfl
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have h24' : st1.data.regs.X24.toBitVec = off (leafSlot m0 0) 8 := by
    have he := hm1.regs _ _ h24
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at he
    rw [show st1.data.regs.X24.toBitVec = st.data.regs.X19.toBitVec + 1816#64 from he, h19]
    rw [show leafSlot m0 0 = leafNodes m0 from off_zero _, off_off]
  have startPc : st1.pc = Host.addrOf (c + b16Offset) := hpc1.trans (by rw [Nat.add_assoc, b15_next])
  have hl := loopFrom hp hleaf h startPc hb1 (hd ▸ hr) hnonempty (hm1.regs _ _ h4)
    (by rw [show st1.data.regs.X20 = st.data.regs.X20 from leafKeep_reg hm1 hregs (r := .X20) (by simp)]; exact h20)
    (by rw [show st1.data.regs.X21 = st.data.regs.X21 from leafKeep_reg hm1 hregs (r := .X21) (by simp)]; exact h21) h22'
    (by rw [show st1.data.regs.X23 = st.data.regs.X23 from leafKeep_reg hm1 hregs (r := .X23) (by simp)]; exact h23) h24'
    (by intro j hj; simp at hj)
  exact Eventually.mono hl fun u ⟨hu, hf⟩ ↦ ⟨hu, hf.body, hf.rows_at, hf.nodes,
    fun r hr ↦ (hf.regs r hr).trans (leafKeep_reg hm1 hregs hr),
    by rw [← hd]; exact hf.same, by rw [← hd]; exact hf.kept⟩

end
end NativeRustcVmArm.Sumcheck.QueryOpenings
