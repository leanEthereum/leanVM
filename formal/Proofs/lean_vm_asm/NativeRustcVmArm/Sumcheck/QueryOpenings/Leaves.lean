module

public import NativeRustcVmArm.Sumcheck.QueryOpenings.Leaves.Store
import NativeRustcVmArm.Field.LinSound

/-! Hash the leaves in ascending position order before climbing the Merkle levels. -/

namespace NativeRustcVmArm.Sumcheck.QueryOpenings

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateQueryOpenings
open NativeRustcVmArm.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region)

@[expose] public section

/-- The state at `b16`, with every node in the first array and the rows still in place. -/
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
    (hi : i < 223) (hj : j < i)
    (hHash : SameOutside d.dmem d'.dmem (fun p ↦
      InRange (leafStackBase m0) keccak256WordsLeafStack p ∨ InRange (leafDigest m0) 32 p))
    (hStore : SameOutside d'.dmem d''.dmem (InRange (leafSlot m0 i) 40)) {node : NodeW}
    (hn : NodeAt d.dmem (leafSlot m0 j) node) : NodeAt d''.dmem (leafSlot m0 j) node := by
  have hm := pre_merkle h
  have ha := hm.2.2.2.2.1
  have hN : NoWrap (leafNodes m0) 8920 := leafNwOff hm.2.1 (by decide) (by decide)
  have keep : ∀ o < 40, d''.dmem.get? (off (leafSlot m0 j) o) = d.dmem.get? (off (leafSlot m0 j) o) := by
    intro o ho
    have hin : InRange (leafSlot m0 j) 40 (off (leafSlot m0 j) o) := inRange_off_self ho (by decide)
    have hinM := inRange_of_off hm.2.1 (o := 1784) (n := 8920) (by decide)
      (inRange_of_off hN (o := 40 * j) (n := 40) (by omega) hin)
    refine (hStore _ ?_).trans (hHash _ ?_)
    · intro hh
      change NativeRustcVm.InRange (off (leafNodes m0) (40 * i)) 40 (off (off (leafNodes m0) (40 * j)) o) at hh
      have he : off (off (leafNodes m0) (40 * j)) o = off (leafNodes m0) (40 * j + o) := off_off _ _ _
      rw [he, inRange_off_iff (by omega) (by omega)] at hh
      omega
    · rintro (hh | hh)
      · exact leafApartPoint hm.2.1 (leafFullNw h) ha hinM (leafRangeStack h hh).1
      · have ht := inRange_of_off (frame_no_wrap h) (o := 80) (n := 32) (by decide) hh
        exact leafApartPoint hm.2.1 (leafFullNw h) ha hinM (inRange_frame_stack h.1.2.1 frame_le ht)
  refine ⟨bytesAt_congr hn.1 (fun j hj ↦ keep j (by rw [NativeRustcVm.length_wordBytes] at hj; omega)), ?_⟩
  refine bytesAt_congr hn.2 fun j hj ↦ ?_
  rw [length_flatMap_wordBytes, Vector.length_toList] at hj
  rw [off_add]
  exact keep _ (by omega)

private theorem loopFrom (hp : Placed code c)
    (hleaf : ∀ a q rows, Spec (Labels.label NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.entryLabel)
      (Keccak256WordsLeafPre a q rows) (Keccak256WordsLeafPost rows))
    (h : QueryOpeningsPre a s Q m0) {st : MachineState} (hpc : st.pc = Host.addrOf (c + b14Offset))
    (hb : BodyAt m0 st.data) {rows : RowsW} (hr : RowsAt st.data.dmem (rowDesc m0) a (merkle m0) rows)
    {i : Nat} (hi : i < rows.positions.size)
    (h4 : st.data.regs.X4.toBitVec = BitVec.ofNat 64 i) (h22 : st.data.regs.X22.toNat = rows.positions.size)
    (h23 : st.data.regs.X23.toNat = rows.width)
    (h24 : st.data.regs.X24.toNat = 8 * rows.width)
    (h25 : st.data.regs.X25.toBitVec = leafNodes m0)
    (h26 : st.data.regs.X26.toBitVec = off (leafSlot m0 i) 8)
    (hn : NodesAt st.data.dmem (leafNodes m0) ((leavesOf rows).take i)) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (c + b16Offset) ∧ LeafEnd a m0 st.data u.data rows) st := by
  have hcap : rows.positions.size ≤ queryCap := by simpa only [Array.length_toList] using hr.positions.1
  have hiCap : i < 223 := lt_of_lt_of_le hi hcap
  refine hashLeaf hp hleaf h hpc hb hr hi h4 h23 h24 h25 fun st1 hpc1 hh ↦ ?_
  have h22' : st1.data.regs.X22.toNat = rows.positions.size := by
    rw [show st1.data.regs.X22 = st.data.regs.X22 from hh.regs .X22 (by simp)]; exact h22
  have h26' : st1.data.regs.X26.toBitVec = off (leafSlot m0 i) 8 := by
    rw [show st1.data.regs.X26 = st.data.regs.X26 from hh.regs .X26 (by simp)]; exact h26
  refine storeLeaf hp h hpc1 hh.body hi hcap h22' h26' hh.nextIndex
    (node := ⟨rows.positions[i], hashWords (rows.leafAt i)⟩) hh.keyWord hh.digest fun st2 hpc2 hw ↦ ?_
  have hregs : ∀ r ∈ leafKeep, st2.data.regs.getXReg r = st.data.regs.getXReg r :=
    fun r hr ↦ (hw.regs r hr).trans (hh.regs r (List.mem_append_left _ hr))
  have hs : SameOutside st.data.dmem st2.data.dmem (LeafWrites m0) := by
    have hN : NoWrap (leafNodes m0) 8920 := leafNwOff (pre_merkle h).2.1 (by decide) (by decide)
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
    exact Eventually.done _ ⟨hpc2, hw.body, hr2, hn2, hregs, hs, hk2⟩
  · rw [ite_eq_right he] at hpc2
    have ho := loopFrom hp hleaf h hpc2 hw.body hr2 (i := i + 1) (by omega)
      hw.index (by rw [show st2.data.regs.X22 = st.data.regs.X22 from hregs .X22 (by simp)]; exact h22)
      (by rw [show st2.data.regs.X23 = st.data.regs.X23 from hregs .X23 (by simp)]; exact h23)
      (by rw [show st2.data.regs.X24 = st.data.regs.X24 from hregs .X24 (by simp)]; exact h24)
      (by rw [show st2.data.regs.X25 = st.data.regs.X25 from hregs .X25 (by simp)]; exact h25) hw.next hn2
    exact Eventually.mono ho fun u ⟨hu, hf⟩ ↦ ⟨hu, hf.body, hf.rows_at, hf.nodes,
      fun r hr ↦ (hf.regs r hr).trans (hregs r hr),
      (NativeRustcVm.SameOutside.trans hs hf.same).mono (fun _ hx ↦ hx.elim id id), kept_trans hk2 hf.kept⟩
termination_by rows.positions.size - i
decreasing_by omega

/-- Starting at `b13` with at least one position, the leaf loop reaches `b16` with every leaf node. -/
theorem leafLoop (hp : Placed code c)
    (hleaf : ∀ a q rows, Spec (Labels.label NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.entryLabel)
      (Keccak256WordsLeafPre a q rows) (Keccak256WordsLeafPost rows))
    (h : QueryOpeningsPre a s Q m0) {st : MachineState} (hpc : st.pc = Host.addrOf (c + b13Offset))
    (hb : BodyAt m0 st.data) {rows : RowsW} (hr : RowsAt st.data.dmem (rowDesc m0) a (merkle m0) rows)
    (hnonempty : 0 < rows.positions.size) (h20 : st.data.regs.X20.toBitVec = merkle m0)
    (h22 : st.data.regs.X22.toNat = rows.positions.size) (h23 : st.data.regs.X23.toNat = rows.width)
    (h24 : st.data.regs.X24.toNat = 8 * rows.width) (h25 : st.data.regs.X25.toBitVec = leafNodes m0) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (c + b16Offset) ∧ LeafEnd a m0 st.data u.data rows) st := by
  let e := Env.ofMachine st.data []
  have hwf : e.WF := Env.wf_nil _ _
  have hm : Match e regsS st.data := match_ofMachine trivial rfl trivial trivial trivial trivial
  refine exec_at (infix_of b13_in_code (by simp [b13]) hp) exit_b13 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmem, hsp, hregs, h4, h26⟩ := ok_b13
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmem
  have hs : st1.data.regs.SP.toBitVec = st.data.regs.SP.toBitVec := by rw [hm1.sp, hsp]; rfl
  have hb1 : BodyAt m0 st1.data :=
    ⟨⟨hs.trans hb.frame.sp, fun p hp ↦ hd ▸ hb.frame.slot p hp, hd ▸ hb.frame.kept,
      fun r hr hnot ↦ by
        have hall : ∀ r ∈ NativeRustcVmArm.Top.calleeRegs, slots.any (·.2 == r) = true := by decide +kernel
        have hbad : false = true := hnot.symm.trans (hall r (NativeRustcVmArm.Top.mem_calleeRegs hr))
        cases hbad⟩,
      hd ▸ hb.same⟩
  have h26' : st1.data.regs.X26.toBitVec = off (leafSlot m0 0) 8 := by
    have he := hm1.regs _ _ h26
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at he
    rw [show st1.data.regs.X26.toBitVec = st.data.regs.X20.toBitVec + 1792#64 from he, h20]
    rw [show leafSlot m0 0 = leafNodes m0 from off_zero _, off_off]
  have startPc : st1.pc = Host.addrOf (c + b14Offset) := hpc1.trans (by rw [Nat.add_assoc, b13_next])
  have keep : ∀ r ∈ leafKeep, st1.data.regs.getXReg r = st.data.regs.getXReg r :=
    fun _ hr ↦ leafKeep_reg hm1 hregs hr
  have hl := loopFrom hp hleaf h startPc hb1 (hd ▸ hr) hnonempty (hm1.regs _ _ h4)
    (by rw [show st1.data.regs.X22 = st.data.regs.X22 from keep .X22 (by simp)]; exact h22)
    (by rw [show st1.data.regs.X23 = st.data.regs.X23 from keep .X23 (by simp)]; exact h23)
    (by rw [show st1.data.regs.X24 = st.data.regs.X24 from keep .X24 (by simp)]; exact h24)
    (by rw [show st1.data.regs.X25 = st.data.regs.X25 from keep .X25 (by simp)]; exact h25) h26'
    (by intro j hj; simp at hj)
  exact Eventually.mono hl fun u ⟨hu, hf⟩ ↦ ⟨hu, hf.body, hf.rows_at, hf.nodes,
    fun r hr ↦ (hf.regs r hr).trans (keep r hr),
    by rw [← hd]; exact hf.same, by rw [← hd]; exact hf.kept⟩

end
end NativeRustcVmArm.Sumcheck.QueryOpenings
