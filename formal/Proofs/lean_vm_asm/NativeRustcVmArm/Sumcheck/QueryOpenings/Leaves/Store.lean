module

public import NativeRustcVmArm.Sumcheck.QueryOpenings.Leaves.Call

/-! Store the next leaf node and branch on the count. -/

namespace NativeRustcVmArm.Sumcheck.QueryOpenings

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateQueryOpenings
open NativeRustcVmArm.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region WordAt WordsAt)

@[expose] public section

/-- The state after writing one node. Only the node's forty bytes can have changed. -/
structure Stored (m0 d d' : MachineData) (i : Nat) (node : NodeW) : Prop where
  body : BodyAt m0 d'
  node_at : NodeAt d'.dmem (leafSlot m0 i) node
  index : d'.regs.X4.toBitVec = BitVec.ofNat 64 (i + 1)
  next : d'.regs.X24.toBitVec = off (leafSlot m0 (i + 1)) 8
  regs : ∀ r ∈ leafKeep ++ [.X22], d'.regs.getXReg r = d.regs.getXReg r
  same : SameOutside d.dmem d'.dmem (InRange (leafSlot m0 i) 40)
  kept : Kept d.dmem d'.dmem

end

public section

variable [Host] {c : Nat} {a : Region} {s : TState} {Q : Array UInt64} {m0 : MachineData}

/-- `b17` stores the key and the digest, and falls through exactly at the last position. -/
theorem storeLeaf (hp : Placed code c) (h : QueryOpeningsPre a s Q m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (c + b17Offset)) (hb : BodyAt m0 st.data)
    {i count : Nat} (hi : i < count) (hn : count ≤ queryCap)
    (h20 : st.data.regs.X20.toNat = count) (h24 : st.data.regs.X24.toBitVec = off (leafSlot m0 i) 8)
    (h25 : st.data.regs.X25.toBitVec = BitVec.ofNat 64 (i + 1))
    {node : NodeW} (hk : st.data.regs.X26 = node.key)
    (hd : WordsAt st.data.dmem (leafDigest m0) node.digest.toList) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = (if i + 1 = count then Host.addrOf (c + b18Offset) else Host.addrOf (c + b16Offset)) →
      Stored m0 st.data st'.data i node → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hm := pre_merkle h
  have hn' : count ≤ 226 := hn
  let nd := leafSlot m0 i
  let e := frameEnv m0 st.data frameBytes [(nd, 40)]
  have hnd : nd = off (merkle m0) (1808 + 40 * i) := off_off _ _ _
  have hbnd : (1808 + 40 * i) + 40 ≤ merkleBytes := by have hmB : merkleBytes = 19888 := rfl; omega
  have hndN : NoWrap nd 40 := by rw [hnd]; exact leafNwOff hm.2.1 hbnd (by native_decide)
  have hndNat : nd.toNat = (merkle m0).toNat + (1808 + 40 * i) := by
    rw [hnd]
    apply toNat_off
    have hmw := hm.2.1
    unfold NoWrap at hmw
    omega
  have hndM : Mapped st.data.dmem nd 40 := by
    rw [hnd]; exact mapped_off (Mapped.keeps hm.1 hb.frame.kept) hbnd
  have hmF := apart_frame hm.2.2.2.2.1 h.1.2.1 frame_le
  have hwf : e.WF := Env.wf_of ⟨⟨frame_mapped_at h hb, frame_no_wrap h⟩, ⟨hndM, hndN⟩, trivial⟩
    (List.pairwise_pair.mpr (Apart.sub (Apart.symm' hmF) (by rw [hndNat]; omega)
      (by rw [hndNat]; exact Nat.add_le_add_left hbnd _)))
  have hbase : e.base 1 = nd := Env.base_ofMachine _ _ _ (r := 1) (n := 40) rfl
  have hmatch : Match e leafStoreS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le (by native_decide), rfl, nofun, trivial⟩
      (hb.frame.sp.trans (eval_ptr rfl).symm)
      ⟨by show st.data.regs.X24.toBitVec = (Sym.ptr 1 8).eval e
          rw [h24, Sym.eval, hbase]; rfl, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b17_in_code (by simp [b17]) hp) exit_b17 hwf hpc hmatch fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid, hmem, hkeep, h4, hnext⟩ := ok_b17
  obtain ⟨hwk, hw0, hw1, hw2, hw3⟩ := writes_b17
  have hsd := sameOutside_region hwf hm1 (r := 1) (b := nd) (N := 40) rfl
    (fun w hw ↦ ⟨(hmem w hw).1, Nat.zero_le _, (hmem w hw).2⟩)
  have hsub : ∀ p, InRange nd 40 p → InRange (leafNodes m0) 9040 p := by
    have hN : NoWrap (leafNodes m0) 9040 := leafNwOff hm.2.1 (by native_decide) (by native_decide)
    exact fun _ hh ↦ inRange_of_off hN (by omega) hh
  have hfr := hb.frame.of_block hwf hm1 hmid slots_le
  have hb1 : BodyAt m0 st1.data := ⟨hfr, NativeRustcVm.SameOutside.trans hb.same hsd |>.mono
    (fun _ hh ↦ hh.elim id fun hq ↦ leafWrites_work h (Or.inr (Or.inr (hsub _ hq))))⟩
  have hKey : WordAt st1.data.dmem nd node.key := by
    have hw := wordAt_write hm1 (r := 1) (b := nd) (sz := 40) (o := 0) rfl (by native_decide) hwk
    rw [off_zero] at hw
    exact hk ▸ hw
  have readD (j : Nat) (hj : j < 4) : e.load 0 (80 + 8 * j) 8 = node.digest[j].toBitVec := by
    have hw := NativeRustcVm.WordsAt.getElem hd (i := j) (by simpa using hj)
    have he : leafDigest m0 + BitVec.ofNat 64 (8 * j) = off (fb m0) (80 + 8 * j) := off_off _ _ _
    rw [he, Vector.getElem_toList] at hw
    exact load_ofMachine (r := 0) (b := fb m0) (n := frameBytes) rfl hw
  have putD (j : Nat) (hj : j < 4)
      (hw : ∀ u < 8, findWrite 1 (8 + 8 * j + u) (after b17 leafStoreS).mem =
        some (.load 0 (80 + 8 * j) 8, u)) :
      WordAt st1.data.dmem (off (off nd 8) (8 * j)) node.digest[j] := by
    rw [off_off]
    have hW := wordAt_write hm1 (r := 1) (b := nd) (sz := 40) rfl (by omega) hw
    simp only [Sym.eval, readD j hj] at hW
    exact hW
  have hdW : WordsAt st1.data.dmem (off nd 8) node.digest.toList := by
    refine NativeRustcVm.wordsAt_iff.mpr fun j hj ↦ ?_
    have hj4 : j < 4 := by simpa using hj
    rw [Vector.getElem_toList]
    interval_cases j
    · exact putD 0 (by native_decide) hw0
    · exact putD 1 (by native_decide) hw1
    · exact putD 2 (by native_decide) hw2
    · exact putD 3 (by native_decide) hw3
  have hidx : st1.data.regs.X4.toBitVec = BitVec.ofNat 64 (i + 1) := (hm1.regs _ _ h4).trans h25
  have hnext' : st1.data.regs.X24.toBitVec = off (leafSlot m0 (i + 1)) 8 := by
    have he : st1.data.regs.X24.toBitVec = (Sym.ptr 1 48).eval e := hm1.regs _ _ hnext
    rw [Sym.eval, hbase] at he
    calc
      _ = off (leafSlot m0 i) 48 := he
      _ = off (leafNodes m0) (40 * i + 48) := off_off _ _ _
      _ = off (leafNodes m0) (40 * (i + 1) + 8) := congrArg (off (leafNodes m0)) (by omega)
      _ = _ := (off_off _ _ _).symm
  have hcmp : (SBool.cmp .eq .W64 (.reg .X20) (.reg .X25)).not.eval e = !(decide (i + 1 = count)) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64]
    show Bool.not (st.data.regs.X20.toBitVec == st.data.regs.X25.toBitVec) = _
    rw [h25]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq]
    rw [← BitVec.toNat_inj, UInt64.toNat_toBitVec, h20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), eq_comm]
  simp only [PcOk, hcmp] at hpc1
  have hpc' : st1.pc = if i + 1 = count then Host.addrOf (c + b18Offset) else Host.addrOf (c + b16Offset) := by
    by_cases he : i + 1 = count
    · simpa only [he, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b17_next] using hpc1
    · simpa only [he, decide_false, Bool.not_false, ↓reduceIte, hp.label (j := b16Offset) label_14_at] using hpc1
  exact cont st1 hpc' ⟨hb1, ⟨hKey, hdW⟩, hidx, hnext', fun _ hr ↦ leafKeep_reg hm1 hkeep hr, hsd, hm1.kept hwf⟩

end
end NativeRustcVmArm.Sumcheck.QueryOpenings
