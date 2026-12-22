module

public import NativeRustcVmArm.Sumcheck.QueryOpenings.Leaves.Memory

/-! Read the current position and call the typed hash of its row. -/

namespace NativeRustcVmArm.Sumcheck.QueryOpenings

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateQueryOpenings
open NativeRustcVmArm.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region WordAt WordsAt)

@[expose] public section

abbrev rowDesc (m0 : MachineData) := off (fb m0) 32
abbrev leafSlot (m0 : MachineData) (i : Nat) := off (leafNodes m0) (40 * i)

/-- The state handed from `b16`'s hash call to the node store in `b17`. -/
structure Hashed (a : Region) (m0 d d' : MachineData) (rows : RowsW) (i : Nat) (key : UInt64) : Prop where
  body : BodyAt m0 d'
  rows_at : RowsAt d'.dmem (rowDesc m0) a (merkle m0) rows
  digest : WordsAt d'.dmem (leafDigest m0) (hashWords (rows.leafAt i)).toList
  keyWord : d'.regs.X26 = key
  nextIndex : d'.regs.X25.toBitVec = BitVec.ofNat 64 (i + 1)
  regs : ∀ r ∈ leafKeep ++ [.X22, .X24], d'.regs.getXReg r = d.regs.getXReg r
  same : SameOutside d.dmem d'.dmem (fun p ↦
    InRange (leafStackBase m0) keccak256WordsLeafStack p ∨ InRange (leafDigest m0) 32 p)
  kept : Kept d.dmem d'.dmem

end

public section

/-- A register denoted by its entry value is unchanged by the block. -/
theorem leafKeep_reg [Labels] {d d' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    {ks : List XReg} (hm : Match (Env.ofMachine d rs) S d') (hk : keeps S ks) {r : XReg}
    (hr : r ∈ ks) : d'.regs.getXReg r = d.regs.getXReg r := by
  apply UInt64.toBitVec_inj.mp
  exact hm.regs r (.reg r) (beq_iff_eq.mp (List.all_eq_true.mp hk r hr))

private theorem leaf_pos_eval [Labels] {d : MachineData} {rs : List (BitVec 64 × Nat)}
    {m : BitVec 64} {i : Nat} (h23 : d.regs.X23.toBitVec = off m 1808)
    (h4 : d.regs.X4.toBitVec = BitVec.ofNat 64 i) :
    leafPos.eval (Env.ofMachine d rs) = off m (8 * i) := by
  unfold leafPos
  simp only [eval_mkBin, eval_mkUn, Sym.eval, Env.ofMachine_regs,
    BinOp.apply, UnOp.apply, low_W64, ext_W64, shiftW]
  show d.regs.X23.toBitVec + (d.regs.X4.toBitVec <<< 3) - 1808#64 = _
  have hs : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]
    rw [Nat.mod_mul_mod]
    rw [Nat.mul_comm i]
  rw [h23, h4, hs]
  show (m + 1808#64 + BitVec.ofNat 64 (8 * i)) - 1808#64 = m + BitVec.ofNat 64 (8 * i)
  rw [BitVec.add_assoc, BitVec.add_comm (1808#64), ← BitVec.add_assoc, BitVec.add_sub_cancel]

variable [Host] {c : Nat} {a : Region} {s : TState} {Q : Array UInt64} {m0 : MachineData}

private theorem leafRc (h : QueryOpeningsPre a s Q m0) {d : MachineData} (hb : BodyAt m0 d) :
    RcAt d keccak256WordsLeafStack := by
  have hr := h.2.1
  have ht := pre_state_ok h
  have htN : NoWrap (transcript m0) tstateBytes := (pre_tstate h).footprint.1.2
  have hm := pre_merkle h
  have hn := h.1.2.1
  have hsp : d.regs.SP.toNat = m0.regs.SP.toNat - frameBytes := by
    rw [← UInt64.toNat_toBitVec, hb.frame.sp, frameBase_toNat hn frame_le]
  refine RcAt.callee hr (rc_keep hb.same ?_) hn frame_le hsp leaf_stack_le
  rintro p (hp | hp | hp) hq
  · exact leafApartPoint htN hr.2.1 ht.2.2 hp hq
  · exact leafApartPoint hm.2.1 hr.2.1 hm.2.2.2.2.2 hp hq
  · exact leafApartPoint hr.2.1 (leafFullNw h) hr.2.2 hq hp

/-- `b16` loads `positions[i]`, calls the hash and reaches `b17` with the digest. -/
theorem hashLeaf (hp : Placed code c)
    (hleaf : ∀ a q rows, Spec (Labels.label NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.entryLabel)
      (Keccak256WordsLeafPre a q rows) (Keccak256WordsLeafPost rows))
    (h : QueryOpeningsPre a s Q m0) {st : MachineState} (hpc : st.pc = Host.addrOf (c + b16Offset))
    (hb : BodyAt m0 st.data) {rows : RowsW}
    (hr : RowsAt st.data.dmem (rowDesc m0) a (merkle m0) rows) {i : Nat} (hi : i < rows.positions.size)
    (h4 : st.data.regs.X4.toBitVec = BitVec.ofNat 64 i)
    (h21 : st.data.regs.X21.toNat = rows.zeros + rows.row)
    (h22 : st.data.regs.X22.toNat = 8 * (rows.zeros + rows.row))
    (h23 : st.data.regs.X23.toBitVec = leafNodes m0) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (c + b17Offset) →
      Hashed a m0 st.data st'.data rows i rows.positions[i] → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hm := pre_merkle h
  have hiCap : i < 226 := by have := hr.positions.1; simp only [Array.length_toList, show queryCap = 226 from rfl] at this; omega
  let pos := off (merkle m0) (8 * i)
  let e := frameEnv m0 st.data frameBytes [(pos, 8)]
  have hbnd : 8 * i + 8 ≤ merkleBytes := by have hmB : merkleBytes = 19888 := rfl; omega
  have hpN := leafNwOff hm.2.1 hbnd (by decide : 0 < 8)
  have hpNum : pos.toNat = (merkle m0).toNat + 8 * i := by
    unfold NoWrap at hpN
    apply toNat_off
    have hmw := hm.2.1
    unfold NoWrap at hmw
    omega
  have hpM : Mapped st.data.dmem pos 8 := mapped_off (Mapped.keeps hm.1 hb.frame.kept) hbnd
  have hpF := apart_frame hm.2.2.2.2.1 h.1.2.1 frame_le
  have hwf : e.WF := Env.wf_of ⟨⟨frame_mapped_at h hb, frame_no_wrap h⟩, ⟨hpM, hpN⟩, trivial⟩
    (List.pairwise_pair.mpr (Apart.sub (Apart.symm' hpF) (by rw [hpNum]; omega) (by rw [hpNum]; exact Nat.add_le_add_left hbnd _)))
  have hmatch : Match e leafReadS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le (by native_decide), rfl, nofun, trivial⟩
      (hb.frame.sp.trans (eval_ptr rfl).symm) trivial trivial trivial
      ⟨by
        show leafPos.eval e = e.base 1 + BitVec.ofInt 64 0
        rw [leaf_pos_eval h23 h4, Env.base_ofMachine _ _ _ (r := 1) (n := 8) (b := pos) rfl,
          ofInt_zero64, BitVec.add_zero], trivial⟩
  refine exec_at (infix_of b16_in_code (by simp [b16]) hp) exit_b16 hwf hpc hmatch fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmem, hmid, hkeep, h0, h1, h2, h3, h25, h26⟩ := ok_b16
  have hD : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmem
  have hb1 : BodyAt m0 st1.data := ⟨hb.frame.of_block hwf hm1 hmid slots_le, hD ▸ hb.same⟩
  have keep1 : ∀ r ∈ leafKeep ++ [.X4, .X22, .X24], st1.data.regs.getXReg r = st.data.regs.getXReg r :=
    fun _ hr ↦ leafKeep_reg hm1 hkeep hr
  have out1 : st1.data.regs.X0.toBitVec = leafDigest m0 := hm1.regs _ _ h0
  have desc1 : st1.data.regs.X3.toBitVec = rowDesc m0 := hm1.regs _ _ h3
  have idx1 : st1.data.regs.X4.toNat = i := by
    rw [← UInt64.toNat_toBitVec, show st1.data.regs.X4.toBitVec = _ from
      (congrArg UInt64.toBitVec (keep1 .X4 (by simp))).trans h4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have width1 : st1.data.regs.X1.toNat = rows.zeros + rows.row := by
    rw [← UInt64.toNat_toBitVec, show st1.data.regs.X1.toBitVec = st.data.regs.X21.toBitVec from hm1.regs _ _ h1]
    exact h21
  have stride1 : st1.data.regs.X2.toNat = 8 * (rows.zeros + rows.row) := by
    rw [← UInt64.toNat_toBitVec, show st1.data.regs.X2.toBitVec = st.data.regs.X22.toBitVec from hm1.regs _ _ h2]
    exact h22
  have next1 : st1.data.regs.X25.toBitVec = BitVec.ofNat 64 (i + 1) := by
    have he := hm1.regs _ _ h25
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at he
    rw [show st1.data.regs.X25.toBitVec = st.data.regs.X4.toBitVec + 1#64 from he, h4,
      BitVec.ofNat_add]
  have hpW : WordAt st.data.dmem pos rows.positions[i] := by
    have hx := NativeRustcVm.WordsAt.getElem hr.positions.2 (i := i) (by simpa using hi)
    simpa only [Array.getElem_toList] using hx
  have key1 : st1.data.regs.X26 = rows.positions[i] := UInt64.toBitVec_inj.mp
    ((hm1.regs _ _ h26).trans (load_ofMachine (r := 1) (b := pos) (n := 8) rfl (by rw [off_zero]; exact hpW)))
  have hfs := frame_no_wrap h
  have hsNat : (leafStackBase m0).toNat = m0.regs.SP.toNat - (frameBytes + keccak256WordsLeafStack) :=
    toNat_stackBelow (by have := leaf_stack_le; have := frame_le; have := h.1.2.1; omega)
  have hfNat := frameBase_toNat h.1.2.1 frame_le
  have hbelow : (leafStackBase m0).toNat + keccak256WordsLeafStack ≤ (fb m0).toNat := by
    rw [hsNat, hfNat]
    have := leaf_stack_le
    have := frame_le
    have := h.1.2.1
    omega
  have hfn : ∀ {j n : Nat}, j + n ≤ frameBytes → 0 < n → (off (fb m0) j).toNat + n ≤ 2 ^ 64 :=
    fun hj hn ↦ leafNwOff hfs hj hn
  have hstkApart : ∀ {j n : Nat}, j + n ≤ frameBytes → 0 < n →
      Apart (off (fb m0) j) n (stackBelow st1.data keccak256WordsLeafStack) keccak256WordsLeafStack := by
    intro j n hj hn
    unfold Apart
    rw [leafStackEq h hb1, toNat_off (by unfold NoWrap at hfs; omega)]
    exact Or.inr (by omega)
  have hKa : NoWrap a.addr a.size := Nat.le_of_lt (pre_tstate h).proof_end
  have hRC : Apart (leafDigest m0) 32 rcAddr 192 := by
    have hfr := apart_frame h.2.1.2.2 h.1.2.1 frame_le
    have h80 : (leafDigest m0).toNat = (fb m0).toNat + 80 := toNat_off (by
      have ht : (fb m0).toNat + frameBytes ≤ 2 ^ 64 := hfs
      have hF : frameBytes = 208 := rfl
      omega)
    refine Apart.symm' (Apart.sub hfr (b' := leafDigest m0) (N' := 32) ?_ ?_)
    · rw [h80]; omega
    · rw [h80]; exact Nat.add_le_add_left (by decide : 112 ≤ frameBytes) _
  have hpre : Keccak256WordsLeafPre a (merkle m0) rows st1.data := by
    unfold Keccak256WordsLeafPre
    rw [out1, desc1]
    exact ⟨leafStackOk h hb1, leafRc h hb1, hD.symm ▸ hr, hfn (by native_decide) (by native_decide), width1, stride1,
      by rw [idx1]; exact hi, hstkApart (by native_decide) (by native_decide),
      apart_callee (pre_state_ok h).2.1 hb1.frame.sp h.1.2.1 frame_le leaf_stack_le,
      hKa, mapped_off (frame_mapped_at h hb1) (by native_decide), hfn (by native_decide) (by native_decide),
      hstkApart (by native_decide) (by native_decide), hRC⟩
  refine call_then hpc1 (hleaf a (merkle m0) rows) hpre fun st2 hpc2 hp2 ↦ ?_
  obtain ⟨hdig, hsame, hsv⟩ := hp2
  simp only [out1, idx1, leafStackEq h hb1] at hdig hsame
  have hwrite : SameOutside st.data.dmem st2.data.dmem (LeafWrites m0) := by
    rw [← hD]
    exact NativeRustcVm.SameOutside.mono hsame fun _ hh ↦ hh.elim (fun hq ↦ Or.inr (Or.inl hq)) Or.inl
  have fr2 := hb1.frame.call_slots hsv hsame fun p hp j hj hq ↦ by
    have hlo : ∀ p ∈ slots, 112 ≤ p.1 := by native_decide
    have h1 := hlo p hp
    have h2 := slots_le p hp
    exact leafNotFrame h (j := p.1 + j) (by omega) (by omega)
      (hq.elim (fun hq ↦ Or.inr (Or.inl hq)) Or.inl)
  have hb2 : BodyAt m0 st2.data := ⟨fr2,
    NativeRustcVm.SameOutside.trans hb.same hwrite |>.mono (fun _ hh ↦ hh.elim id (leafWrites_work h))⟩
  have hk2 : ∀ r ∈ leafKeep ++ [.X22, .X24], st2.data.regs.getXReg r = st.data.regs.getXReg r :=
    fun r hr ↦ (hsv.1 r (by
      have hh : ∀ r ∈ leafKeep ++ [.X22, .X24], calleeSaved r = true := by native_decide
      exact hh r hr)).trans (keep1 r (by
        rcases List.mem_append.mp hr with hr | hr
        · exact List.mem_append_left _ hr
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)))
  refine cont st2 (hpc2.trans (by rw [Nat.add_assoc, b16_next]))
    ⟨hb2, rows_leaf_keep h hwrite hr, hdig, (hsv.1 .X26 rfl).trans key1,
      (congrArg UInt64.toBitVec (hsv.1 .X25 rfl)).trans next1, hk2, ?_, ?_⟩
  · rw [← hD]; exact NativeRustcVm.SameOutside.mono hsame fun _ hh ↦ hh.symm
  · exact kept_trans (hm1.kept hwf) hsv.2.2

end
end NativeRustcVmArm.Sumcheck.QueryOpenings
