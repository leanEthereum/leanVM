module

public import NativeRustcVmArm.Whir.FoldRow.Round1

namespace NativeRustcVmArm.Whir.FoldRow

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.FoldRow NativeVm.Model
open NativeRustcVm.Whir
open NativeRustcVm (ewOf)
open NativeRustcVm.Transcript (off off_off off_zero)

public section

variable [Host] {k : Nat} {m st : MachineData} {r i : Nat} {Q : MachineState → Prop}

private theorem atPC {s : MachineState} {p : Int64} (h : s.pc = p)
    (hr : Eventually (step1 Host.exe) Q ⟨s.data, p⟩) : Eventually (step1 Host.exe) Q s := by
  cases s
  cases h
  exact hr

private theorem turnNext (hp : Placed code k) (pre : FoldRowPre m) (hr : r < rounds m)
    (hi : i < size m (r + 1)) (h : Cursor m r i st)
    (hmem : ∀ j < laneCap, ewOf st.dmem (lanePtr m j) =
      foldPart (ewOf m.dmem (alphaPtr m r)) (i + 1) (rowAt m r) j)
    (finish : ∀ d, Round m (r + 1) d → d.regs.X22.toBitVec = alphaPtr m r →
      d.regs.X23.toBitVec = alphaPtr m (rounds m) →
      Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b2Offset)⟩)
    (more : ∀ d, i + 1 < size m (r + 1) → Turn m r (i + 1) d →
      Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b6Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨st, Host.addrOf (k + b5Offset)⟩ := by
  refine exec_then (b5_in_code.trans hp.1 (by decide)) run_b5 (Env.wf_nil st) (match_nil st)
    fun s hm pc ↦ ?_
  have hf := h.fr.of_regs (match_nil st) hm (Env.wf_nil st) rfl (by decide +kernel) rfl
  have hd : s.data.dmem = st.dmem := hm.dmem_eq (Env.wf_nil st) rfl
  have h20 : s.data.regs.X20.toBitVec = lanes m := (hm.regs .X20 (.reg .X20) rfl).trans h.v
  have h19 : s.data.regs.X19.toBitVec = out m := (hm.regs .X19 (.reg .X19) rfl).trans h.o
  have h21 : s.data.regs.X21.toNat = size m (r + 1) := (congrArg BitVec.toNat (hm.regs .X21 (.reg .X21) rfl)).trans h.n
  have h22 : s.data.regs.X22.toBitVec = alphaPtr m r := (hm.regs .X22 (.reg .X22) rfl).trans h.a
  have h23 : s.data.regs.X23.toBitVec = alphaPtr m (rounds m) := (hm.regs .X23 (.reg .X23) rfl).trans h.endA
  have he24 := hm.regs .X24 _ rfl
  sym_simp at he24
  change s.data.regs.X24.toBitVec = st.regs.X24.toBitVec + 1#64 at he24
  have h24 : s.data.regs.X24.toNat = i + 1 := by
    have hb := congrArg BitVec.toNat he24
    simp only [BitVec.toNat_add, UInt64.toNat_toBitVec, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, h.turn] at hb
    have := halfSize pre r
    rw [Nat.mod_eq_of_lt (by omega)] at hb
    exact hb
  simp only [PcOk] at pc
  sym_simp at pc
  change s.pc = (if st.regs.X21.toBitVec == (st.regs.X24.toBitVec + 1#64) then
    Kraken.Labels.label! label_2 else Host.addrOf (k + b5Offset + b5.length)) at pc
  rw [← he24, bv_beq_toNat] at pc
  have hn : st.regs.X21.toBitVec.toNat = size m (r + 1) := h.n
  have hi' : s.data.regs.X24.toBitVec.toNat = i + 1 := h24
  rw [hn, hi'] at pc
  by_cases hdone : size m (r + 1) = i + 1
  · rw [ite_eq_left (by simp [hdone])] at pc
    refine atPC (pc.trans (hp.label label_2_at)) (finish _ ⟨hf, h20, h19, h21, ?_⟩ h22 h23)
    rw [hd, rowAt_succ pre hr, hdone]
    exact hmem
  · rw [ite_eq_right (by simp [hdone])] at pc
    have hs := hm.regs .X25 _ rfl
    have ht := hm.regs .X26 _ rfl
    sym_simp at hs ht
    change s.data.regs.X25.toBitVec = st.regs.X25.toBitVec + 48#64 at hs
    change s.data.regs.X26.toBitVec = st.regs.X26.toBitVec + 24#64 at ht
    have hs' : s.data.regs.X25.toBitVec = off (lanePtr m (2 * (i + 1))) 24 := by
      rw [hs, h.src]
      change off (off (lanePtr m (2 * i)) 24) 48 = _
      simp only [lanePtr, off_off, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    have ht' : s.data.regs.X26.toBitVec = off (lanePtr m (i + 1)) 16 := by
      rw [ht, h.dst]
      change off (off (lanePtr m i) 16) 24 = _
      simp only [lanePtr, off_off, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    have hnext : k + b5Offset + b5.length = k + b6Offset := by rw [Nat.add_assoc]; rfl
    refine atPC (pc.trans (congrArg Host.addrOf hnext)) (more _ (by omega)
      ⟨⟨hf, h20, h19, h21, h22, h23, h24, hs', ht'⟩, ?_⟩)
    rw [hd]
    exact hmem

private theorem runTurns (hp : Placed code k) (pre : FoldRowPre m)
    (hmul : Spec (Kraken.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hr : r < rounds m)
    (finish : ∀ d, Round m (r + 1) d → d.regs.X22.toBitVec = alphaPtr m r →
      d.regs.X23.toBitVec = alphaPtr m (rounds m) →
      Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b2Offset)⟩) :
    ∀ i st, i < size m (r + 1) → Turn m r i st →
      Eventually (step1 Host.exe) Q ⟨st, Host.addrOf (k + b6Offset)⟩ := by
  have loop : ∀ n i d, size m (r + 1) - i = n → i < size m (r + 1) → Turn m r i d →
      Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b6Offset)⟩ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i d hn hi hd
      refine turnStep hp pre hmul hr hi hd fun d' hc hm ↦ turnNext hp pre hr hi hc hm finish ?_
      intro d'' hi' ht
      exact ih (size m (r + 1) - (i + 1)) (by omega) (i + 1) d'' rfl hi' ht
  exact fun i d hi h ↦ loop _ i d rfl hi h

private theorem firstTurn (hp : Placed code k) (h : Fr m st)
    (hv : st.regs.X20.toBitVec = lanes m) (ho : st.regs.X19.toBitVec = out m)
    (hn : st.regs.X21.toNat = size m (r + 1))
    (ha : st.regs.X22.toBitVec = alphaPtr m r) (he : st.regs.X23.toBitVec = alphaPtr m (rounds m))
    (cont : ∀ d, Turn m r 0 d → Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b6Offset)⟩)
    (hprev : ∀ j < laneCap, ewOf st.dmem (lanePtr m j) = rowAt m r j) :
    Eventually (step1 Host.exe) Q ⟨st, Host.addrOf (k + b4Offset)⟩ := by
  refine exec_then (b4_in_code.trans hp.1 (by decide)) run_b4 (Env.wf_nil st) (match_nil st)
    fun s hm pc ↦ ?_
  have hf := h.of_regs (match_nil st) hm (Env.wf_nil st) rfl (by decide +kernel) rfl
  have hd := hm.dmem_eq (Env.wf_nil st) rfl
  have hs := hm.regs .X25 _ rfl
  have ht := hm.regs .X26 _ rfl
  sym_simp at hs ht
  change s.data.regs.X25.toBitVec = st.regs.X20.toBitVec + 24#64 at hs
  change s.data.regs.X26.toBitVec = st.regs.X20.toBitVec + 16#64 at ht
  rw [hv] at hs ht
  have ht0 : Turn m r 0 s.data := ⟨⟨hf,
    (hm.regs .X20 (.reg .X20) rfl).trans hv, (hm.regs .X19 (.reg .X19) rfl).trans ho,
    (congrArg BitVec.toNat (hm.regs .X21 (.reg .X21) rfl)).trans hn,
    (hm.regs .X22 (.reg .X22) rfl).trans ha, (hm.regs .X23 (.reg .X23) rfl).trans he,
    (congrArg BitVec.toNat (hm.regs .X24 (.lit 0) rfl)),
    by simpa only [lanePtr, Nat.mul_zero, off_zero] using hs,
    by simpa only [lanePtr, Nat.mul_zero, off_zero] using ht⟩, by
      rw [hd, foldPart_zero]; exact hprev⟩
  exact atPC (pc.trans (hp.label label_6_at)) (cont _ ht0)

private theorem roundHead (hp : Placed code k) (pre : FoldRowPre m)
    (hmul : Spec (Kraken.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hr : r < rounds m) (h : Round m r st)
    (ha : st.regs.X22.toBitVec = alphaPtr m r) (he : st.regs.X23.toBitVec = alphaPtr m (rounds m))
    (finish : ∀ d, Round m (r + 1) d → d.regs.X22.toBitVec = alphaPtr m r →
      d.regs.X23.toBitVec = alphaPtr m (rounds m) →
      Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b2Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨st, Host.addrOf (k + b3Offset)⟩ := by
  refine exec_then (b3_in_code.trans hp.1 (by decide)) run_b3 (Env.wf_nil st) (match_nil st)
    fun s hm pc ↦ ?_
  have hf := h.fr.of_regs (match_nil st) hm (Env.wf_nil st) rfl (by decide +kernel) rfl
  have hd := hm.dmem_eq (Env.wf_nil st) rfl
  have h21 := hm.regs .X21 _ rfl
  sym_simp at h21
  change s.data.regs.X21.toBitVec = evalUBFM (w := .W64) st.regs.X21.toBitVec 1 63 at h21
  rw [NativeRustcVmArm.Sumcheck.evalUBFM_lsr _ (by decide)] at h21
  have hn : s.data.regs.X21.toNat = size m (r + 1) := by
    have hn' : st.regs.X21.toBitVec.toNat = size m r := h.n
    change s.data.regs.X21.toBitVec.toNat = count m >>> (r + 1)
    rw [h21, BitVec.toNat_ushiftRight, hn', Nat.shiftRight_succ]
    rfl
  have a : s.data.regs.X22.toBitVec = alphaPtr m r := (hm.regs .X22 (.reg .X22) rfl).trans ha
  have e : s.data.regs.X23.toBitVec = alphaPtr m (rounds m) := (hm.regs .X23 (.reg .X23) rfl).trans he
  have hprev : ∀ j < laneCap, ewOf s.data.dmem (lanePtr m j) = rowAt m r j := by rw [hd]; exact h.mem
  simp only [PcOk] at pc
  sym_simp at pc
  change s.pc = (if evalUBFM (w := .W64) st.regs.X21.toBitVec 1 63 == 0#64 then
    Kraken.Labels.label! label_2 else Host.addrOf (k + b3Offset + b3.length)) at pc
  rw [NativeRustcVmArm.Sumcheck.evalUBFM_lsr _ (by decide), ← h21, bv_beq_toNat] at pc
  have hn' : s.data.regs.X21.toBitVec.toNat = size m (r + 1) := hn
  rw [hn'] at pc
  by_cases hz : size m (r + 1) = 0
  · have hb : s.pc = Kraken.Labels.label! label_2 := by simpa [hz] using pc
    have hb' := hb.trans (hp.label label_2_at)
    refine atPC hb' (finish _ ⟨hf, (hm.regs .X20 (.reg .X20) rfl).trans h.v,
      (hm.regs .X19 (.reg .X19) rfl).trans h.o, hn, ?_⟩ a e)
    rw [rowAt_succ pre hr, hz, foldPart_zero]
    exact hprev
  · have hnext : k + b3Offset + b3.length = k + b4Offset := by rw [Nat.add_assoc]; rfl
    have hc : s.pc = Host.addrOf (k + b4Offset) := by simpa [hz, hnext] using pc
    exact atPC hc (firstTurn hp hf ((hm.regs .X20 (.reg .X20) rfl).trans h.v)
      ((hm.regs .X19 (.reg .X19) rfl).trans h.o) hn a e
      (fun d ht ↦ runTurns hp pre hmul hr finish 0 d (Nat.pos_of_ne_zero hz) ht) hprev)

private theorem roundNext (hp : Placed code k) (pre : FoldRowPre m) (hr : r < rounds m)
    (h : Round m (r + 1) st) (ha : st.regs.X22.toBitVec = alphaPtr m r)
    (he : st.regs.X23.toBitVec = alphaPtr m (rounds m))
    (done : ∀ d, Round m (rounds m) d → Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b9Offset)⟩)
    (more : ∀ d, r + 1 < rounds m → Round m (r + 1) d → d.regs.X22.toBitVec = alphaPtr m (r + 1) →
      d.regs.X23.toBitVec = alphaPtr m (rounds m) →
      Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b3Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨st, Host.addrOf (k + b2Offset)⟩ := by
  refine exec_then (b2_in_code.trans hp.1 (by decide)) run_b2 (Env.wf_nil st) (match_nil st)
    fun s hm pc ↦ ?_
  have hf := h.fr.of_regs (match_nil st) hm (Env.wf_nil st) rfl (by decide +kernel) rfl
  have hd := hm.dmem_eq (Env.wf_nil st) rfl
  have hround : Round m (r + 1) s.data := ⟨hf,
    (hm.regs .X20 (.reg .X20) rfl).trans h.v, (hm.regs .X19 (.reg .X19) rfl).trans h.o,
    (congrArg BitVec.toNat (hm.regs .X21 (.reg .X21) rfl)).trans h.n, by rw [hd]; exact h.mem⟩
  have a := hm.regs .X22 _ rfl
  sym_simp at a
  change s.data.regs.X22.toBitVec = st.regs.X22.toBitVec + 24#64 at a
  rw [ha] at a
  have a' : s.data.regs.X22.toBitVec = alphaPtr m (r + 1) := by
    rw [a]; simp only [alphaPtr, ← off_off, Nat.mul_add, Nat.mul_one]
  simp only [PcOk] at pc
  sym_simp at pc
  change s.pc = (if (st.regs.X22.toBitVec + 24#64) == st.regs.X23.toBitVec then
    Kraken.Labels.label! label_8 else Host.addrOf (k + b2Offset + b2.length)) at pc
  rw [ha, he, ← show alphaPtr m (r + 1) = alphaPtr m r + 24#64 by
    simp only [alphaPtr, Nat.mul_add, Nat.mul_one, ← off_off],
    alphaPtr_inj pre (by omega) le_rfl] at pc
  by_cases hend : r + 1 = rounds m
  · rw [ite_eq_left (by simp [hend])] at pc
    exact atPC (pc.trans (hp.label label_8_at)) (done _ (hend ▸ hround))
  · rw [ite_eq_right (by simp [hend])] at pc
    have hnext : k + b2Offset + b2.length = k + b3Offset := by rw [Nat.add_assoc]; rfl
    exact atPC (pc.trans (congrArg Host.addrOf hnext)) (more _ (by omega) hround a'
      ((hm.regs .X23 (.reg .X23) rfl).trans he))

private theorem runRounds (hp : Placed code k) (pre : FoldRowPre m)
    (hmul : Spec (Kraken.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (done : ∀ d, Round m (rounds m) d → Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b9Offset)⟩) :
    ∀ n r d, rounds m - r = n → r < rounds m → Round m r d →
      d.regs.X22.toBitVec = alphaPtr m r → d.regs.X23.toBitVec = alphaPtr m (rounds m) →
      Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b3Offset)⟩ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro r d hn hr h ha he
    refine roundHead hp pre hmul hr h ha he fun d' hf ha' he' ↦ roundNext hp pre hr hf ha' he' done ?_
    intro d'' hr' hf ha'' he''
    exact ih (rounds m - (r + 1)) (by omega) (r + 1) d'' rfl hr' hf ha'' he''

/-- The prologue and the nested loops deliver the final live lane (if any) to the result block. -/
theorem toResult (hp : Placed code k) (pre : FoldRowPre m)
    (hmul : Spec (Kraken.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (done : ∀ d, Round m (rounds m) d → Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b9Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨m, Host.addrOf (k + b0Offset)⟩ := by
  let E := Env.ofMachine m [(fb m, 144)]
  have hF := frame_ok pre.1 stackFrame
  have hwf : E.WF := wf_one hF.1 hF.2.1
  have hm : Match E entryS m := match_ofMachine ⟨rfl, fun _ ↦ frame_aligned pre.1 stackFrame rfl, trivial⟩
    (by change m.regs.SP.toBitVec = m.regs.SP.toBitVec - 144#64 + 144#64; rw [BitVec.sub_add_cancel])
    trivial trivial trivial trivial
  refine exec_then (b0_in_code.trans hp.1 (by decide)) run_b0 hwf hm fun s h pc ↦ ?_
  have hf : Fr m s.data := Frame.of_entry pre.1 stackFrame hwf h rfl b0_frame.1 b0_frame.2.2 b0_frame.2.1
  have hs := same_region h hwf (r := 0) rfl b0_frame.2.1
  have hround : Round m 0 s.data := ⟨hf, h.regs .X20 (.reg .X1) rfl, h.regs .X19 (.reg .X0) rfl,
    congrArg BitVec.toNat (h.regs .X21 (.reg .X2) rfl), fun j hj ↦ by
      have hin := lane_sub pre hj
      exact NativeRustcVm.ewOf_congr fun t ht ↦ hs _ (not_inRange_of_apart
        (apart_frame hin.2 stackFrame pre.1.2.1) hin.1.2 hF.2.1 ht)⟩
  simp only [PcOk] at pc
  sym_simp at pc
  change s.pc = (if m.regs.X4.toBitVec == 0#64 then Kraken.Labels.label! label_8
    else Host.addrOf (k + b0Offset + b0.length)) at pc
  rw [bv_beq_toNat] at pc
  have hn : m.regs.X4.toBitVec.toNat = rounds m := rfl
  rw [hn] at pc
  by_cases hz : rounds m = 0
  · have hb : s.pc = Kraken.Labels.label! label_8 := by simpa [hz] using pc
    exact atPC (hb.trans (hp.label label_8_at)) (done _ (hz.symm ▸ hround))
  · have hnext : k + b0Offset + b0.length = k + b1Offset := by rw [Nat.add_assoc]; rfl
    have hb : s.pc = Host.addrOf (k + b1Offset) := by simpa [hz, hnext] using pc
    have h3 := h.regs .X3 (.reg .X3) rfl
    have h4 := h.regs .X4 (.reg .X4) rfl
    refine exec_at (b1_in_code.trans hp.1 (by decide)) run_b1 (Env.wf_nil s.data) hb (match_nil s.data)
      fun t ht tp ↦ ?_
    have f := hf.of_regs (match_nil s.data) ht (Env.wf_nil s.data) rfl (by decide +kernel) rfl
    have hd := ht.dmem_eq (Env.wf_nil s.data) rfl
    have ha := ht.regs .X22 (.reg .X3) rfl
    have he := ht.regs .X23 _ rfl
    sym_simp at he
    change t.data.regs.X23.toBitVec = s.data.regs.X4.toBitVec * 24#64 + s.data.regs.X3.toBitVec at he
    change s.data.regs.X3.toBitVec = m.regs.X3.toBitVec at h3
    change s.data.regs.X4.toBitVec = m.regs.X4.toBitVec at h4
    rw [h3, h4, BitVec.add_comm] at he
    have he' : t.data.regs.X23.toBitVec = alphaPtr m (rounds m) := by
      rw [he]
      rw [BitVec.mul_comm, ← show BitVec.ofNat 64 (rounds m) = m.regs.X4.toBitVec by
        change BitVec.ofNat 64 m.regs.X4.toNat = _
        rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq], ← BitVec.ofNat_mul]
    refine atPC (tp.trans (hp.label label_3_at)) (runRounds hp pre hmul done _ 0 _ rfl
      (Nat.pos_of_ne_zero hz) ⟨f, (ht.regs .X20 (.reg .X20) rfl).trans hround.v,
        (ht.regs .X19 (.reg .X19) rfl).trans hround.o,
        (congrArg BitVec.toNat (ht.regs .X21 (.reg .X21) rfl)).trans hround.n,
        by rw [hd]; exact hround.mem⟩ ?_ he')
    rw [alphaPtr, Nat.mul_zero, off_zero, ← h3]
    exact ha

end

end NativeRustcVmArm.Whir.FoldRow
