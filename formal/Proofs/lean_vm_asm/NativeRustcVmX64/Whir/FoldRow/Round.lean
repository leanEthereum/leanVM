module

public import NativeRustcVmX64.Whir.FoldRow.Turn

namespace NativeRustcVmX64.Whir.FoldRow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.FoldRow NativeRustcVm.Whir
open NativeRustcVmX64.Field (frameEnv)
open NativeRustcVmX64.Arrays (keepsAll keepsRegs freeRegs eval_add eval_reg eval_lit eval_load
  eval_cmp_eq wordAt_of_write not_inRange_of_apart)

@[expose] public section

structure EInv (m : MachineData) (r : Nat) (st : MachineData) : Prop extends RBase m st where
  hr : r < rn m
  cursor : reg st .r9 = challenge m r
  active : reg st .rdx = BitVec.ofNat 64 (count m (r + 1))
  vecAt : LanesAt m st.dmem (lanes m (r + 1))

end

public section

variable {m : MachineData}

private theorem keep_b3 : keepsAll bodyS (after b3 bodyS) (freeRegs slots) = true := by native_decide
private theorem keep_b4 : keepsAll bodyS (after b4 bodyS) (freeRegs slots) = true := by native_decide
private theorem keep_b7 : keepsAll bodyS (after b7 bodyS) (freeRegs slots) = true := by native_decide

private theorem write_b5 :
    keepsRegs bodyS (after b5 bodyS) (.rsp :: freeRegs slots) = true ∧
    (∀ w ∈ (after b5 bodyS).mem, w.r = 0 ∧ 32 ≤ w.off ∧ w.off + w.n ≤ 48) ∧
    (∀ i < 8, findWrite 0 (32 + i) (after b5 bodyS).mem = some (.reg .r9, i)) ∧
    (∀ i < 8, findWrite 0 (40 + i) (after b5 bodyS).mem = some (.reg .rdx, i)) := by native_decide

/-- An arithmetic frame store in locals below the saved registers. -/
theorem Fr.writeLocal [Labels] {st d : MachineData} {S : SState} (h : Inputs m) (hf : Fr m st)
    (hm : Match (frameEnv m st frameBytes) S d)
    (hk : keepsRegs bodyS S (.rsp :: freeRegs slots) = true) {L : Nat} (hL : L ≤ 96)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ L) : Fr m d := by
  have hwf := hf.wf (vars := fun _ ↦ 0) (ret := 0) h.stk frame_le
  exact hf.of_write hf.mid_match hm hwf rfl hk (r := 0) rfl (by change L ≤ 152; omega) hw
    (fun p hp ↦ .inr (inRange_frame h.stk frame_le (hL.trans (by native_decide)) hp))
    (fun q hq j hj hp ↦ by
      rw [addr_add] at hp
      exact Arrays.not_inRange_above (by have := (slots_ok q hq).1; omega)
        (by change (fb m).toNat + (q.1 + j) < 2 ^ 64
            have hn : (fb m).toNat + 152 ≤ 2 ^ 64 := (frame_ok h.stk frame_le).2.1
            have hq' : q.1 + 8 ≤ 144 := (slots_ok q hq).2
            omega) hp)

/-- A store to frame region 0 does not change any vector lane. -/
theorem LanesAt.frame [Labels] {st d : MachineData} {f : Nat → NativeVm.Model.EW} {S : SState}
    (h : Inputs m) (hf : Fr m st) (hv : LanesAt m st.dmem f)
    (hm : Match (frameEnv m st frameBytes) S d) {L : Nat} (hL : L ≤ frameBytes)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ L) : LanesAt m d.dmem f := by
  have hwf := hf.wf (vars := fun _ ↦ 0) (ret := 0) h.stk frame_le
  refine hv.congr fun j hj ↦ hm.get?_mem0 hwf fun hw' ↦ ?_
  exact not_inRange_of_apart (Arrays.apart_mono h.vec.2 (by omega : foldRowStack ≤ foldRowStack + 8))
    h.vec.1.2 (NativeRustcVm.NoWrap.mono (stack_noWrap h.stk) (by omega)) hj
    (inRange_frame h.stk frame_le hL (Arrays.written_region0 rfl hwf (by change L ≤ 152; exact hL.trans (by native_decide)) hw hw'))

private theorem Body.transport {st d : MachineData} (hb : Body m st) (hf : Fr m d)
    (he : d.dmem = st.dmem) : Body m d :=
  ⟨hf, (by simpa only [Local, he] using hb.out), (by simpa only [Local, he] using hb.vec)⟩

private theorem RBase.transport {st d : MachineData} (hb : RBase m st) (hf : Fr m d)
    (he : d.dmem = st.dmem) (hr : reg d .r14 = reg st .r14) : RBase m d :=
  ⟨hb.toBody.transport hf he, (by simpa only [Local, he] using hb.last), hr.trans hb.vecReg⟩

private theorem ofNat_eq_test {u v : Nat} (hu : u < 2 ^ 64) (hv : v < 2 ^ 64) :
    (BitVec.ofNat 64 u == BitVec.ofNat 64 v) = decide (u = v) := by
  rw [bv_beq_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]

private theorem advance_address (b : BitVec 64) (i : Nat) :
    24#64 + (b + BitVec.ofNat 64 (24 * i)) = b + BitVec.ofNat 64 (24 * (i + 1)) := by
  rw [BitVec.add_comm, addr_add]
  congr 2

variable [Host] {k : Nat}

/-- The round's counter either takes the next turn or returns the completed vector. -/
private theorem increment (hp : Placed code k) (h : Inputs m) {st : MachineState} {r i : Nat}
    (hpc : st.pc = Host.addrOf (k + b7Offset)) (ht : TRegs m r i st.data)
    (hv : LanesAt m st.data.dmem (foldPart (alpha m r) (i + 1) (lanes m r))) :
    Eventually (step1 Host.exe) (fun s ↦
      (s.pc = Host.addrOf (k + b3Offset) ∧ EInv m r s.data) ∨
      (s.pc = Host.addrOf (k + b8Offset) ∧ TInv m r (i + 1) s.data)) st := by
  have hwf := ht.fr.wf (vars := fun _ ↦ 0) (ret := 0) h.stk frame_le
  have hm := ht.fr.mid_match (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (b7_in_code.trans hp.1 (by simp [b7])) run_b7 hwf (by intro l h; cases h) hpc hm
    fun s hm' hpc' ↦ .done _ ?_
  have hf := ht.fr.of_block hm hm' hwf rfl (after_eq run_b7 ▸ keep_b7)
  have hd : s.data.dmem = st.data.dmem := hm'.dmem_eq hwf rfl
  have hr14 : reg s.data .r14 = reg st.data .r14 := hm'.regs .r14 (.reg .r14) rfl
  have hb := ht.toRBase.transport hf hd hr14
  have hcur := (hm'.regs .r9 (.reg .r9) rfl).trans ht.cursor
  have hact := (hm'.regs .rdx (.reg .rdx) rfl).trans ht.active
  have hinc : (Sym.bin .add .W64 (.reg .r13) (.lit 1)).eval (frameEnv m st.data frameBytes) =
      BitVec.ofNat 64 (i + 1) := by
    rw [eval_add, eval_reg, eval_lit, Env.ofMachine_regs, show st.data.regs.get64 .r13 = _ from ht.index,
      BitVec.ofNat_add]
  have hhalf := half_le h r
  have hi := ht.hi
  simp only [PcOk, Nat.add_assoc, b7_next] at hpc'
  rw [eval_cmp_eq, hinc, eval_reg, Env.ofMachine_regs, show st.data.regs.get64 .rdx = _ from ht.active,
    ofNat_eq_test (by omega) (by omega)] at hpc'
  obtain ⟨hT, hF⟩ := Arrays.pc_cond hpc'
  by_cases hlast : i + 1 = count m (r + 1)
  · refine .inl ⟨(hT (by simp [hlast])).trans (hp.label label_7_at), hb, ht.hr, hcur, hact, ?_⟩
    rw [hd, lanes_succ h r, ← hlast]; exact hv
  · refine .inr ⟨hF (by simp [Ne.symm hlast]), ⟨⟨hb, ht.hr, by omega, hcur, hact,
      (hm'.regs .r13 (.bin .add .W64 (.reg .r13) (.lit 1)) rfl).trans hinc, ?_,
      (by simpa only [Local, hd] using ht.savedCursor), (by simpa only [Local, hd] using ht.savedActive)⟩,
      (by simpa only [hd] using hv)⟩⟩
    refine (hm'.regs .rbx (.bin .add .W64 (.lit 24) (.reg .rbx)) rfl).trans ?_
    rw [eval_add, eval_lit, eval_reg, Env.ofMachine_regs, show st.data.regs.get64 .rbx = _ from ht.laneOff,
      ← BitVec.ofNat_add]
    congr 1; omega

private theorem turns (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (h : Inputs m) {st : MachineState} {r : Nat} (hpc : st.pc = Host.addrOf (k + b8Offset))
    (ht : TInv m r 0 st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b3Offset) ∧ EInv m r s.data) st := by
  refine Sym.loop (fun n s ↦ ∃ i, n = count m (r + 1) - i ∧ s.pc = Host.addrOf (k + b8Offset) ∧
    TInv m r i s.data) (fun n s ⟨i, he, hpc, ht⟩ ↦ ?_) ⟨0, rfl, hpc, ht⟩
  refine (turn hp hmul h hpc ht).bind fun s1 ⟨hc, hregs, hv⟩ ↦ ?_
  refine (increment hp h hc hregs hv).mono fun s2 hs ↦ ?_
  rcases hs with he' | ⟨hc', ht'⟩
  · exact .inl he'
  · exact .inr ⟨_, by have := ht'.hi; omega, i + 1, rfl, hc', ht'⟩

/-- Start one round. The zero-length branch skips the multiply loop but still advances α. -/
theorem round (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (h : Inputs m) {st : MachineState} {r : Nat} (hpc : st.pc = Host.addrOf (k + b4Offset))
    (ht : RInv m r st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b3Offset) ∧ EInv m r s.data) st := by
  have hwf := ht.fr.wf (vars := fun _ ↦ 0) (ret := 0) h.stk frame_le
  have hm := ht.fr.mid_match (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (b4_in_code.trans hp.1 (by simp [b4])) run_b4 hwf (by intro l h; cases h) hpc hm
    fun s hm' hpc' ↦ ?_
  have hf := ht.fr.of_block hm hm' hwf rfl (after_eq run_b4 ▸ keep_b4)
  have hd : s.data.dmem = st.data.dmem := hm'.dmem_eq hwf rfl
  have hb := ht.toRBase.transport hf hd (hm'.regs .r14 (.reg .r14) rfl)
  have hcur := (hm'.regs .r9 (.reg .r9) rfl).trans ht.cursor
  have hshift : (Sym.bin .shr .W64 (.reg .rdx) (.lit 1)).eval (frameEnv m st.data frameBytes) =
      BitVec.ofNat 64 (count m (r + 1)) := by
    simp only [Sym.eval, BinOp.apply, low_W64, Env.ofMachine_regs,
      show st.data.regs.get64 .rdx = _ from ht.active]
    change (BitVec.ofNat 64 (count m r)) >>> 1 = _
    apply BitVec.eq_of_toNat_eq
    have hl := count_le h r
    have hn := half_le h r
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact (Nat.shiftRight_succ (n m) r).symm
  have hact := (hm'.regs .rdx (.bin .shr .W64 (.reg .rdx) (.lit 1)) rfl).trans hshift
  have hhalf := half_le h r
  simp only [PcOk, Nat.add_assoc, b4_next] at hpc'
  rw [eval_cmp_eq, hshift, eval_lit, ofNat_eq_test (by omega) (by native_decide)] at hpc'
  obtain ⟨hT, hF⟩ := Arrays.pc_cond hpc'
  by_cases hz : count m (r + 1) = 0
  · refine .done _ ⟨(hT (by simp [hz])).trans (hp.label label_7_at), hb, ht.hr, hcur, hact, ?_⟩
    rw [hd, lanes_succ h r, hz, foldPart_zero]; exact ht.vecAt
  have hwf' := hf.wf (vars := fun _ ↦ 0) (ret := 0) h.stk frame_le
  refine exec_at (b5_in_code.trans hp.1 (by simp [b5])) run_b5 hwf' (by intro l h; cases h)
    (hF (by simp [hz])) hf.mid_match fun s1 hm1 hpc1 ↦ ?_
  obtain ⟨hkr, hwr, hw0, hw1⟩ := after_eq run_b5 ▸ write_b5
  have hf1 := Fr.writeLocal h hf hm1 hkr (L := 48) (by native_decide)
    (fun w hw ↦ ⟨(hwr w hw).1, (hwr w hw).2.2⟩)
  have hl {j : Nat} {w : BitVec 64} (hj : j + 8 ≤ 32) (hw : Local m s.data j w) : Local m s1.data j w := by
    intro l hl
    rw [NativeRustcVm.length_wordBytes] at hl
    rw [addr_add, Match.keep hm1 hwf' (r := 0) rfl (o := j) (len := 8) (by change j + 8 ≤ 152; omega)
      (fun w hmem ↦ ⟨(hwr w hmem).1, .inr (by have := (hwr w hmem).2.1; omega)⟩) l hl, ← addr_add]
    exact hw l (by rw [NativeRustcVm.length_wordBytes]; exact hl)
  have hsC : Local m s1.data 32 (challenge m r) := by
    have hs := wordAt_of_write hm1 (r := 0) (o := 32) rfl (by native_decide) hw0
    rwa [eval_reg, Env.ofMachine_regs, show s.data.regs.get64 .r9 = _ from hcur] at hs
  have hsA : Local m s1.data 40 (BitVec.ofNat 64 (count m (r + 1))) := by
    have hs := wordAt_of_write hm1 (r := 0) (o := 40) rfl (by native_decide) hw1
    rwa [eval_reg, Env.ofMachine_regs, show s.data.regs.get64 .rdx = _ from hact] at hs
  refine turns hp hmul h (hpc1.trans (hp.label label_4_at)) ?_
  refine ⟨⟨⟨⟨hf1, hl (by native_decide) hb.out, hl (by native_decide) hb.vec⟩, hl (by native_decide) hb.last,
      (hm1.regs .r14 (.reg .r14) rfl).trans hb.vecReg⟩, ht.hr, by omega,
      (hm1.regs .r9 (.reg .r9) rfl).trans hcur, (hm1.regs .rdx (.reg .rdx) rfl).trans hact,
      hm1.regs .r13 (.lit 0) rfl, hm1.regs .rbx (.lit 16) rfl, hsC, hsA⟩, ?_⟩
  rw [foldPart_zero]
  exact LanesAt.frame h hf (by simpa only [hd] using ht.vecAt) hm1 (L := 48) (by native_decide)
    (fun w hw ↦ ⟨(hwr w hw).1, (hwr w hw).2.2⟩)

private theorem next (hp : Placed code k) (h : Inputs m) {st : MachineState} {r : Nat}
    (hpc : st.pc = Host.addrOf (k + b3Offset)) (ht : EInv m r st.data) :
    Eventually (step1 Host.exe) (fun s ↦
      (s.pc = Host.addrOf (k + b11Offset) ∧ Done m s.data) ∨
      (s.pc = Host.addrOf (k + b4Offset) ∧ RInv m (r + 1) s.data)) st := by
  have hwf := ht.fr.wf (vars := fun _ ↦ 0) (ret := 0) h.stk frame_le
  have hm := ht.fr.mid_match (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) run_b3 hwf (by intro l h; cases h) hpc hm
    fun s hm' hpc' ↦ .done _ ?_
  have hf := ht.fr.of_block hm hm' hwf rfl (after_eq run_b3 ▸ keep_b3)
  have hd : s.data.dmem = st.data.dmem := hm'.dmem_eq hwf rfl
  have hb := ht.toRBase.transport hf hd (hm'.regs .r14 (.reg .r14) rfl)
  have hact := (hm'.regs .rdx (.reg .rdx) rfl).trans ht.active
  have hcur : (Sym.bin .add .W64 (.lit 24) (.reg .r9)).eval (frameEnv m st.data frameBytes) =
      challenge m (r + 1) := by
    rw [eval_add, eval_lit, eval_reg, Env.ofMachine_regs, show st.data.regs.get64 .r9 = _ from ht.cursor]
    exact advance_address _ _
  have hlast : (frameEnv m st.data frameBytes).load 0 24 8 = challenge m (rn m) := ht.last.load
  have hr := ht.hr
  have hn : rn m ≤ 6 := h.rounds
  simp only [PcOk, Nat.add_assoc, b3_next] at hpc'
  rw [eval_cmp_eq, hcur, eval_load, hlast, Arrays.beq_add_left,
    ofNat_eq_test (by omega) (by omega)] at hpc'
  obtain ⟨hT, hF⟩ := Arrays.pc_cond hpc'
  by_cases he : r + 1 = rn m
  · refine .inl ⟨(hT (by simp [he])).trans (hp.label label_8_at), hb.toBody, ?_, ?_⟩
    · rw [← he]; exact hact
    · rw [hd, ← he]; exact ht.vecAt
  · have hne : 24 * (r + 1) ≠ 24 * rn m := by omega
    exact .inr ⟨hF (by simp [hne]), hb, by omega,
      (hm'.regs .r9 (.bin .add .W64 (.lit 24) (.reg .r9)) rfl).trans hcur,
      hact, by simpa only [hd] using ht.vecAt⟩

/-- Iterate the remaining plain challenges. -/
theorem rounds (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (h : Inputs m) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b4Offset))
    (ht : RInv m 0 st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b11Offset) ∧ Done m s.data) st := by
  refine Sym.loop (fun n s ↦ ∃ r, n = rn m - r ∧ s.pc = Host.addrOf (k + b4Offset) ∧ RInv m r s.data)
    (fun n s ⟨r, hn, hpc, ht⟩ ↦ ?_) ⟨0, rfl, hpc, ht⟩
  refine (round hp hmul h hpc ht).bind fun s1 ⟨hc, he⟩ ↦ ?_
  refine (next hp h hc he).mono fun s2 hs ↦ ?_
  rcases hs with hd | ⟨hc', ht'⟩
  · exact .inl hd
  · exact .inr ⟨_, by have := ht'.hr; omega, r + 1, rfl, hc', ht'⟩

end
end NativeRustcVmX64.Whir.FoldRow
