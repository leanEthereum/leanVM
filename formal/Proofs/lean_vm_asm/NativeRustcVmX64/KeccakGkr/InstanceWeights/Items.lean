module

public import NativeRustcVmX64.KeccakGkr.InstanceWeights.Exec
public import NativeRustcVmX64.KeccakGkr.InstanceWeights.Mask
public import NativeRustcVmX64.KeccakGkr.Common

/-! The 24 turns of the inner loop, one conditional power contribution per turn. -/

namespace NativeRustcVmX64.KeccakGkr.InstanceWeights

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.InstanceWeights
open NativeRustcVm.Transcript (off off_add off_off off_zero toNat_off)

public section

theorem atoms_eq [Labels] {env : Env} {S : SState} {d : MachineData} {rs : List Reg64}
    (hm : Match env S d) (h : atoms S rs = true) {r : Reg64} (hr : r ∈ rs) :
    reg d r = env.regs r := by
  have he := List.all_eq_true.mp h r hr
  exact hm.regs r _ (beq_iff_eq.mp he)

theorem powers_size (s : EW) (n : Nat) : (powers s n).size = n := by
  unfold powers
  suffices ∀ (l : List Nat) (acc : Array EW × EW),
      (l.foldl (fun (acc : Array EW × EW) _ ↦ (acc.1.push acc.2, acc.2 * s)) acc).1.size =
        acc.1.size + l.length by
    rw [this]; simp
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x l ih => intro acc; rw [List.foldl_cons, ih]; simp; omega

theorem iw_size (s : EW) : (keccakInstanceWeights s).size = 16 := by
  simp [keccakInstanceWeights, rmfeEmbedW, NativeVm.Equiv.rmfeEmbed_length]

/-- The mask's bit tested by `bt`. -/
theorem mask_bit {e j : Nat} (hj : j < 24) :
    CmpOp.apply .bit .W64 (rmfeEmbedW.getD e 0).toBitVec (BitVec.ofNat 64 j) = (iwMask e).testBit j := by
  simp only [CmpOp.apply, low_W64, Width.bits, toNat_ofNat_lt (show j < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show j < 64 by omega), iwMask, Nat.testBit_mod_two_pow, decide_eq_true hj,
    Bool.true_and, BitVec.getLsbD, UInt64.toNat_toBitVec]

/-- Running XORs at the top of the bit loop. `d` is the state that began the loop. -/
structure BitHead (d : MachineData) (p : BitVec 64) (s : EW) (e j : Nat) (st : MachineData) : Prop where
  same : st.dmem = d.dmem
  stable : ∀ r ∈ outerRegs ++ [.r12, .r8], reg st r = reg d r
  r9 : reg st .r9 = off p (24 * j + 16)
  r10 : reg st .r10 = BitVec.ofNat 64 j
  rdx : reg st .rdx = (partialWeight s e j).c0.toBitVec
  rsi : reg st .rsi = (partialWeight s e j).c1.toBitVec
  rdi : reg st .rdi = (partialWeight s e j).c2.toBitVec

private structure Loaded (d : MachineData) (v : EW) (st : MachineData) : Prop where
  same : st.dmem = d.dmem
  stable : ∀ r ∈ bitRegs, reg st r = reg d r
  r11 : reg st .r11 = v.c0.toBitVec
  r15 : reg st .r15 = v.c1.toBitVec
  r13 : reg st .r13 = v.c2.toBitVec

variable [Host] {k : Nat}

private theorem read_power (hp : Placed code k) {st : MachineState} {b : BitVec 64} {v : EW}
    (hc : st.pc = Host.addrOf (k + b8Offset)) (hmap : NativeRustcVm.Mapped st.data.dmem b 24)
    (hnw : NativeRustcVm.NoWrap b 24) (hr9 : reg st.data .r9 = off b 16)
    (hv : NativeRustcVm.EWAt st.data.dmem b v) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b9Offset) ∧ Loaded st.data v u.data) st := by
  let env := Env.ofMachine st.data [(b, 24)] (fun _ ↦ 0) 0
  have wf : env.WF := Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  refine exec_at (infix_of b8_in_code (by simp [b8]) hp) exit_b8 wf nofun hc
    (match_ofMachine ⟨rfl, trivial⟩ ⟨hr9, trivial⟩ trivial trivial trivial) fun u hm hc' ↦ ?_
  obtain ⟨hmem, hat, h9, h11, h15, h13⟩ := ok_b8
  obtain ⟨hw0, hw1, hw2⟩ := NativeRustcVm.ewAt_iff.mp hv
  have hl0 := load_of_wordAt (env := env) (r := 0) (o := 0) (by rwa [← off_zero b] at hw0)
  have hl1 := load_of_wordAt (env := env) (r := 0) (o := 8) hw1
  have hl2 := load_of_wordAt (env := env) (r := 0) (o := 16) hw2
  simp only [PcOk] at hc'
  refine .done _ ⟨hc'.trans (by rw [Nat.add_assoc, b8_next]),
    hm.dmem_eq wf hmem, ?_, (hm.regs _ _ h11).trans hl0, (hm.regs _ _ h15).trans hl1,
    (hm.regs _ _ h13).trans hl2⟩
  intro r hr
  by_cases he : r = .r9
  · subst r
    exact (hm.regs _ _ h9).trans hr9.symm
  · exact atoms_eq hm hat (by cases r <;> simp [bitRegs, outerRegs] at he hr ⊢)

private theorem no_power (hp : Placed code k) {st : MachineState}
    (hc : st.pc = Host.addrOf (k + b11Offset)) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b9Offset) ∧ Loaded st.data 0 u.data) st := by
  refine exec_at (infix_of b11_in_code (by simp [b11]) hp) exit_b11 (Env.wf_nil _) nofun hc
    (match_nil _) fun u hm hc' ↦ ?_
  obtain ⟨hmem, hat, h11, h15, h13⟩ := ok_b11
  refine .done _ ⟨hc'.trans (label_of_infix hp b9_in_code rfl), hm.dmem_eq (Env.wf_nil _) hmem,
    fun _ hr ↦ atoms_eq hm hat hr, hm.regs _ _ h11, hm.regs _ _ h15, hm.regs _ _ h13⟩

private theorem bit_select (hp : Placed code k) {st : MachineState} {b : BitVec 64} {v : EW} {j e : Nat}
    (hc : st.pc = Host.addrOf (k + b10Offset)) (hj : j < 24)
    (h8 : reg st.data .r8 = (rmfeEmbedW.getD e 0).toBitVec)
    (h10 : reg st.data .r10 = BitVec.ofNat 64 j)
    (hmap : NativeRustcVm.Mapped st.data.dmem b 24) (hnw : NativeRustcVm.NoWrap b 24)
    (hr9 : reg st.data .r9 = off b 16) (hv : NativeRustcVm.EWAt st.data.dmem b v) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b9Offset) ∧
      Loaded st.data (if (iwMask e).testBit j then v else 0) u.data) st := by
  refine exec_at (infix_of b10_in_code (by simp [b10]) hp) exit_b10 (Env.wf_nil _) nofun hc
    (match_nil _) fun t hm hpc ↦ ?_
  obtain ⟨hmem, hat⟩ := ok_b10
  have hd := hm.dmem_eq (Env.wf_nil _) hmem
  have hs (r : Reg64) : reg t.data r = reg st.data r := atoms_eq hm hat (by cases r <;> simp [allRegs])
  have heval : (SBool.cmp .bit .W64 (.reg .r8) (.reg .r10)).eval
      (Env.ofMachine st.data [] (fun _ ↦ 0) 0) = (iwMask e).testBit j := by
    change CmpOp.apply .bit .W64 (reg st.data .r8) (reg st.data .r10) = _
    rw [h8, h10, mask_bit hj]
  simp only [PcOk, heval] at hpc
  have finish (x : EW) : Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b9Offset) ∧
      Loaded t.data x u.data) t → Eventually (step1 Host.exe)
      (fun u ↦ u.pc = Host.addrOf (k + b9Offset) ∧ Loaded st.data x u.data) t :=
    fun h ↦ h.mono fun _ ⟨hc, hi⟩ ↦ ⟨hc, hi.same.trans hd, fun r hr ↦ (hi.stable r hr).trans (hs r),
      hi.r11, hi.r15, hi.r13⟩
  cases hb : (iwMask e).testBit j
  · simp only [hb, Bool.false_eq_true, ite_false] at hpc ⊢
    exact finish 0 (no_power hp (hpc.trans (by rw [Nat.add_assoc, b10_next])))
  · simp only [hb, ite_true] at hpc ⊢
    exact finish v (read_power hp (hpc.trans (label_of_infix hp b8_in_code rfl)) (hd.symm ▸ hmap) hnw
      ((hs .r9).trans hr9) (hd.symm ▸ hv))

private theorem bit_step (hp : Placed code k) {d : MachineData} {p : BitVec 64} {s : EW} {e j : Nat}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b10Offset)) (hj : j < 24)
    (hI : BitHead d p s e j st.data) (h8 : reg d .r8 = (rmfeEmbedW.getD e 0).toBitVec)
    (hpow : NativeRustcVm.EWsAt d.dmem p (powers s 24).toList)
    (hmap : NativeRustcVm.Mapped d.dmem p 576) (hnw : NativeRustcVm.NoWrap p 576) :
    Eventually (step1 Host.exe) (fun u ↦ ((j + 1 < 24 ∧ u.pc = Host.addrOf (k + b10Offset)) ∨
        (j + 1 = 24 ∧ u.pc = Host.addrOf (k + b5Offset))) ∧ BitHead d p s e (j + 1) u.data) st := by
  let b := off p (24 * j)
  have hv := ewsAt_getD hpow (i := j) (by rw [powers_size]; exact hj)
  have hbn : NativeRustcVm.NoWrap b 24 := by
    change p.toNat + 576 ≤ 2 ^ 64 at hnw
    unfold NativeRustcVm.NoWrap
    rw [show b.toNat = p.toNat + 24 * j from toNat_off (by omega)]
    omega
  refine (bit_select hp hpc hj ((hI.stable .r8 (by simp [outerRegs])).trans h8) hI.r10
    (hI.same.symm ▸ mapped_off hmap (by omega)) hbn (by rw [off_off]; exact hI.r9)
    (hI.same.symm ▸ hv)).bind fun t ⟨htpc, ht⟩ ↦ ?_
  refine exec_at (infix_of b9_in_code (by simp [b9]) hp) exit_b9 (Env.wf_nil _) nofun htpc
    (match_nil _) fun u hm hc' ↦ ?_
  obtain ⟨hmem, hat, h10', h9', hdx, hsi, hdi⟩ := ok_b9
  have hreg (r : Reg64) (hr : r ∈ outerRegs ++ [.r12, .r8]) : reg u.data r = reg d r :=
    (atoms_eq hm hat hr).trans ((ht.stable r (by
      simp only [bitRegs, List.mem_append] at hr ⊢
      exact hr.elim Or.inl (fun h ↦ Or.inr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)))).trans
      (hI.stable r hr))
  have hr10 := (ht.stable .r10 (by simp [bitRegs, outerRegs])).trans hI.r10
  have hr9 := (ht.stable .r9 (by simp [bitRegs, outerRegs])).trans hI.r9
  have hB : BitHead d p s e (j + 1) u.data := by
    refine ⟨(hm.dmem_eq (Env.wf_nil _) hmem).trans (ht.same.trans hI.same), hreg, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show reg u.data .r9 = _ from hm.regs _ _ h9']
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
      rw [show t.data.regs.get64 .r9 = _ from hr9, BitVec.add_comm, off_add]
      congr 1
    · rw [show reg u.data .r10 = _ from hm.regs _ _ h10']
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
      rw [show t.data.regs.get64 .r10 = _ from hr10, add_ofNat']
    · rw [show reg u.data .rdx = _ from hm.regs _ _ hdx, partialWeight_succ]
      change t.data.regs.get64 .rdx ^^^ t.data.regs.get64 .r11 = _
      rw [show t.data.regs.get64 .rdx = _ from (ht.stable .rdx (by simp [bitRegs, outerRegs])).trans hI.rdx,
        show t.data.regs.get64 .r11 = _ from ht.r11]
      exact (UInt64.toBitVec_xor _ _).symm
    · rw [show reg u.data .rsi = _ from hm.regs _ _ hsi, partialWeight_succ]
      change t.data.regs.get64 .rsi ^^^ t.data.regs.get64 .r15 = _
      rw [show t.data.regs.get64 .rsi = _ from (ht.stable .rsi (by simp [bitRegs, outerRegs])).trans hI.rsi,
        show t.data.regs.get64 .r15 = _ from ht.r15]
      exact (UInt64.toBitVec_xor _ _).symm
    · rw [show reg u.data .rdi = _ from hm.regs _ _ hdi, partialWeight_succ]
      change t.data.regs.get64 .rdi ^^^ t.data.regs.get64 .r13 = _
      rw [show t.data.regs.get64 .rdi = _ from (ht.stable .rdi (by simp [bitRegs, outerRegs])).trans hI.rdi,
        show t.data.regs.get64 .r13 = _ from ht.r13]
      exact (UInt64.toBitVec_xor _ _).symm
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64,
    Env.ofMachine_regs] at hc'
  rw [show t.data.regs.get64 .r10 = _ from hr10, add_ofNat', beq_ofNat (by omega) (by omega)] at hc'
  by_cases hj' : j + 1 = 24
  · rw [decide_eq_true hj'] at hc'
    exact .done _ ⟨Or.inr ⟨hj', hc'.trans (label_of_infix hp b5_in_code rfl)⟩, hB⟩
  · rw [decide_eq_false hj'] at hc'
    simp only [Bool.false_eq_true, ite_false] at hc'
    exact .done _ ⟨Or.inl ⟨by omega, hc'.trans (by rw [Nat.add_assoc, b9_next])⟩, hB⟩

/-- The sum of the selected powers, in the registers at the weight's store. -/
theorem bit_loop (hp : Placed code k) {p : BitVec 64} {s : EW} {e : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b10Offset)) (hI : BitHead st.data p s e 0 st.data)
    (h8 : reg st.data .r8 = (rmfeEmbedW.getD e 0).toBitVec)
    (hpow : NativeRustcVm.EWsAt st.data.dmem p (powers s 24).toList)
    (hmap : NativeRustcVm.Mapped st.data.dmem p 576) (hnw : NativeRustcVm.NoWrap p 576) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b5Offset) ∧
      BitHead st.data p s e 24 u.data) st :=
  loop (fun n u ↦ ∃ j, n = 24 - j ∧ j < 24 ∧ u.pc = Host.addrOf (k + b10Offset) ∧
      BitHead st.data p s e j u.data)
    (fun _ _ ⟨j, hn, hj, hpc, hI⟩ ↦ (bit_step hp hpc hj hI h8 hpow hmap hnw).mono fun _ ⟨h, hI⟩ ↦ by
      rcases h with ⟨hlt, hpc⟩ | ⟨heq, hpc⟩
      · exact Or.inr ⟨24 - (j + 1), by omega, j + 1, rfl, hlt, hpc, hI⟩
      · exact Or.inl ⟨hpc, heq ▸ hI⟩)
    ⟨0, rfl, by native_decide, hpc, hI⟩

end

end NativeRustcVmX64.KeccakGkr.InstanceWeights
