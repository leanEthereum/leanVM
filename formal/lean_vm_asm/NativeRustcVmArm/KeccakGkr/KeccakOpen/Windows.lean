module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows.Slots

/-! `keccak_open` adds each input word's one or two lane windows to the committed slice row. -/

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVm (Region WordAt EWsAt)
open NativeRustcVm.KeccakGkr (off addInputWindows)
open NativeVm.Math.Keccak (wordsPrefix_size windowPrefix_size)
open NativeRustcVmArm.Vm.KeccakOpen Windows
open LeanVM.Protocol.Verifier (keccakInputWords)

public section

variable [Host] {k : Nat} {a : Region} {s : TState} {inst iw weights inputRow row p sl : Array EW}
  {first claim : KeccakClaimW} {m : MachineData} {t : TState} {gamma value : EW}

private theorem word_done (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m)
    (hiw : iw.size = keccakInputWords) (hweights : weights.size = 64) (hin : inputRow.size = 64)
    {n : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + b22Offset))
    (hI : Fixed a m t p sl gamma value iw weights inputRow st.data)
    (hn : WordAt st.data.dmem (loc m 120) (UInt64.ofBitVec (BitVec.ofNat 64 n)))
    (hnl : n ≤ 21) (hr : EWsAt st.data.dmem (comRowA m) (wordPrefix gamma iw weights row n).toList) :
    Eventually (step1 Host.exe) (fun u ↦
      (if n = 21 then u.pc = Host.addrOf (k + b36Offset) else u.pc = Host.addrOf (k + b23Offset)) ∧
      Fixed a m t p sl gamma value iw weights inputRow u.data ∧
      u.data.regs.X9.toBitVec = BitVec.ofNat 64 n ∧ u.data.regs.X28.toBitVec = eqA m ∧
      u.data.regs.X22.toBitVec = oA m ∧ EWsAt u.data.dmem (comRowA m) (wordPrefix gamma iw weights row n).toList) st := by
  obtain ⟨he, hm⟩ := match_body h hI.body
  let env := Env.ofMachine st.data [(fbA m, 296)]
  have hl : env.load 0 120 8 = BitVec.ofNat 64 n := Sumcheck.load_word hn
  refine exec_at (b22_in_code.trans hp.1 (by simp [b22])) e22 he hpc hm fun u hu hpu ↦ ?_
  have hb := hI.body.of_block hm hu he rfl all_slots (by decide)
  have hd := hu.dmem_eq he rfl
  have hk := KeccakGkr.Match.regs_keep hm hu [.X19, .X24, .X26] (by decide)
  have hIu := hI.advance h hiw hweights hin hb (hd ▸ fun _ hq ↦ hq)
    (NativeRustcVm.SameOutside.of_eq hd _) (hk .X19 (by simp)) (hk .X24 (by simp)) (hk .X26 (by simp))
  have h9 : u.data.regs.X9.toBitVec = BitVec.ofNat 64 n := (hu.regs .X9 (.load 0 120 8) rfl).trans hl
  have h22 : u.data.regs.X22.toBitVec = oA m :=
    (hu.regs .X22 (.load 0 48 8) rfl).trans (Sumcheck.load_word hI.data.w48)
  have h28 : u.data.regs.X28.toBitVec = eqA m :=
    (hu.regs .X28 (.load 0 88 8) rfl).trans (Sumcheck.load_word hI.data.w88)
  have hbranch : u.pc = if (BitVec.ofNat 64 n == 21#64) = true then
      Labels.label label_20 else Host.addrOf (k + b23Offset) := by
    simp only [PcOk] at hpu
    sym_simp at hpu
    rw [hl] at hpu
    exact hpu
  refine .done _ ⟨?_, hIu, h9, h28, h22, hd ▸ hr⟩
  by_cases hn' : n = 21
  · subst n
    simpa only [ite_true, beq_self_eq_true, hp.label (j := b36Offset) label_20_at] using hbranch
  · rw [ite_eq_right hn']
    apply (pc_cond hbranch).2
    intro heq
    have hbv := congrArg BitVec.toNat (beq_iff_eq.mp heq)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)] at hbv
    omega

private theorem choose_second (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m)
    (hiw : iw.size = keccakInputWords) (hweights : weights.size = 64) (hin : inputRow.size = 64)
    {v : Nat} (hv : v < 21) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b30Offset))
    (hI : Fixed a m t p sl gamma value iw weights inputRow st.data)
    (h23 : st.data.regs.X23.toBitVec = BitVec.ofNat 64 v)
    (hsp : Spills m v (wordWeight gamma iw v) st.data) (hr : EWsAt st.data.dmem (comRowA m) row.toList) :
    Eventually (step1 Host.exe) (fun u ↦
      (if splitWord v then u.pc = Host.addrOf (k + b31Offset) else u.pc = Host.addrOf (k + b22Offset)) ∧
      Fixed a m t p sl gamma value iw weights inputRow u.data ∧
      Spills m v (wordWeight gamma iw v) u.data ∧ EWsAt u.data.dmem (comRowA m) row.toList) st := by
  let env := Env.ofMachine st.data []
  have he : env.WF := Env.wf_of trivial .nil
  have hm : Match env regsS st.data := match_ofMachine trivial rfl trivial trivial trivial trivial
  refine exec_at (b30_in_code.trans hp.1 (by simp [b30])) e30 he hpc hm fun u hu hpu ↦ ?_
  have hb := hI.body.of_block hm hu he rfl all_slots (by decide)
  have hd := hu.dmem_eq he rfl
  have hk := KeccakGkr.Match.regs_keep hm hu [.X19, .X24, .X26] (by decide)
  have hIu := hI.advance h hiw hweights hin hb (hd ▸ fun _ hq ↦ hq)
    (NativeRustcVm.SameOutside.of_eq hd _) (hk .X19 (by simp)) (hk .X24 (by simp)) (hk .X26 (by simp))
  have hbranch : u.pc = if (!(CmpOp.apply .addC .W64 (BitVec.ofNat 64 v - 17#64) 2#64)) = true then
      Labels.label label_12 else Host.addrOf (k + b31Offset) := by
    simp only [PcOk, SBool.eval, Sym.eval, BinOp.apply, low_W64, ext_W64] at hpu
    rw [show env.regs .X23 = _ from h23] at hpu
    exact hpu
  refine .done _ ⟨?_, hIu, hsp.keep h (NativeRustcVm.SameOutside.of_eq hd _), hd ▸ hr⟩
  by_cases hs : splitWord v
  · rw [ite_eq_left hs]
    exact (pc_cond hbranch).2 (by simp [(carry_second hv).2 hs])
  · rw [ite_eq_right hs]
    apply ((pc_cond hbranch).1 ?_).trans (hp.label (j := b22Offset) label_12_at)
    have hc : CmpOp.apply .addC .W64 (BitVec.ofNat 64 v - 17#64) 2#64 = false :=
      Bool.eq_false_iff.mpr fun hc ↦ hs ((carry_second hv).1 hc)
    simp [hc]

private theorem second_done (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m)
    (hiw : iw.size = keccakInputWords) (hweights : weights.size = 64) (hin : inputRow.size = 64)
    {v : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + b35Offset))
    (hI : Fixed a m t p sl gamma value iw weights inputRow st.data)
    (hsp : Spills m v (wordWeight gamma iw v) st.data) (hr : EWsAt st.data.dmem (comRowA m) row.toList) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b22Offset) ∧
      Fixed a m t p sl gamma value iw weights inputRow u.data ∧
      Spills m v (wordWeight gamma iw v) u.data ∧ EWsAt u.data.dmem (comRowA m) row.toList) st := by
  let env := Env.ofMachine st.data []
  have he : env.WF := Env.wf_of trivial .nil
  have hm : Match env regsS st.data := match_ofMachine trivial rfl trivial trivial trivial trivial
  refine exec_at (b35_in_code.trans hp.1 (by simp [b35])) e35 he hpc hm fun u hu hpu ↦ ?_
  have hb := hI.body.of_block hm hu he rfl all_slots (by decide)
  have hd := hu.dmem_eq he rfl
  have hk := KeccakGkr.Match.regs_keep hm hu [.X19, .X24, .X26] (by decide)
  have hIu := hI.advance h hiw hweights hin hb (hd ▸ fun _ hq ↦ hq)
    (NativeRustcVm.SameOutside.of_eq hd _) (hk .X19 (by simp)) (hk .X24 (by simp)) (hk .X26 (by simp))
  exact .done _ ⟨hpu.trans (hp.label (j := b22Offset) label_12_at), hIu,
    hsp.keep h (NativeRustcVm.SameOutside.of_eq hd _), hd ▸ hr⟩

private theorem word_step (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m)
    (hmul : MulSpec) (hiw : iw.size = keccakInputWords) (hweights : weights.size = 64)
    (hin : inputRow.size = 64) (hrow : row.size = 64) {v : Nat} (hv : v < 21) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b23Offset)) (hI : Fixed a m t p sl gamma value iw weights inputRow st.data)
    (h9 : st.data.regs.X9.toBitVec = BitVec.ofNat 64 v) (h28 : st.data.regs.X28.toBitVec = eqA m)
    (hr : EWsAt st.data.dmem (comRowA m) (wordPrefix gamma iw weights row v).toList) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b22Offset) ∧
      Fixed a m t p sl gamma value iw weights inputRow u.data ∧ Spills m v (wordWeight gamma iw v) u.data ∧
      EWsAt u.data.dmem (comRowA m) (wordPrefix gamma iw weights row (v + 1)).toList) st := by
  have hsize : (wordPrefix gamma iw weights row v).size = 64 := by
    simpa only [wordPrefix, wordsPrefix_size] using hrow
  refine (weight_mul hp h hmul hiw hweights hin hsize hv hpc hI h9 h28 hr).bind
    fun u ⟨hpu, hu, hru, h0, h1, h20, h21, h28'⟩ ↦ ?_
  refine (first_guards hp h hiw hweights hin hv hpu hu hru h0 h1 h20 h21 h28').bind
    fun z ⟨hpz, hz, hrz, ha⟩ ↦ ?_
  refine (first_setup hp h hmul hiw hweights hin hsize hv hpz hz hrz ha).bind
    fun x ⟨hpx, hx, hsp, h23, hb⟩ ↦ ?_
  obtain ⟨_, hlen, hto, hfit⟩ := first_fits hv
  have hto' : (firstWin v).toBit + (firstWin v).len ≤ 64 := by omega
  refine (bits_run hp h hmul .first hsize hfit hto' hlen hpx hb).bind fun y ⟨hpy, ht, hby, hry⟩ ↦ ?_
  have hIy := hx.advance h hiw hweights hin hby ht.kept
    (NativeRustcVm.SameOutside.mono ht.same fun _ hq ↦ .inl hq) ht.x19 ht.x24 ht.x26
  have hspy := hsp.keep h ht.same
  have h23' := (congrArg UInt64.toBitVec ht.x23).trans h23
  refine (choose_second hp h hiw hweights hin hv hpy hIy h23' hspy hry).bind fun q ⟨hpq, hIq, hspq, hrq⟩ ↦ ?_
  by_cases hs : splitWord v
  · rw [ite_eq_left hs] at hpq
    have hsize' : (window (wordPrefix gamma iw weights row v) (firstWin v)
        (scale gamma iw weights v (firstWin v))).size = 64 := by simpa only [window, windowPrefix_size] using hsize
    refine (second_setup hp h hmul hiw hweights hin hsize' hv hs hpq hIq hrq hspq).bind fun w ⟨hpw, hIw, hspw, hbw⟩ ↦ ?_
    obtain ⟨_, hlen', hfrom', hfit'⟩ := second_fits hv hs
    have hfrom'' : (secondWin v).fromBit + (secondWin v).len ≤ 64 := by omega
    refine (bits_run hp h hmul .second hsize' hfrom'' hfit' hlen' hpw hbw).bind fun z ⟨hpz, ht', hbz, hrz⟩ ↦ ?_
    have hIz := hIw.advance h hiw hweights hin hbz ht'.kept
      (NativeRustcVm.SameOutside.mono ht'.same fun _ hq ↦ .inl hq) ht'.x19 ht'.x24 ht'.x26
    refine (second_done hp h hiw hweights hin hpz hIz (hspw.keep h ht'.same) hrz).bind fun u ⟨hpu, hu, hspu, hru⟩ ↦ ?_
    exact .done _ ⟨hpu, hu, hspu, by simpa only [prefix_succ gamma iw weights row hv, hs, ite_true] using hru⟩
  · rw [ite_eq_right hs] at hpq
    exact .done _ ⟨hpq, hIq, hspq, by simpa only [prefix_succ gamma iw weights row hv, hs, ite_false] using hrq⟩

private theorem word_loop (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m)
    (hmul : MulSpec) (hiw : iw.size = keccakInputWords) (hweights : weights.size = 64)
    (hin : inputRow.size = 64) (hrow : row.size = 64) {v : Nat} (hv : v < 21) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b23Offset)) (hI : Fixed a m t p sl gamma value iw weights inputRow st.data)
    (h9 : st.data.regs.X9.toBitVec = BitVec.ofNat 64 v) (h28 : st.data.regs.X28.toBitVec = eqA m)
    (hr : EWsAt st.data.dmem (comRowA m) (wordPrefix gamma iw weights row v).toList) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b36Offset) ∧
      Fixed a m t p sl gamma value iw weights inputRow u.data ∧ u.data.regs.X22.toBitVec = oA m ∧
      EWsAt u.data.dmem (comRowA m) (addInputWindows gamma iw weights row).toList) st := by
  refine (word_step hp h hmul hiw hweights hin hrow hv hpc hI h9 h28 hr).bind fun u ⟨hpu, hu, hsp, hru⟩ ↦ ?_
  refine (word_done hp h hiw hweights hin hpu hu hsp.w120 (by omega) hru).bind fun z ⟨hpz, hz, h9z, h28z, h22z, hrz⟩ ↦ ?_
  by_cases he : v + 1 = 21
  · refine .done _ ⟨by simpa only [he, ite_true] using hpz, hz, h22z, ?_⟩
    simpa only [he, addInputWindows, wordPrefix, wordCount, scale] using hrz
  · exact word_loop hp h hmul hiw hweights hin hrow (by omega)
      (by simpa only [he, ite_false] using hpz) hz h9z h28z hrz
termination_by 21 - v

/-- b23–b35 add the input windows to the committed row, preserving the inputs to the final check. -/
theorem windows_run (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m)
    (hmul : MulSpec) (hweights : weights.size = 64) (hin : inputRow.size = 64) (hrow : row.size = 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b23Offset))
    (hw : WinAt a m t p sl gamma value iw weights inputRow row st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b36Offset) ∧ Body m u.data ∧
      DataAt a m t p sl gamma value u.data ∧ u.data.regs.X19 = m.regs.X2 ∧
      u.data.regs.X22.toBitVec = oA m ∧ u.data.regs.X24.toBitVec = off (oA m) 8 ∧
      EWsAt u.data.dmem (inRowA m) inputRow.toList ∧
      EWsAt u.data.dmem (comRowA m) (addInputWindows gamma iw weights row).toList) st := by
  have hiw : iw.size = keccakInputWords := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hf : Fixed a m t p sl gamma value iw weights inputRow st.data :=
    ⟨hw.body, hw.data, hw.x19, hw.x24, hw.x26, hw.iw, hw.slots, hw.inputRow⟩
  have h9 : st.data.regs.X9.toBitVec = BitVec.ofNat 64 0 := by rw [hw.x9]; rfl
  exact (word_loop hp h hmul hiw hweights hin hrow (v := 0) (by decide) hpc hf h9 hw.x28 hw.row).bind
    fun u ⟨hpu, hu, h22, hru⟩ ↦ .done _ ⟨hpu, hu.body, hu.data, hu.x19, h22, hu.x24, hu.inputRow, hru⟩

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
