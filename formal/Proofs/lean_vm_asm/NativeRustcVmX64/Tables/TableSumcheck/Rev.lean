module

public import NativeRustcVmX64.Tables.TableSumcheck.Swap
public import NativeRustcVmX64.Bus.BytecodeShare.Model

/-! Initialize and finish the in-place reversal. Zero or one challenge skips the loop. -/

namespace NativeRustcVmX64.Tables.TableSumcheck

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Bus
open NativeRustcVmX64.Tables.Body NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.TableSumcheck

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s s1 : TState} {heights : Array Nat} {bus : BusResultW}
  {m0 : MachineData} {c : EW}

omit [Host] in
/-- After half as many swaps as elements, every challenge is at its reversed index. -/
theorem ch_rev {L : List EW} {d : MachineData} (hc : Ch m0 L (L.length / 2) d) :
    NativeRustcVm.EWsAt d.dmem (off (fb m0) 240) L.reverse := by
  rw [NativeRustcVm.ewsAt_iff]
  intro i hi
  rw [List.length_reverse] at hi
  have hw := hc i hi
  rw [rv_half hi] at hw
  rw [off_add]
  exact hw

/-- Reverse the challenges before calling the table weights. -/
theorem rev (hp : Placed code k) (h : TableSumcheckPre a s heights bus m0) {xs : Array EW}
    {d : MachineData} (H : Sc a s heights m0 xs c s1 d) (hsz : xs.size = nR heights)
    (cont : ∀ d', Kp a s1 heights m0 c d' →
      NativeRustcVm.EWsAt d'.dmem (off (fb m0) 240) xs.toList.reverse →
      Eventually (step1 Host.exe) (Goal a s heights bus m0) ⟨d', Host.addrOf (k + b7Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s heights bus m0) ⟨d, Host.addrOf (k + b4Offset)⟩ := by
  have hH := Pre.hts h
  have hn30 : nR heights ≤ 30 := foldl_max_le heights
    (hH.1.trans NativeVm.Math.Tables.tablesW_size) hH.2.1
  have hL : xs.toList.length = nR heights := Array.length_toList.trans hsz
  have C0 : Ch m0 xs.toList 0 d := fun i hi ↦ by
    rw [rv_zero hi]
    have hw := NativeRustcVm.ewsAt_iff.mp H.ch i hi
    rwa [off_add] at hw
  have hwf : (E m0 d [] 0).WF := wf_nil h H.bd.fr.kept
  refine exec_then (infix_of b4_in_code (by simp [b4]) hp) exit_b4 hwf nofun
    (match_body H.bd ⟨rfl, trivial⟩ trivial) fun st4 hm4 hpc4 ↦ ?_
  obtain ⟨mid4, mem4, k4, rax4, r9_4⟩ := ok_b4
  have B4 := (blockB h H.bd hwf hm4 mid4 (by rw [WrOk, mem4]; rfl)).1
  have hd4 := hm4.dmem_eq hwf mem4
  have K4 : Kp a s1 heights m0 c st4.data := by
    refine ⟨B4, ?_, ?_, ?_, ?_, (keeps_reg hm4 k4 (by simp)).trans H.r13,
      (keeps_reg hm4 k4 (by simp)).trans H.rbx, (keeps_reg hm4 k4 (by simp)).trans H.rbp,
      (keeps_reg hm4 k4 (by simp)).trans H.r15, (hm4.regs _ _ r9_4).trans H.r12⟩ <;> rw [hd4]
    exacts [H.w48, H.w56, H.cl, H.ts]
  have half' : half.eval (E m0 d [] 0) = BitVec.ofNat 64 (nR heights / 2) := by
    change BinOp.apply .shr .W64 (reg d .r13) 1#64 = _
    rw [H.r13, f_shr _ (by omega)]
  have htest : (SBool.cmp .eq .W64 half (.lit 0)).eval (E m0 d [] 0) =
      decide (nR heights / 2 = 0) := by
    change CmpOp.apply .eq .W64 (half.eval (E m0 d [] 0)) 0#64 = _
    rw [half', eq_apply (by omega) (by omega)]
  simp only [PcOk, htest] at hpc4
  by_cases hz : nR heights / 2 = 0
  · simp only [hz, decide_true, ↓reduceIte] at hpc4
    refine at_pc (hpc4.trans (lbl_5 hp)) (cont _ K4 (ch_rev ?_))
    rw [hL, hz]
    exact C0.nil hd4
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc4
    have hwf5 : (E m0 st4.data [] 0).WF := wf_nil h K4.bd.fr.kept
    refine at_pc (hpc4.trans (addr_eq (by rw [Nat.add_assoc, b4_next])))
      (exec_then (infix_of b5_in_code (by simp [b5]) hp) exit_b5 hwf5 nofun
        (match_body K4.bd ⟨rfl, trivial⟩ trivial) fun st5 hm5 hpc5 ↦ ?_)
    obtain ⟨mid5, mem5, keep5, rcx5, rdx5⟩ := ok_b5
    obtain ⟨K5, hd5⟩ := Kp.nil h K4 hwf5 hm5 mid5 mem5 keep5
    have LR5 : LR m0 xs.toList.length 0 st5.data := by
      refine ⟨(hm5.regs _ _ rcx5).trans (eval_ptr0 256), (hm5.regs _ _ rdx5).trans ?_, ?_⟩
      · change BinOp.apply .add .W64 192#64 (BinOp.apply .add .W64 (off (fb m0) 40)
          (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg st4.data .r13)
            (BinOp.apply .mul .W64 (reg st4.data .r13) 2#64)) 8#64)) = _
        simp only [K4.r13, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
        rw [off_add, BitVec.add_comm (192#64), off_add, hL]
        congr 1; omega
      · rw [keeps_reg hm5 keep5 (by simp), hL, Nat.sub_zero]
        exact (hm4.regs _ _ rax4).trans half'
    simp only [PcOk] at hpc5
    refine at_pc (hpc5.trans (addr_eq (by rw [Nat.add_assoc, b5_next])))
      (swaps hp h (by omega) (by omega) K5 ((C0.nil hd4).nil hd5) LR5 ?_)
    exact fun d' K' hc ↦ cont d' K' (ch_rev hc)

end

end NativeRustcVmX64.Tables.TableSumcheck
