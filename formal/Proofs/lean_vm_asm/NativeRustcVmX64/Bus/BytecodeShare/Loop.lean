module

public import NativeRustcVmX64.Bus.BytecodeShare.Copy
public meta import NativeRustcVmX64.Bus.BytecodeShare.Exec
public meta import Bridge.NativeRustcVmX64.Code.Vm.BytecodeShare
public meta import NativeRustcVmX64.Sumcheck.Common

/-! The 48-byte pair loop and the 24-byte odd tail of `bytecode_share`. -/

namespace NativeRustcVmX64.Bus.BytecodeShare

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.BytecodeShare NativeRustcVmX64.Transcript
open NativeRustcVmX64.Sumcheck NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Bus.Gkr (at_pc)

set_option linter.concreteInstances false

@[expose] public section

def twice (x : Sym) : Sym := .bin .mul .W64 x (.lit 2)
def thrice (x : Sym) : Sym := .bin .add .W64 x (twice x)
def shl3 (x : Sym) : Sym := .bin .shl .W64 x (.lit 3)
def pairAddr (r : Reg64) : Sym := .bin .add .W64 (.reg r) (.reg .r8)
def oddAddr (r : Reg64) : Sym := .bin .add .W64 (.reg r) (thrice (shl3 (.reg .rsi)))
def pairS24 : SState :=
  init [664, 48, 48] [(.rsp, .ptr 0 8)] (aliases := [(pairAddr .r15, (1, 24)), (pairAddr .r14, (2, 24))])
def oddS24 : SState :=
  init [664, 24, 24] [(.rsp, .ptr 0 8)] (aliases := [(oddAddr .r15, (1, 0)), (oddAddr .r14, (2, 0))])

def zeroCount : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .r12) (.reg .r12)) (.lit 0)
def notOne : SBool := .not (.cmp .eq .W64 (.reg .r12) (.lit 1))
def pairAgain : SBool := .not (.cmp .eq .W64 (.reg .rdi) (.bin .add .W64 (.lit 2) (.reg .rsi)))
def countEven : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .r12) (.lit 1)) (.lit 0)

end

sym_block copy_b14 := exec b14 bodyS
sym_block copy_b15 := exec b15 bodyS
sym_block copy_b16 := exec b16 bodyS
sym_block copy_b19 := exec b19 bodyS
sym_block copy_b20 := exec b20 pairS24
sym_block copy_b21 := exec b21 bodyS
sym_block copy_b22 := exec b22 oddS24

private theorem exit14 : exec b14 bodyS = some (after b14 bodyS, .cond zeroCount label_12) :=
  copy_b14.trans (by rw [after_eq copy_b14]; rfl)
private theorem exit15 : exec b15 bodyS = some (after b15 bodyS, .cond notOne label_13) :=
  copy_b15.trans (by rw [after_eq copy_b15]; rfl)
private theorem exitOddDispatch : exec b16 bodyS = some (after b16 bodyS, .jump label_11) :=
  copy_b16.trans (by rw [after_eq copy_b16])
private theorem exitPairInit : exec b19 bodyS = some (after b19 bodyS, .fall) :=
  copy_b19.trans (by rw [after_eq copy_b19])
private theorem exitPair : exec b20 pairS24 = some (after b20 pairS24, .cond pairAgain label_14) :=
  copy_b20.trans (by rw [after_eq copy_b20]; rfl)
private theorem exitParity : exec b21 bodyS = some (after b21 bodyS, .cond countEven label_12) :=
  copy_b21.trans (by rw [after_eq copy_b21]; rfl)
private theorem exitOdd : exec b22 oddS24 = some (after b22 oddS24, .fall) :=
  copy_b22.trans (by rw [after_eq copy_b22])

private theorem ok_entry :
    let S := after b14 bodyS
    MidOk 656 8 slots S = true ∧ S.mem = [] ∧ KeepsB S six = true ∧
      S.reg .rax = some (.bin .add .W64 (.reg .r12) (.lit 4)) ∧ S.reg .rcx = some (.ptr 0 128) ∧
      S.reg .rdx = some (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (thrice (.reg .r12)) (.lit 8))) := by
  decide +kernel

private theorem ok_moves :
    let S15 := after b15 bodyS
    let S16 := after b16 bodyS
    let S19 := after b19 bodyS
    let S21 := after b21 bodyS
    (MidOk 656 8 slots S15 = true ∧ S15.mem = [] ∧ KeepsB S15 copyRegs = true) ∧
    (MidOk 656 8 slots S16 = true ∧ S16.mem = [] ∧ KeepsB S16 copyRegs = true ∧ S16.reg .rsi = some (.lit 0)) ∧
    (MidOk 656 8 slots S19 = true ∧ S19.mem = [] ∧ KeepsB S19 copyRegs = true ∧
      S19.reg .rsi = some (.lit 0) ∧ S19.reg .r8 = some (.lit 24) ∧
      S19.reg .rdi = some (.bin .and .W32 (.un .trunc .W32 (.reg .r12)) (.lit 62))) ∧
    (MidOk 656 8 slots S21 = true ∧ S21.mem = [] ∧ KeepsB S21 (.rsi :: copyRegs) = true) := by
  decide +kernel

private theorem ok_pair :
    let S := after b20 pairS24
    MidOk 656 8 slots S = true ∧ KeepsB S (.rdi :: copyRegs) = true ∧
      S.reg .rsi = some (.bin .add .W64 (.lit 2) (.reg .rsi)) ∧
      S.reg .r8 = some (.bin .add .W64 (.lit 48) (.reg .r8)) ∧ CopyW S 2 0 1 0 6 ∧
      (∀ w ∈ S.mem, w.r = 2 ∧ w.off + w.n ≤ 48) := by decide +kernel

private theorem ok_odd :
    let S := after b22 oddS24
    MidOk 656 8 slots S = true ∧ KeepsB S copyRegs = true ∧ CopyW S 2 0 1 0 3 ∧
      (∀ w ∈ S.mem, w.r = 2 ∧ w.off + w.n ≤ 24) := by decide +kernel

public section

variable [Host] {a : NativeRustcVm.Region} {s0 s3 : TState} {m0 m : MachineData} {k : Nat}

omit [Host] in
private theorem oddStride (j : Nat) (hj : j < 64) :
    BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 j) 3#64)
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 j) 3#64) 2#64) =
      BitVec.ofNat 64 (24 * j) := by
  have check : ∀ i : Fin 64,
      BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 i.val) 3#64)
        (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 i.val) 3#64) 2#64) =
        BitVec.ofNat 64 (24 * i.val) := by decide +kernel
  exact check ⟨j, hj⟩

private theorem odd (hp : Placed code k) (h : BytecodeSharePre a s0 m0) (F : Fin' a s0 m0 m k)
    {j : Nat} {st : MachineData} (hc : Cp m0 m j st) (hi : reg st .rsi = BitVec.ofNat 64 j)
    (hj : j + 1 = nB m0) :
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨st, Host.addrOf (k + b22Offset)⟩ := by
  have hn := nB_le h
  have wf := copyEnv_wf h hc.fr hj.le (by decide : 0 < 1)
  have eval (r : Reg64) (base : BitVec 64) (hr : reg st r = base) :
      (oddAddr r).eval (copyEnv m0 st j 1) = off base (24 * j) := by
    change BinOp.apply .add .W64 (reg st r) (BinOp.apply .add .W64
      (BinOp.apply .shl .W64 (reg st .rsi) 3#64)
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (reg st .rsi) 3#64) 2#64)) = _
    rw [hi, oddStride j (by omega), add64, hr]
  have hm : Match (copyEnv m0 st j 1) oddS24 st :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hc.fr.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨by
        change (oddAddr .r15).eval (copyEnv m0 st j 1) = off (bAt m0) (24 * j) + 0#64
        rw [BitVec.add_zero]
        exact eval .r15 _ hc.fr.r15,
       by
        change (oddAddr .r14).eval (copyEnv m0 st j 1) = off (pAt m0) (24 * j) + 0#64
        rw [BitVec.add_zero]
        exact eval .r14 _ hc.fr.r14, trivial⟩
  refine exec_then (infix_of b22_in_code (by simp [b22]) hp) exitOdd wf nofun hm fun st' hm' pc ↦ ?_
  obtain ⟨mid, keep, cp, wr⟩ := ok_odd
  have hc' := hc.extend h hj.le (by decide : 0 < 1) hm' mid keep cp wr
  exact at_pc (pc.trans (by rw [Nat.add_assoc, b22_next])) (F _ (hj ▸ hc'))

private theorem pair (hp : Placed code k) (h : BytecodeSharePre a s0 m0) (F : Fin' a s0 m0 m k)
    {j : Nat} {st : MachineData} (ph : PH m0 m j st)
    (again : ∀ st', PH m0 m (j + 2) st' →
      Eventually (step1 Host.exe) (Goal a s0 m0) ⟨st', Host.addrOf (k + b20Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨st, Host.addrOf (k + b20Offset)⟩ := by
  have hn := nB_le h
  have hc := ph.cp
  have hj : j + 2 ≤ nB m0 := by have := ph.lt; omega
  have wf := copyEnv_wf h hc.fr hj (by decide : 0 < 2)
  have eval (r : Reg64) (base : BitVec 64) (hr : reg st r = base) :
      (pairAddr r).eval (copyEnv m0 st j 2) = off (off base (24 * j)) 24 := by
    change BinOp.apply .add .W64 (reg st r) (reg st .r8) = _
    rw [ph.r8, add64, hr, off_off]
  have hm : Match (copyEnv m0 st j 2) pairS24 st :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hc.fr.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨eval .r15 _ hc.fr.r15, eval .r14 _ hc.fr.r14, trivial⟩
  refine exec_then (infix_of b20_in_code (by simp [b20]) hp) exitPair wf nofun hm fun st' hm' pc ↦ ?_
  obtain ⟨mid, keep, si, r8, cp, wr⟩ := ok_pair
  have hc' := hc.extend h hj (by decide : 0 < 2) hm' mid (KeepsB.mono keep (by simp)) cp wr
  have hsi : reg st'.data .rsi = BitVec.ofNat 64 (j + 2) := by
    rw [show reg st'.data .rsi = BinOp.apply .add .W64 2#64 (reg st .rsi) from hm'.regs _ _ si,
      ph.rsi, add64, BitVec.add_comm, BitVec.ofNat_add_ofNat]
  have hr8 : reg st'.data .r8 = BitVec.ofNat 64 (24 * (j + 2) + 24) := by
    rw [show reg st'.data .r8 = BinOp.apply .add .W64 48#64 (reg st .r8) from hm'.regs _ _ r8,
      ph.r8, add64, BitVec.add_comm, BitVec.ofNat_add_ofNat]
    congr 1
  have endEq : (pairAgain.eval (copyEnv m0 st j 2)) = !(decide (j + 2 = nB m0 - nB m0 % 2)) := by
    change Bool.not (CmpOp.apply .eq .W64 (reg st .rdi) (BinOp.apply .add .W64 2#64 (reg st .rsi))) = _
    rw [eq64, add64, ph.rsi, BitVec.add_comm, BitVec.ofNat_add_ofNat]
    have eq : (reg st .rdi = BitVec.ofNat 64 (j + 2)) ↔ j + 2 = nB m0 - nB m0 % 2 := by
      have hword : (BitVec.ofNat 64 (j + 2)).toNat = j + 2 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [← BitVec.toNat_inj, ph.rdi, hword]
      exact eq_comm
    simp only [eq]
  simp only [PcOk, endEq] at pc
  by_cases hend : j + 2 = nB m0 - nB m0 % 2
  · simp only [hend, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at pc
    have wf' := wf_envB h hc'.fr.frame.kept 0
    refine exec_at (infix_of b21_in_code (by simp [b21]) hp) exitParity wf' nofun
      (pc.trans (by rw [Nat.add_assoc, b20_next])) (match_bodyS hc'.fr 0) fun st'' hm'' pc' ↦ ?_
    obtain ⟨_, _, _, ⟨mid', mem', keep'⟩⟩ := ok_moves
    have hc'' := hc'.ofRun h hm'' mid' mem' (KeepsB.mono keep' (by simp))
    have oddTest : countEven.eval (envB m0 st'.data 0) = decide (nB m0 % 2 = 0) := by
      change CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg st'.data .r12) 1#64) 0#64 = _
      rw [hc'.fr.r12, and1_eq _ (Nat.lt_succ_of_le hn)]
    simp only [PcOk, oddTest] at pc'
    by_cases he : nB m0 % 2 = 0
    · simp only [he, decide_true, ↓reduceIte] at pc'
      exact at_pc (pc'.trans (hp.label label_12_at)) (F _ (show Cp m0 m (nB m0) _ from (by omega : j + 2 = nB m0) ▸ hc''))
    · simp only [decide_eq_false he, Bool.false_eq_true, ↓reduceIte] at pc'
      have esi := (hm''.regs .rsi _ (KeepsB.reg keep' (by simp))).trans hsi
      exact at_pc (pc'.trans (by rw [Nat.add_assoc, b21_next])) (odd hp h F hc'' esi (by omega))
  · simp only [decide_eq_false hend, Bool.not_false, ↓reduceIte] at pc
    refine at_pc (pc.trans (hp.label label_14_at)) (again _ ⟨hc', ?_, ?_, ?_, hsi, hr8⟩)
    · have := ph.even; omega
    · have := ph.even; have := ph.lt; omega
    · rw [show reg st'.data .rdi = reg st .rdi from hm'.regs _ _ (KeepsB.reg keep (by simp)), ph.rdi]

private theorem pairs (hp : Placed code k) (h : BytecodeSharePre a s0 m0) (F : Fin' a s0 m0 m k)
    {j : Nat} {st : MachineData} (ph : PH m0 m j st) :
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨st, Host.addrOf (k + b20Offset)⟩ := by
  generalize he : nB m0 - j = rem
  induction rem using Nat.strongRecOn generalizing j st with
  | ind rem ih =>
    refine pair hp h F ph fun d ph' ↦ ih (nB m0 - (j + 2)) (by have := ph'.cp.le; omega) ph' rfl

/-- Copy the bytecode point, append the slot point, and return the checked result. -/
theorem copy_spec (hp : Placed code k) (h : BytecodeSharePre a s0 m0)
    (hf : BF m0 (OT m0) 8 m) {sh v : EW} {sp : Array EW}
    (hsh : NativeRustcVm.EWAt m.dmem (off (fa m0) 8) sh)
    (hv : NativeRustcVm.EWAt m.dmem (off (fa m0) 32) v)
    (hsp : NativeRustcVm.EWsAt m.dmem (off (fa m0) 104) sp.toList) (hsz : sp.size = 4)
    (hts : TStateAt m.dmem (tAt m0) a s3)
    (hr : res s0 m0 = some ((sh, slice m0 (bAt m0) (reg m0 .r8) ++ sp, v), s3)) :
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨m, Host.addrOf (k + b14Offset)⟩ := by
  have F : Fin' a s0 m0 m k := fun _ cp ↦ finish hp h cp hsh hv hsp hsz hts hr
  have hn := nB_le h
  have wf := wf_envB h hf.frame.kept 0
  refine exec_then (infix_of b14_in_code (by simp [b14]) hp) exit14 wf nofun
    (match_bodyS hf 0) fun st hm pc ↦ ?_
  obtain ⟨mid, mem, keep, ax, cx, dx⟩ := ok_entry
  have hd : st.data.dmem = m.dmem := hm.dmem_eq wf mem
  have cp : Cp m0 m 0 st.data := by
    refine ⟨(BF.block h hf hm mid keep).1.mono OT_OP, ?_, ?_, ?_, Nat.zero_le _,
      fun i hi ↦ by omega, fun q _ ↦ by rw [hd], by rw [hd]; exact fun _ h ↦ h⟩
    · show reg st.data .rax = _
      rw [show reg st.data .rax = BinOp.apply .add .W64 (reg m .r12) 4#64 from hm.regs _ _ ax,
        add64, hf.r12]
    · exact (hm.regs _ _ cx).trans (eval_ptr0 128)
    · rw [show reg st.data .rdx = BinOp.apply .add .W64 (reg m .r14)
            (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg m .r12)
              (BinOp.apply .mul .W64 (reg m .r12) 2#64)) 8#64) from hm.regs _ _ dx,
        add64, hf.r14, hf.r12, stride24 _ (Nat.lt_succ_of_le hn)]
  have test0 : zeroCount.eval (envB m0 m 0) = decide (nB m0 = 0) := by
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg m .r12) (reg m .r12)) 0#64 = _
    rw [hf.r12, andSelf_eq _ (Nat.lt_succ_of_le hn)]
  simp only [PcOk, test0] at pc
  by_cases h0 : nB m0 = 0
  · simp only [h0, decide_true, ↓reduceIte] at pc
    exact at_pc (pc.trans (hp.label label_12_at)) (F _ (h0.symm ▸ cp))
  simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte] at pc
  obtain ⟨⟨mid15, mem15, k15⟩, ⟨mid16, mem16, k16, si16⟩, ⟨mid19, mem19, k19, si19, r819, di19⟩, _⟩ := ok_moves
  refine exec_at (infix_of b15_in_code (by simp [b15]) hp) exit15 (wf_envB h cp.fr.frame.kept 0) nofun
    (pc.trans (by rw [Nat.add_assoc, b14_next])) (match_bodyS cp.fr 0) fun st1 hm1 pc1 ↦ ?_
  have cp1 := cp.ofRun h hm1 mid15 mem15 k15
  have test1 : notOne.eval (envB m0 st.data 0) = !decide (nB m0 = 1) := by
    change Bool.not (CmpOp.apply .eq .W64 (reg st.data .r12) 1#64) = _
    rw [cp.fr.r12, eq1_eq _ (Nat.lt_succ_of_le hn)]
  simp only [PcOk, test1] at pc1
  by_cases h1 : nB m0 = 1
  · simp only [h1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at pc1
    refine exec_at (infix_of b16_in_code (by simp [b16]) hp) exitOddDispatch
      (wf_envB h cp1.fr.frame.kept 0) nofun (pc1.trans (by rw [Nat.add_assoc, b15_next]))
      (match_bodyS cp1.fr 0) fun st2 hm2 pc2 ↦ ?_
    exact at_pc (pc2.trans (hp.label label_11_at))
      (odd hp h F (cp1.ofRun h hm2 mid16 mem16 k16) (hm2.regs _ _ si16) h1.symm)
  simp only [decide_eq_false h1, Bool.not_false, ↓reduceIte] at pc1
  refine exec_at (infix_of b19_in_code (by simp [b19]) hp) exitPairInit
    (wf_envB h cp1.fr.frame.kept 0) nofun (pc1.trans (hp.label label_13_at))
    (match_bodyS cp1.fr 0) fun st2 hm2 pc2 ↦ ?_
  have cp2 := cp1.ofRun h hm2 mid19 mem19 k19
  have ph : PH m0 m 0 st2.data := by
    refine ⟨cp2, rfl, by omega, ?_, hm2.regs _ _ si19, hm2.regs _ _ r819⟩
    rw [show reg st2.data .rdi = BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (reg st1.data .r12))
        62#64 from hm2.regs _ _ di19, cp1.fr.r12, and62 _ (Nat.lt_succ_of_le hn)]
  exact at_pc (pc2.trans (by rw [Nat.add_assoc, b19_next])) (pairs hp h F ph)

end

end NativeRustcVmX64.Bus.BytecodeShare
