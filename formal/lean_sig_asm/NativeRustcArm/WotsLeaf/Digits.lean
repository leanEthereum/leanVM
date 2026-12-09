module

public import NativeRustcArm.WotsLeaf.Loop

/-!
# The 72 digits

From the state after the hash call, `b1` clears X8 and the loop `b2` runs its 18 turns: the 72
digits of the codeword are at `F + 1800` (`enc_digits`).
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

public section

variable [Host] {k : Nat}

/-- **`b1`**: the loop's head. -/
theorem enc_head (hp : Placed code k) {m0 m1 : MachineData} (hpre : WotsLeafPre m0) (hH : H1 m0 m1) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = Host.addrOf (k + b2Offset) ∧ LI m0 m1 st.data 0)
      ⟨m1, Host.addrOf (k + b1Offset)⟩ := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hwf := wfF hpre hH.kept
  have hm : Match (Env.ofMachine m1 (regsF m0)) headS m1 := by
    refine match_ofMachine ⟨rfl, fun _ ↦ ?_, trivial⟩ ?_ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show (frA m0).toNat % 16 = 0
      have := g.al
      omega
    · show m1.regs.SP.toBitVec = (Env.ofMachine m1 (regsF m0)).base 0 + BitVec.ofInt 64 0
      rw [baseF, hH.sp]; simp
    · show (m1.regs.getXReg .X21).toBitVec = (Env.ofMachine m1 (regsF m0)).base 0 + BitVec.ofInt 64 1800
      rw [baseF]; exact hH.x21
    · show (m1.regs.getXReg .X22).toBitVec = (Env.ofMachine m1 (regsF m0)).base 0 + BitVec.ofInt 64 504
      rw [baseF]; exact hH.x22
  refine exec_then (hb1 hp) run_b1 hwf hm fun st hm' hpc ↦ ?_
  obtain ⟨r8, r21, r22, rsp, rmem, rall⟩ := b1_regs
  rw [after_eq run_b1] at r8 r21 r22 rsp rmem rall
  have hdm := hm'.dmem_eq hwf rmem
  have hreg : ∀ r, r ∈ [XReg.X19, .X20, .X23, .X24, .X25, .X26, .X27, .X28, .X29, .X30] →
      (st.data.regs.getXReg r).toBitVec = (m1.regs.getXReg r).toBitVec := by
    intro r hr
    have := List.all_eq_true.mp rall r hr
    rw [beq_iff_eq] at this
    have h0 : headS.reg r = some (.reg r) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [h0] at this
    exact hm'.regs r _ this
  refine .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Sym.PcOk] at hpc
    rw [hpc, Nat.add_assoc, b1_next]
  · rw [hm'.sp, rsp]
    show (Env.ofMachine m1 (regsF m0)).base 0 + BitVec.ofInt 64 0 = _
    rw [baseF]; simp
  · rw [hm'.regs .X8 _ r8]
    rfl
  · rw [hreg .X20 (by simp)]; exact hH.x20
  · rw [hm'.regs .X21 _ r21]
    show (Env.ofMachine m1 (regsF m0)).base 0 + BitVec.ofInt 64 1800 = _
    rw [baseF]; rfl
  · rw [hm'.regs .X22 _ r22]
    show (Env.ofMachine m1 (regsF m0)).base 0 + BitVec.ofInt 64 504 = _
    rw [baseF]; rfl
  · rw [hreg .X29 (by simp)]; exact hH.x29
  · intro q _
    rw [hdm]; rfl
  · intro q hq
    rw [hdm]; exact hq
  · intro i hi
    simp at hi

/-- **The loop**: from turn `j`, the 72 digits. -/
theorem digit_run (hp : Placed code k) {m0 m1 : MachineData} (hpre : WotsLeafPre m0) (hH : H1 m0 m1) :
    ∀ n j (m : MachineData), j + n + 1 = 18 → LI m0 m1 m j →
      Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b3Offset) ∧ LI m0 m1 st.data 18)
        ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  intro n
  induction n with
  | zero =>
    intro j m hj hL
    refine Eventually.mono (turn hp hpre hH hL (by omega)) fun st ⟨hpc, hL'⟩ ↦ ⟨?_, ?_⟩
    · rw [hpc, NativeRustcArm.Sym.ite_pos (show j + 1 = 18 by omega)]
    · rw [show 18 = j + 1 by omega]; exact hL'
  | succ n ih =>
    intro j m hj hL
    refine Eventually.bind (turn hp hpre hH hL (by omega)) fun st ⟨hpc, hL'⟩ ↦ ?_
    rw [NativeRustcArm.Sym.ite_neg (show ¬(j + 1 = 18) by omega)] at hpc
    obtain ⟨m', pc⟩ := st
    simp only at hpc
    subst hpc
    exact ih (j + 1) m' (by omega) hL'

/-- **The digits**: from the state after the hash call to `b3`, the 72 digits of the codeword at
`F + 1800`. -/
theorem enc_digits (hp : Placed code k) {m0 m1 : MachineData} (hpre : WotsLeafPre m0) (hH : H1 m0 m1) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b3Offset) ∧ LI m0 m1 st.data 18)
      ⟨m1, Host.addrOf (k + b1Offset)⟩ :=
  Eventually.bind (enc_head hp hpre hH) fun st ⟨hpc, hL⟩ ↦ by
    obtain ⟨m', pc⟩ := st
    simp only at hpc
    subst hpc
    exact digit_run hp hpre hH 17 0 m' (by omega) hL

end

end NativeRustcArm.WotsLeaf
