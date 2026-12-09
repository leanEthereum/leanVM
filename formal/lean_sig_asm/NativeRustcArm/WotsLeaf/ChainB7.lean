module

public import NativeRustcArm.WotsLeaf.ChainHead6

/-!
# `b7`: the big-endian chain index at `F + 424`
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

public section

variable [Host] {k : Nat}

/-- **`b7`**: from the head's state to the step's entry `b8`. -/
theorem step7 (hp : Placed code k) {m0 m : MachineData} {i pos : Nat} {v : List UInt8}
    (hpre : WotsLeafPre m0) (hH : CH m0 m i pos v) (hi : i < 72) (hv : v.length = 18) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = Host.addrOf (k + b8Offset) ∧ CS m0 st.data i pos v)
      ⟨m, Host.addrOf (k + b7Offset)⟩ := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hFn : (frA m0).toNat + 3648 ≤ 2 ^ 64 := by omega
  have hwf := wfF hpre hH.kept
  obtain ⟨hcov, hS7, hsp7, hregs7⟩ := b7_facts
  have hm : Match (Env.ofMachine m (regsF m0)) s7 m := by
    refine match_ofMachine ⟨rfl, fun _ ↦ ?_, trivial⟩ ?_ trivial trivial trivial trivial
    · show (frA m0).toNat % 16 = 0
      have := g.al
      omega
    · show m.regs.SP.toBitVec = (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 0
      rw [baseF, hH.sp]; simp
  refine exec_then (hb7 hp) run_b7 hwf hm fun st hm0 hpc ↦ ?_
  have hm' : Match (Env.ofMachine m (regsF m0)) (after b7 s7) st.data := by
    rw [after_eq run_b7]; exact hm0
  have hsame : SameOutside m.dmem st.data.dmem (InRange (frA m0 + BitVec.ofNat 64 424) 4) :=
    fun q hq ↦ hm'.get?_mem0 hwf fun hw ↦ hq (written_fr hpre (regions := regsF m0) rfl (by omega)
      (fun w hw ↦ hS7 w hw) hw)
  have hroam : SameOutside m.dmem st.data.dmem (Roam m0) :=
    fun q hq ↦ hsame q fun h ↦ hq (Or.inl h)
  have hreg : ∀ r ∈ keptRegs, st.data.regs.getXReg r = m.regs.getXReg r := fun r hr ↦
    UInt64.toBitVec_inj.mp (hm'.regs r _ (hregs7 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))))
  have hsp' : st.data.regs.SP = m.regs.SP := by
    apply UInt64.toBitVec_inj.mp
    rw [hm'.sp, hsp7, hH.sp]
    show (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 0 = _
    rw [baseF]; simp
  have hCB : CB m0 st.data := CB.roam' hpre hH.toCB hroam hreg hsp' (hm'.kept hwf)
  have hbr : (Env.ofMachine m (regsF m0)).regions[0]? = some (frA m0, 3648) := rfl
  have h424 := bytesAt_write_val hm' hbr (by omega) hcov
  rw [show Sym.eval (Env.ofMachine m (regsF m0)) (.un .rev .W32 (.reg .X19)) =
    UnOp.apply .rev .W32 ((m.regs.getXReg .X19).toBitVec) from rfl, bytes_rev32, hH.x19] at h424
  have hlt : i < 2 ^ 32 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h424
  have hn : SameOutside m.dmem st.data.dmem (fun p ↦
      InRange (frA m0 + BitVec.ofNat 64 424) 4 p ∨ InRange (frA m0 - BitVec.ofNat 64 0) 0 p) :=
    fun q hq ↦ hsame q fun h ↦ hq (Or.inl h)
  have hEl := length_endsBefore m0 (show i ≤ 72 by omega)
  refine .done _ ⟨?_, hCB, ?_, ?_, h424, ?_, ?_⟩
  · simp only [Sym.PcOk] at hpc
    rw [hpc, Nat.add_assoc, b7_next]
  · rw [hm'.regs .X19 _ (hregs7 .X19 (by simp))]; exact hH.x19
  · rw [hm'.regs .X28 _ (hregs7 .X28 (by simp))]; exact hH.x28
  · exact keep_frame hFn (k := 0) (o := 424) (n := 4) (Nat.zero_le _) (by omega) (by omega)
      (.inr (by omega)) hn hH.cur
  · exact keep_frame hFn (k := 0) (o := 424) (n := 4) (Nat.zero_le _) (by omega) (by omega)
      (.inr (by omega)) hn hH.ends

end

end NativeRustcArm.WotsLeaf
