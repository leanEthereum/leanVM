module

public import NativeRustcArm.WotsLeaf.ChainB4

/-!
# `b5`: the big-endian chain index at `F + 128`
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

public section

variable [Host] {k : Nat}

/-- **`b5`**: from the head's state to the step's entry `b6`. -/
theorem step5 (hp : Placed code k) {m0 m : MachineData} {i pos : Nat} {v : List UInt8}
    (hpre : WotsLeafPre m0) (hH : CH m0 m i pos v) (hi : i < 36) (hv : v.length = 18) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = Host.addrOf (k + b6Offset) ∧ CS m0 st.data i pos v)
      ⟨m, Host.addrOf (k + b5Offset)⟩ := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hFn : (frA m0).toNat + 2032 ≤ 2 ^ 64 := by omega
  have hwf := wfF hpre hH.kept
  obtain ⟨hcov, hS5, hsp5, hregs5⟩ := b5_facts
  have hm : Match (Env.ofMachine m (regsF m0)) s5 m := by
    refine match_ofMachine ⟨rfl, fun _ ↦ ?_, trivial⟩ ?_ trivial trivial trivial trivial
    · show (frA m0).toNat % 16 = 0
      have := g.al
      omega
    · show m.regs.SP.toBitVec = (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 0
      rw [baseF, hH.sp]; simp
  refine exec_then (hb5 hp) run_b5 hwf hm fun st hm0 hpc ↦ ?_
  have hm' : Match (Env.ofMachine m (regsF m0)) (after b5 s5) st.data := by
    rw [after_eq run_b5]; exact hm0
  have hsame : SameOutside m.dmem st.data.dmem (InRange (frA m0 + BitVec.ofNat 64 128) 4) :=
    fun q hq ↦ hm'.get?_mem0 hwf fun hw ↦ hq (written_fr hpre (regions := regsF m0) rfl (by omega)
      (fun w hw ↦ hS5 w hw) hw)
  have hroam : SameOutside m.dmem st.data.dmem (Roam m0) :=
    fun q hq ↦ hsame q fun h ↦ hq (Or.inr (Or.inl h))
  have hreg : ∀ r ∈ keptRegs, st.data.regs.getXReg r = m.regs.getXReg r := fun r hr ↦
    UInt64.toBitVec_inj.mp (hm'.regs r _ (hregs5 r (List.mem_cons_of_mem _ hr)))
  have hsp' : st.data.regs.SP = m.regs.SP := by
    apply UInt64.toBitVec_inj.mp
    rw [hm'.sp, hsp5, hH.sp]
    show (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 0 = _
    rw [baseF]; simp
  have hCB : CB m0 st.data := CB.roam' hpre hH.toCB hroam hreg hsp' (hm'.kept hwf)
  have hbr : (Env.ofMachine m (regsF m0)).regions[0]? = some (frA m0, 2032) := rfl
  have h128 := bytesAt_write_val hm' hbr (by omega) hcov
  rw [show Sym.eval (Env.ofMachine m (regsF m0)) (.un .rev .W32 (.load 0 96 8)) =
    UnOp.apply .rev .W32 ((Env.ofMachine m (regsF m0)).load 0 96 8) from rfl,
    load_wordB (baseF m m0) hH.c96, bytes_rev32] at h128
  have hlt : i < 2 ^ 32 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h128
  have hn : SameOutside m.dmem st.data.dmem (fun p ↦
      InRange (frA m0 + BitVec.ofNat 64 128) 4 p ∨ InRange (frA m0 - BitVec.ofNat 64 0) 0 p) :=
    fun q hq ↦ hsame q fun h ↦ hq (Or.inl h)
  have hEl := length_endsBefore m0 (show i ≤ 36 by omega)
  refine .done _ ⟨?_, hCB, ?_, ?_, h128, ?_, ?_⟩
  · simp only [Sym.PcOk] at hpc
    rw [hpc, Nat.add_assoc, b5_next]
  · rw [hm'.regs .X19 _ (hregs5 .X19 (by simp))]; exact hH.x19
  · exact keep_frame hFn (k := 0) (o := 128) (n := 4) (Nat.zero_le _) (by omega) (by simp [wordB])
      (.inl (by simp [wordB])) hn hH.c96
  · exact keep_frame hFn (k := 0) (o := 128) (n := 4) (Nat.zero_le _) (by omega) (by omega)
      (.inr (by omega)) hn hH.cur
  · exact keep_frame hFn (k := 0) (o := 128) (n := 4) (Nat.zero_le _) (by omega) (by omega)
      (.inr (by omega)) hn hH.ends

end

end NativeRustcArm.WotsLeaf
