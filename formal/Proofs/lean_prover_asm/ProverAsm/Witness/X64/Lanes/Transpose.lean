module

public import ProverAsm.Witness.X64.Lanes.Gather
public meta import ProverAsm.Witness.X64.Lanes.Gather

/-!
# The `lanes` closure's transpose

The gather (`gather_spec`) and the swaps, the fix and `transpose4` (`swaps_spec`) composed: from the
word loop's head (`gatherAt`) to the commit (`commitAt`), the closure leaves at frame offset `96` the
bit transpose of the 64 rows of the lane and word, `transpose64` (`witness.rs:168`): bit `c` of word
`z` is bit `z` of row `c` (`transpose_src`, the composed sources checked for every bit).
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure1Closure1

public theorem transpose_src {z c : Nat} (hz : z < 64) (hc : c < 64) :
    (chainSrc z c).1 < 64 ∧ (chainSrc z c).2 < 64 ∧
      gatherSrc wG.S0 (chainSrc z c).1 (chainSrc z c).2 = (c, z) := by
  have := List.all_eq_true.mp (List.all_eq_true.mp transpose_ok z (List.mem_range.mpr hz)) c
    (List.mem_range.mpr hc)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

section
variable [Host]

/-- **The transpose**: from the word loop's head, the machine reaches the commit, where bit `c` of
the frame word `z` at `96` is bit `z` of row `c` at the start; RSP, RAX, R14 and the callee-saved
registers are the start's, RCX the frame word at `48`, the frame word at `88` is `RAX + 1`, and
memory outside the frame's bytes `[88, 1216)` is the start's. -/
public theorem transpose_spec {k : Nat} (hp : Placed code k) {m : MachineData} (h : GatherOk m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + commitAt) ∧
      rspOf st.data = rspOf m ∧
      (∀ z < 64, ∀ c < 64, (word st.data.dmem (rspOf m + BitVec.ofNat 64 (96 + 8 * z))).getLsbD c =
        (word m.dmem (rowsOf m + BitVec.ofNat 64 (64 * c))).getLsbD z) ∧
      (∀ r ∈ [Reg64.rax, .rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = m.regs.get64 r) ∧
      st.data.regs.get64 .rcx = word m.dmem (rspOf m + BitVec.ofNat 64 48) ∧
      word st.data.dmem (rspOf m + BitVec.ofNat 64 88) = m.regs.get64 .rax + 1#64 ∧
      SameOutside m.dmem st.data.dmem (FrameRange (rspOf m) 88 1216) ∧
      Kept m.dmem st.data.dmem ∧ st.data.df = m.df)
      ⟨m, Host.addrOf (k + gatherAt)⟩ := by
  refine (gather_spec hp h).bind fun st1 hst1 ↦ ?_
  obtain ⟨d1, pc1⟩ := st1
  obtain ⟨hpc1, -, h1, hs1, hb1, hax1, h141, hsi1, hk1, ho1, hkm1, hdf1⟩ := hst1
  simp only at hpc1 hs1 hb1 hax1 h141 hsi1 hk1 ho1 hkm1 hdf1
  subst hpc1
  refine (swaps_spec hp h1).mono fun st hst ↦ ?_
  obtain ⟨hpc, hs, hb, hk, hcx, h88, ho, hkm, hdf⟩ := hst
  rw [hs1] at hs hb ho hcx h88
  have hnw : (rspOf m).toNat + 1216 ≤ 2 ^ 64 := by have := h.noWrap; simp only [frameSize] at this; omega
  refine ⟨hpc, hs, fun z hz c hc ↦ ?_, fun r hr ↦ ?_, ?_, by rw [h88, hsi1], ?_, hkm1.trans hkm,
    hdf.trans hdf1⟩
  · obtain ⟨a1, a2, a3⟩ := transpose_src hz hc
    rw [hb z hz c hc, hb1 _ a1 _ a2, a3]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hk .rax (by simp [keepRegs]), hax1]
    · rw [hk .rbx (by simp [keepRegs]), hk1 .rbx (by simp)]
    · rw [hk .rbp (by simp [keepRegs]), hk1 .rbp (by simp)]
    · rw [hk .r12 (by simp [keepRegs]), hk1 .r12 (by simp)]
    · rw [hk .r13 (by simp [keepRegs]), hk1 .r13 (by simp)]
    · rw [hk .r14 (by simp [keepRegs]), h141]
    · rw [hk .r15 (by simp [keepRegs]), hk1 .r15 (by simp)]
  · rw [hcx]; exact word_below ho1 hnw (by decide) (by decide)
  · refine (ho1.trans ho).mono fun a ha ↦ ?_
    simp only [FrameRange] at ha ⊢
    omega

end

end ProverAsm.Witness.X64.Lanes
