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

/-- The composed sources of the gather and the stages are the transpose, and every source is a word
and a bit. -/
@[expose] public def TransposeOk : Bool :=
  (List.range 64).all fun z ↦ (List.range 64).all fun c ↦
    decide ((chainSrc z c).1 < 64) && decide ((chainSrc z c).2 < 64) &&
      gatherSrc wG.S0 (chainSrc z c).1 (chainSrc z c).2 == (c, z)

theorem transpose_ok : TransposeOk = true := by heavy_decide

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
the frame word `z` at `96` is bit `z` of row `c` at the start; RSP is the start's, and memory
outside the frame's bytes `[88, 1216)` is the start's. -/
public theorem transpose_spec {k : Nat} (hp : Placed code k) {m : MachineData} (h : GatherOk m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + commitAt) ∧
      rspOf st.data = rspOf m ∧
      (∀ z < 64, ∀ c < 64, (word st.data.dmem (rspOf m + BitVec.ofNat 64 (96 + 8 * z))).getLsbD c =
        (word m.dmem (rowsOf m + BitVec.ofNat 64 (64 * c))).getLsbD z) ∧
      SameOutside m.dmem st.data.dmem (FrameRange (rspOf m) 88 1216))
      ⟨m, Host.addrOf (k + gatherAt)⟩ := by
  refine (gather_spec hp h).bind fun st1 hst1 ↦ ?_
  obtain ⟨d1, pc1⟩ := st1
  obtain ⟨hpc1, -, h1, hs1, hb1, ho1⟩ := hst1
  simp only at hpc1 hs1 hb1 ho1
  subst hpc1
  refine (swaps_spec hp h1).mono fun st hst ↦ ?_
  obtain ⟨hpc, hs, hb, ho⟩ := hst
  rw [hs1] at hs hb ho
  refine ⟨hpc, hs, fun z hz c hc ↦ ?_, ?_⟩
  · obtain ⟨a1, a2, a3⟩ := transpose_src hz hc
    rw [hb z hz c hc, hb1 _ a1 _ a2, a3]
  · refine (ho1.trans ho).mono fun a ha ↦ ?_
    simp only [FrameRange] at ha ⊢
    omega

end

end ProverAsm.Witness.X64.Lanes
