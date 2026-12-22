module

public import ProverAsm.Witness.X64.Tramp.Slice.Walks
public import ProverAsm.Heavy
public meta import ProverAsm.Witness.X64.Tramp.Slice.Walks

/-!
# The slice's transpose on the machine

From the rows' end (`161`) to the scatter (`484`), `run`'s trampoline runs the five stages of its
inlined `transpose64` (`ProverAsm.Witness.X64.Tramp.Slice.Walks`). Each output bit of each is one
bit of its start (`SrcAll`, checked for every bit), and the composed sources (`chainSrc`) are the
transpose (`transpose_ok`): bit `c` of the frame word `z` at `256` at the end is bit `z` of the
frame word `c` at `256` at the start.

- `transpose_spec`: the machine runs from `161` to `484`, the frame's words at `256` transposed,
  RSP and the loop's registers (`keptRegs`) kept, R9 incremented, the direction flag kept, memory
  kept mapped and the same outside the frame's bytes `[160, 1280)`, the constants still there.
-/

namespace ProverAsm.Witness.X64.Tramp.Slice

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Transpose

@[expose] public section

/-- The registers the trampoline's loops keep across the transpose. -/
def keptRegs : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r13, .r14]

/-- The leaf `S` keeps the registers `rs`. -/
def Keeps (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)

/-- **The composed source** of bit `c` of word `z` at `256` at the end: a word at `256` and a bit
at the start. -/
def chainSrc (z c : Nat) : Nat × Nat :=
  let p := srcW s4.S0 256 768 z c
  let p := srcW s3.S0 768 768 p.1 p.2
  let p := srcW s2.S0 768 768 p.1 p.2
  let p := srcW s1.S0 768 768 p.1 p.2
  srcW s0.S0 768 256 p.1 p.2

/-- The composed sources are the transpose. -/
def TransposeOk : Bool :=
  (List.range 64).all fun z ↦ (List.range 64).all fun c ↦ chainSrc z c == (c, z)

end

theorem s0_next : NextOk runT s0.S0 [] [] 768 1280 = true := by heavy_decide
theorem s1_next : NextOk runT s1.S0 [] [] 768 1280 = true := by heavy_decide
theorem s2_next : NextOk runT s2.S0 [] [] 768 1280 = true := by heavy_decide
theorem s3_next : NextOk runT s3.S0 [] [] 768 1280 = true := by heavy_decide
theorem s4_next : NextOk runT s4.S0 [] [] 160 1280 = true := by heavy_decide

theorem s0_keeps : Keeps s0.S0 keptRegs = true ∧
    s0.S0.reg .r9 = some (.bin .add .W64 (.reg .r9) (.lit 1)) := by heavy_decide
theorem s1_keeps : Keeps s1.S0 (.r9 :: keptRegs) = true := by heavy_decide
theorem s2_keeps : Keeps s2.S0 (.r9 :: keptRegs) = true := by heavy_decide
theorem s3_keeps : Keeps s3.S0 (.r9 :: keptRegs) = true := by heavy_decide
theorem s4_keeps : Keeps s4.S0 (.r9 :: keptRegs) = true := by heavy_decide

theorem s0_src : SrcAll s0.S0 768 256 = true := by heavy_decide
theorem s1_src : SrcAll s1.S0 768 768 = true := by heavy_decide
theorem s2_src : SrcAll s2.S0 768 768 = true := by heavy_decide
theorem s3_src : SrcAll s3.S0 768 768 = true := by heavy_decide
theorem s4_src : SrcAll s4.S0 256 768 = true := by heavy_decide

theorem transpose_ok : TransposeOk = true := by heavy_decide

public section

theorem chainSrc_eq {z c : Nat} (hz : z < 64) (hc : c < 64) : chainSrc z c = (c, z) := by
  have := List.all_eq_true.mp (List.all_eq_true.mp transpose_ok z (List.mem_range.mpr hz)) c
    (List.mem_range.mpr hc)
  exact beq_iff_eq.mp this

theorem keeps_get {S : SState} {rs : List Reg64} (h : Keeps S rs = true) {r : Reg64} (hr : r ∈ rs) :
    S.reg r = some (.reg r) :=
  beq_iff_eq.mp (List.all_eq_true.mp h r hr)

section
variable [Host]

/-- **The slice's transpose**: from `161`, the machine reaches `484`, where bit `c` of the frame word
`z` at `256` is bit `z` of the frame word `c` at `256` at the start; RSP, the registers `keptRegs`
and the direction flag kept, R9 incremented; memory kept mapped, the same outside the frame's bytes
`[160, 1280)`; the stage's start facts (the frame, the constants) hold again. -/
theorem transpose_spec {k : Nat} (hp : Placed runCode k) {m : MachineData} (h : StageOk runT m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 484) ∧
      rspOf st.data = rspOf m ∧
      (∀ z < 64, ∀ c < 64, (word st.data.dmem (rspOf m + BitVec.ofNat 64 (256 + 8 * z))).getLsbD c =
        (word m.dmem (rspOf m + BitVec.ofNat 64 (256 + 8 * c))).getLsbD z) ∧
      (∀ r ∈ keptRegs, st.data.regs.get64 r = m.regs.get64 r) ∧
      st.data.regs.get64 .r9 = m.regs.get64 .r9 + 1#64 ∧ st.data.df = m.df ∧
      Kept m.dmem st.data.dmem ∧
      SameOutside m.dmem st.data.dmem (FrameRange (rspOf m) 160 1280) ∧ StageOk runT st.data)
      ⟨m, Host.addrOf (k + 161)⟩ := by
  have hp' : Placed runT.code k := hp
  refine (stage_step hp' s0 s0_next rfl rfl h).bind fun st1 hst1 ↦ ?_
  obtain ⟨d1, pc1⟩ := st1
  obtain ⟨hpc1, hm1, h1, hs1, hr1, ho1⟩ := hst1
  simp only at hpc1; subst hpc1
  refine (stage_step hp' s1 s1_next rfl rfl h1).bind fun st2 hst2 ↦ ?_
  obtain ⟨d2, pc2⟩ := st2
  obtain ⟨hpc2, hm2, h2, hs2, hr2, ho2⟩ := hst2
  simp only at hpc2; subst hpc2
  refine (stage_step hp' s2 s2_next rfl rfl h2).bind fun st3 hst3 ↦ ?_
  obtain ⟨d3, pc3⟩ := st3
  obtain ⟨hpc3, hm3, h3, hs3, hr3, ho3⟩ := hst3
  simp only at hpc3; subst hpc3
  refine (stage_step hp' s3 s3_next rfl rfl h3).bind fun st4 hst4 ↦ ?_
  obtain ⟨d4, pc4⟩ := st4
  obtain ⟨hpc4, hm4, h4, hs4, hr4, ho4⟩ := hst4
  simp only at hpc4; subst hpc4
  refine (stage_step hp' s4 s4_next rfl rfl h4).mono fun st hst ↦ ?_
  obtain ⟨hpc5, hm5, h5, hs5, hr5, ho5⟩ := hst
  simp only at hs1 hs2 hs3 hs4 hr1 hr2 hr3 hr4 ho1 ho2 ho3 ho4
  rw [hs1] at hs2; rw [hs2] at hs3; rw [hs3] at hs4; rw [hs4] at hs5
  -- the kept registers, stage by stage
  have k1 := s0_keeps.1
  have kr : ∀ r ∈ (.r9 :: keptRegs : List Reg64), st.data.regs.get64 r = d1.regs.get64 r := by
    intro r hr
    rw [hr5 r (keeps_get s4_keeps hr), hr4 r (keeps_get s3_keeps hr), hr3 r (keeps_get s2_keeps hr),
      hr2 r (keeps_get s1_keeps hr)]
  refine ⟨hpc5, hs5, fun z hz c hc ↦ ?_, fun r hr ↦ ?_, ?_, ?_, ?_, ?_, h5⟩
  · obtain ⟨-, a1, b1⟩ := srcAll_get s4_src hz hc
    obtain ⟨-, a2, b2⟩ := srcAll_get s3_src a1 b1
    obtain ⟨-, a3, b3⟩ := srcAll_get s2_src a2 b2
    obtain ⟨-, a4, b4⟩ := srcAll_get s1_src a3 b3
    have e5 := stage_bits h4 rfl hm5 s4_src (by decide) (by decide) hz hc
    have e4 := stage_bits h3 rfl hm4 s3_src (by decide) (by decide) a1 b1
    have e3 := stage_bits h2 rfl hm3 s2_src (by decide) (by decide) a2 b2
    have e2 := stage_bits h1 rfl hm2 s1_src (by decide) (by decide) a3 b3
    have e1 := stage_bits h rfl hm1 s0_src (by decide) (by decide) a4 b4
    have hc' := chainSrc_eq hz hc
    simp only [chainSrc] at hc'
    rw [hc'] at e1
    simp only [hs4, hs3, hs2, hs1] at e5 e4 e3 e2
    exact e5.trans (e4.trans (e3.trans (e2.trans e1)))
  · rw [kr r (List.mem_cons_of_mem _ hr)]
    exact hr1 r (keeps_get k1 hr)
  · rw [kr .r9 List.mem_cons_self, hm1.regs .r9 _ s0_keeps.2]
    simp [Sym.eval, BinOp.apply, low_W64, ext_W64, Setting.env, Env.ofMachine]
  · exact hm5.df.trans (hm4.df.trans (hm3.df.trans (hm2.df.trans hm1.df)))
  · exact (((hm1.kept_ro (stage_wf h)).trans (hm2.kept_ro (stage_wf h1))).trans
      (hm3.kept_ro (stage_wf h2))).trans ((hm4.kept_ro (stage_wf h3)).trans (hm5.kept_ro (stage_wf h4)))
  · rw [hs1] at ho2; rw [hs2] at ho3; rw [hs3] at ho4; rw [hs4] at ho5
    refine (((ho1.trans ho2).trans ho3).trans ho4 |>.trans ho5).mono fun a ha ↦ ?_
    simp only [FrameRange] at ha ⊢
    omega

end

end

end ProverAsm.Witness.X64.Tramp.Slice
