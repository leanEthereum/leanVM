module

public import ProverAsm.Witness.X64.Lanes.Walks
public import ProverAsm.Heavy
public meta import ProverAsm.Witness.X64.Lanes.Walks

/-!
# The transpose's stages after the gather, composed

From the head of the swap loop for `j = 8` (`257`) to the commit (`508`), the `lanes` closure runs
five stages (`ProverAsm.Witness.X64.Lanes.Walks`). Each output bit of each is one bit of its start
(`srcOf`, checked for every bit: `w8_src`, ...), so the frame's 64 words at `96` at the commit are
a fixed permutation of the bits of its 64 words at `704` at the swaps' start:

- `chainSrc z c`: the source of bit `c` of word `z` at the commit, the stages' sources composed;
- `swaps_spec`: the machine runs from the swaps' start to the commit, where bit `c` of word `z` at
  frame offset `96` is bit `(chainSrc z c).2` of the start's word at `(chainSrc z c).1`.
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure1Closure1

@[expose] public section

/-- Every bit of the 64 words from `base` in the leaf `S` has a source, a word of the frame from
`704` to `1216`. -/
def SrcAll (S : SState) (base : Nat) : Bool :=
  (List.range 64).all fun z ↦ (List.range 64).all fun c ↦
    match srcOf S (base + 8 * z) c with
    | some (r, o', c') => r == 0 && decide (704 ≤ o') && decide (o' < 1216) && o' % 8 == 0 && decide (c' < 64)
    | none => false

/-- A stage's source, as a word index from `704` and a bit. -/
def srcW (S : SState) (base z c : Nat) : Nat × Nat :=
  match srcOf S (base + 8 * z) c with
  | some (_, o', c') => ((o' - 704) / 8, c')
  | none => (0, 0)

/-- **The composed source** of bit `c` of word `z` at the commit, as a word from `704` at the
swaps' start and a bit. -/
def chainSrc (z c : Nat) : Nat × Nat :=
  let p := srcW wFix.S0 96 z c
  let p := srcW w1.S0 704 p.1 p.2
  let p := srcW w2.S0 704 p.1 p.2
  let p := srcW w4.S0 704 p.1 p.2
  srcW w8.S0 704 p.1 p.2

end

theorem w8_next : NextOk w8.S0 832 0 704 1216 = true := by heavy_decide
theorem w4_next : NextOk w4.S0 768 0 704 1216 = true := by heavy_decide
theorem w2_next : NextOk w2.S0 736 0 704 1216 = true := by heavy_decide
theorem w1_next : NextOk w1.S0 1248 16 704 1216 = true := by heavy_decide
theorem wFix_end : EndOk wFix.S0 88 1216 = true := by heavy_decide

theorem w8_src : SrcAll w8.S0 704 = true := by heavy_decide
theorem w4_src : SrcAll w4.S0 704 = true := by heavy_decide
theorem w2_src : SrcAll w2.S0 704 = true := by heavy_decide
theorem w1_src : SrcAll w1.S0 704 = true := by heavy_decide
theorem wFix_src : SrcAll wFix.S0 96 = true := by heavy_decide

public section

theorem srcAll_get {S : SState} {base : Nat} (h : SrcAll S base = true) {z c : Nat} (hz : z < 64)
    (hc : c < 64) :
    srcOf S (base + 8 * z) c = some (0, 704 + 8 * (srcW S base z c).1, (srcW S base z c).2) ∧
      (srcW S base z c).1 < 64 ∧ (srcW S base z c).2 < 64 := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h z (List.mem_range.mpr hz)) c
    (List.mem_range.mpr hc)
  unfold srcW
  revert this
  cases hs : srcOf S (base + 8 * z) c with
  | none => simp
  | some t =>
    obtain ⟨r, o', c'⟩ := t
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    rintro ⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩
    exact ⟨by rw [show 704 + 8 * ((o' - 704) / 8) = o' by omega], by omega, h4⟩

variable [Kraken.Labels]

/-- **A stage's bits**: bit `c` of word `z` from `base` at a leaf with every source is its source's
bit at the start. -/
theorem stage_bits {m d : MachineData} {S : SState} {rc : Int} {di base : Nat}
    (h : StageOk m rc di) (hm : Match (stageEnv m) S d) (hs : SrcAll S base = true)
    (hb : base + 512 ≤ frameSize) {z c : Nat} (hz : z < 64) (hc : c < 64) :
    (word d.dmem (rspOf m + BitVec.ofNat 64 (base + 8 * z))).getLsbD c =
      (word m.dmem (rspOf m + BitVec.ofNat 64 (704 + 8 * (srcW S base z c).1))).getLsbD
        (srcW S base z c).2 := by
  obtain ⟨h1, h2, -⟩ := srcAll_get hs hz hc
  exact bit_of_srcOf h hm (by omega) hc h1 (by simp only [frameSize]; omega)

end

section
variable [Host]

/-- **The swaps, the fix and `transpose4`**: from the swap loop's head for `j = 8` (`257`), the
machine reaches the commit (`508`), where bit `c` of the frame word `z` at `96` is the source bit
`chainSrc z c` of the frame words at `704` at the start; RSP and the registers every stage keeps
are the start's, and memory outside the frame's bytes `[88, 1216)` is the start's. -/
public theorem swaps_spec {k : Nat} (hp : Placed code k) {m : MachineData} (h : StageOk m 960 0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 508) ∧ rspOf st.data = rspOf m ∧
      (∀ z < 64, ∀ c < 64, (word st.data.dmem (rspOf m + BitVec.ofNat 64 (96 + 8 * z))).getLsbD c =
        (word m.dmem (rspOf m + BitVec.ofNat 64 (704 + 8 * (chainSrc z c).1))).getLsbD
          (chainSrc z c).2) ∧
      SameOutside m.dmem st.data.dmem (FrameRange (rspOf m) 88 1216)) ⟨m, Host.addrOf (k + 257)⟩ := by
  refine (stage_step hp w8 w8_next h).bind fun st1 hst1 ↦ ?_
  obtain ⟨d1, pc1⟩ := st1
  obtain ⟨hpc1, hm1, h1, hs1, -, ho1⟩ := hst1
  simp only at hpc1; subst hpc1
  refine (stage_step hp w4 w4_next h1).bind fun st2 hst2 ↦ ?_
  obtain ⟨d2, pc2⟩ := st2
  obtain ⟨hpc2, hm2, h2, hs2, -, ho2⟩ := hst2
  simp only at hpc2; subst hpc2
  refine (stage_step hp w2 w2_next h2).bind fun st3 hst3 ↦ ?_
  obtain ⟨d3, pc3⟩ := st3
  obtain ⟨hpc3, hm3, h3, hs3, -, ho3⟩ := hst3
  simp only at hpc3; subst hpc3
  refine (stage_step hp w1 w1_next h3).bind fun st4 hst4 ↦ ?_
  obtain ⟨d4, pc4⟩ := st4
  obtain ⟨hpc4, hm4, h4, hs4, -, ho4⟩ := hst4
  simp only at hpc4; subst hpc4
  refine (stage_last hp wFix wFix_end h4).mono fun st hst ↦ ?_
  obtain ⟨hpc5, hm5, hs5, -, ho5⟩ := hst
  simp only at hs1 hs2 hs3 hs4
  refine ⟨hpc5, by rw [hs5, hs4, hs3, hs2, hs1], fun z hz c hc ↦ ?_, ?_⟩
  · obtain ⟨-, a1, b1⟩ := srcAll_get wFix_src hz hc
    obtain ⟨-, a2, b2⟩ := srcAll_get w1_src a1 b1
    obtain ⟨-, a3, b3⟩ := srcAll_get w2_src a2 b2
    obtain ⟨-, a4, b4⟩ := srcAll_get w4_src a3 b3
    have e5 := stage_bits h4 hm5 wFix_src (by decide) hz hc
    have e4 := stage_bits h3 hm4 w1_src (by decide) a1 b1
    have e3 := stage_bits h2 hm3 w2_src (by decide) a2 b2
    have e2 := stage_bits h1 hm2 w4_src (by decide) a3 b3
    have e1 := stage_bits h hm1 w8_src (by decide) a4 b4
    simp only at e5 e4 e3 e2 e1
    rw [hs4, hs3, hs2, hs1] at e5
    rw [hs3, hs2, hs1] at e4
    rw [hs2, hs1] at e3
    rw [hs1] at e2
    exact e5.trans (e4.trans (e3.trans (e2.trans e1)))
  · simp only at ho1 ho2 ho3 ho4
    rw [hs1] at ho2; rw [hs2, hs1] at ho3; rw [hs3, hs2, hs1] at ho4; rw [hs4, hs3, hs2, hs1] at ho5
    refine (((ho1.trans ho2).trans ho3).trans ho4 |>.trans ho5).mono fun a ha ↦ ?_
    simp only [FrameRange] at ha ⊢
    omega

end

end ProverAsm.Witness.X64.Lanes
