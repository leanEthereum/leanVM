module

public import ProverAsm.Witness.X64.Lanes.Walks
public meta import ProverAsm.Witness.X64.Lanes.Walks

/-!
# The transpose's stages after the gather, composed

From the head of the swap loop for `j = 8` (`257`) to the commit (`508`), the `lanes` closure runs
five stages (`ProverAsm.Witness.X64.Lanes.Walks`). Each output bit of each is one bit of its start
(`srcOf`, checked for every bit: `w8_src`, ...), so the frame's 64 words at `96` at the commit are
a fixed permutation of the bits of its 64 words at `704` at the swaps' start:

- `swaps_spec`: the machine runs from the swaps' start to the commit, where bit `c` of word `z` at
  frame offset `96` is bit `(chainSrc z c).2` of the start's word at `(chainSrc z c).1` (the
  stages' sources composed, `Walks`); the registers `keepRegs` kept, RCX the frame word at `48`
  and the frame word at `88` the start's RSI.
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure1Closure1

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

public section

/-- A leaf that keeps the registers `rs` keeps each of them. -/
theorem keeps_reg {S : SState} {rs : List Reg64} (h : Keeps S rs = true) {r : Reg64} (hr : r ∈ rs) :
    S.reg r = some (.reg r) := by
  exact beq_iff_eq.mp (List.all_eq_true.mp h r hr)

/-- **A frame word below the written range** is unchanged. -/
theorem word_below {d d' : DataMem} {f : BitVec 64} {lo hi o : Nat}
    (hs : SameOutside d d' (FrameRange f lo hi)) (hnw : f.toNat + hi ≤ 2 ^ 64) (hl : lo ≤ hi)
    (ho : o + 8 ≤ lo) : word d' (f + BitVec.ofNat 64 o) = word d (f + BitVec.ofNat 64 o) := by
  have hc : ∀ i < 8, d'.get? (f + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (f + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ hs _ fun ⟨h1, _⟩ ↦ by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := o) (by omega), Nat.mod_eq_of_lt (a := i) (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    omega
  unfold word
  rw [loadInt_congr hc]

end

section
variable [Host]

/-- **The swaps, the fix and `transpose4`**: from the swap loop's head for `j = 8` (`257`), the
machine reaches the commit (`508`), where bit `c` of the frame word `z` at `96` is the source bit
`chainSrc z c` of the frame words at `704` at the start; RSP and the registers `keepRegs` are the
start's, RCX the start's frame word at `48`, the frame word at `88` the start's RSI, and memory
outside the frame's bytes `[88, 1216)` is the start's. -/
public theorem swaps_spec {k : Nat} (hp : Placed code k) {m : MachineData} (h : StageOk m 960 0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 508) ∧ rspOf st.data = rspOf m ∧
      (∀ z < 64, ∀ c < 64, (word st.data.dmem (rspOf m + BitVec.ofNat 64 (96 + 8 * z))).getLsbD c =
        (word m.dmem (rspOf m + BitVec.ofNat 64 (704 + 8 * (chainSrc z c).1))).getLsbD
          (chainSrc z c).2) ∧
      (∀ r ∈ keepRegs, st.data.regs.get64 r = m.regs.get64 r) ∧
      st.data.regs.get64 .rcx = word m.dmem (rspOf m + BitVec.ofNat 64 48) ∧
      word st.data.dmem (rspOf m + BitVec.ofNat 64 88) = m.regs.get64 .rsi ∧
      SameOutside m.dmem st.data.dmem (FrameRange (rspOf m) 88 1216)) ⟨m, Host.addrOf (k + 257)⟩ := by
  refine (stage_step hp w8 w8_next h).bind fun st1 hst1 ↦ ?_
  obtain ⟨d1, pc1⟩ := st1
  obtain ⟨hpc1, hm1, h1, hs1, hr1, ho1⟩ := hst1
  simp only at hpc1; subst hpc1
  refine (stage_step hp w4 w4_next h1).bind fun st2 hst2 ↦ ?_
  obtain ⟨d2, pc2⟩ := st2
  obtain ⟨hpc2, hm2, h2, hs2, hr2, ho2⟩ := hst2
  simp only at hpc2; subst hpc2
  refine (stage_step hp w2 w2_next h2).bind fun st3 hst3 ↦ ?_
  obtain ⟨d3, pc3⟩ := st3
  obtain ⟨hpc3, hm3, h3, hs3, hr3, ho3⟩ := hst3
  simp only at hpc3; subst hpc3
  refine (stage_step hp w1 w1_next h3).bind fun st4 hst4 ↦ ?_
  obtain ⟨d4, pc4⟩ := st4
  obtain ⟨hpc4, hm4, h4, hs4, hr4, ho4⟩ := hst4
  simp only at hpc4; subst hpc4
  refine (stage_last hp wFix wFix_end h4).mono fun st hst ↦ ?_
  obtain ⟨hpc5, hm5, hs5, hr5, ho5⟩ := hst
  simp only at hs1 hs2 hs3 hs4 hr1 hr2 hr3 hr4 ho1 ho2 ho3 ho4
  obtain ⟨hk5, hrcx, h88⟩ := wFix_regs
  have hnw : (rspOf m).toNat + 1216 ≤ 2 ^ 64 := by have := h.noWrap; simp only [frameSize] at this; omega
  -- The registers every stage keeps.
  have hkeep : ∀ r ∈ keepRegs, st.data.regs.get64 r = m.regs.get64 r := fun r hr ↦ by
    rw [hr5 r (keeps_reg hk5 hr), hr4 r (keeps_reg w1_keeps hr), hr3 r (keeps_reg w2_keeps hr),
      hr2 r (keeps_reg w4_keeps hr), hr1 r (keeps_reg w8_keeps hr)]
  -- Memory at the fix's start: the start's outside the swaps' frame words.
  have ho4' : SameOutside m.dmem d4.dmem (FrameRange (rspOf m) 704 1216) := by
    rw [hs1] at ho2; rw [hs2, hs1] at ho3; rw [hs3, hs2, hs1] at ho4
    exact (((ho1.trans ho2).trans ho3).trans ho4).mono fun a ha ↦ by
      simp only [FrameRange] at ha ⊢; omega
  refine ⟨hpc5, by rw [hs5, hs4, hs3, hs2, hs1], fun z hz c hc ↦ ?_, hkeep, ?_, ?_, ?_⟩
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
  · rw [hm5.regs .rcx _ hrcx, show (Sym.load 0 48 8).eval (stageEnv d4) = (stageEnv d4).load 0 48 8
      from rfl, ← word_start h4 (by decide), hs4, hs3, hs2, hs1]
    exact word_below ho4' hnw (by decide) (by decide)
  · have hF : rspOf d4 = rspOf m := by rw [hs4, hs3, hs2, hs1]
    rw [← hF, word_leaf (stage_wf h4) hm5 (by decide), h88]
    show d4.regs.get64 .rsi = _
    rw [hr4 .rsi (keeps_reg w1_keeps (by simp [keepRegs])), hr3 .rsi (keeps_reg w2_keeps (by simp [keepRegs])),
      hr2 .rsi (keeps_reg w4_keeps (by simp [keepRegs])), hr1 .rsi (keeps_reg w8_keeps (by simp [keepRegs]))]
  · rw [show rspOf d4 = rspOf m by rw [hs4, hs3, hs2, hs1]] at ho5
    refine (ho4'.trans ho5).mono fun a ha ↦ ?_
    simp only [FrameRange] at ha ⊢
    omega

end

end ProverAsm.Witness.X64.Lanes
