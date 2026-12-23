module

public import NativeRustcVmArm.Whir.FoldRounds.Entry
public import NativeRustcVmArm.Whir.State
public import NativeRustcVmArm.Whir.TFrame
public meta import NativeRustcVmArm.Spec.Sumcheck
public meta import NativeRustcVmArm.Whir.FoldRounds.Entry

/-!
# Plain fold sumcheck's call frame

The compiler passes the previous claim by mutable reference to a temporary copy. Its challenge
output starts immediately after the old alpha prefix in the caller's workspace.
-/

namespace NativeRustcVmArm.Whir.FoldRounds

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.FoldRounds
open NativeVm.Model NativeRustcVm.Whir NativeRustcVm.Transcript
open NativeRustcVm (Region WordAt EWAt InAny)
open NativeRustcVmArm.Ring (Fr)

@[expose] public section

abbrev wptr (m : MachineData) : BitVec 64 := m.regs.X2.toBitVec
abbrev tptr (m : MachineData) : BitVec 64 := m.regs.X0.toBitVec
abbrev tailPtr (m : MachineData) (w : WhirStateW) : BitVec 64 := off (wptr m) (32 + 24 * w.alphas.size)

def outputs (m : MachineData) : List Region := [⟨wptr m, stateBytes⟩, ⟨tptr m, tstateBytes⟩]

end

public section

variable {m st : MachineData} {a : Region} {s : TState} {w : WhirStateW}

private theorem hframe : 96 ≤ foldRoundsStack := by unfold foldRoundsStack; omega

private theorem callWrites : ∀ wr ∈ callS.mem,
    (wr.r = 0 ∧ wr.off + wr.n ≤ 96) ∨ (wr.r = 1 ∧ 24 ≤ wr.off ∧ wr.off + wr.n ≤ 32) := by
  native_decide

variable [Host]

/-- The prologue's writes are in its frame and the buffer length. -/
theorem callRegions (pre : FoldRoundsPre a s w m) {q : BitVec 64}
    (h : Written (entryEnv m) callS q) :
    InRange (frameBase m) 96 q ∨ InRange (off (wptr m) 24) 8 q := by
  have hwf := entryWf pre
  obtain ⟨wr, hwr, b, sz, hb, h1, h2⟩ := h
  rcases callWrites wr hwr with ⟨hr, hle⟩ | ⟨hr, hlo, hhi⟩
  · rw [hr] at hb
    have hb' : (entryEnv m).regions[0]? = some (frameBase m, 96) := rfl
    rw [hb'] at hb
    obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
    exact .inl ((Sym.inRange_iff (hwf.noWrap 0 _ _ rfl)).mpr ⟨by omega, by omega⟩)
  · rw [hr] at hb
    have hb' : (entryEnv m).regions[1]? = some (wptr m, stateBytes) := rfl
    rw [hb'] at hb
    obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
    have hn := hwf.noWrap 1 _ _ rfl
    have hne : (off (wptr m) 24).toNat = (wptr m).toNat + 24 := toNat_off (by
      have hs : stateBytes = 13640 := rfl
      omega)
    exact .inr ((Sym.inRange_iff (NativeRustcVm.NoWrap.sub hn (by decide : 24 + 8 ≤ stateBytes))).mpr
      (by rw [hne]; omega))

/-- At the call the saved registers and frame slots still hold their entry values. -/
theorem callFrame (pre : FoldRoundsPre a s w m) (hm : Match (entryEnv m) callS st) :
    Frame m 96 foldRoundsStack slots (outputs m) st := by
  have hwf := entryWf pre
  refine ⟨?_, slotsAt_of_writes hm (by native_decide), ?_, ?_, hm.kept hwf⟩
  · have hs : st.regs.SP.toBitVec = frameBase m + BitVec.ofInt 64 0 := hm.sp
    change st.regs.SP.toBitVec = frameBase m
    simpa only [BitVec.ofInt_ofNat, BitVec.add_zero] using hs
  · intro r hr hn
    have hk : ∀ x ∈ freeRegs slots, callS.reg x = some (.reg x) := by native_decide
    exact reg_eq (hm.regs r _ (hk r (mem_freeRegs hr hn)))
  · intro q hq
    refine hm.get?_mem0 hwf fun hw ↦ hq ?_
    rcases callRegions pre hw with hs | hw
    · exact .inr (inRange_frame hs hframe pre.1.1.2.1)
    · exact .inl ⟨⟨wptr m, stateBytes⟩, by simp [outputs],
        NativeRustcVm.InRange.of_sub hw (hwf.noWrap 1 _ _ rfl) (by decide : 24 + 8 ≤ stateBytes)⟩

/-- The call's pointers are the frame temporaries and the old end of `w.alphas`. -/
theorem callArgs (pre : FoldRoundsPre a s w m) (hm : Match (entryEnv m) callS st) :
    st.regs.X0.toBitVec = frameBase m ∧ st.regs.X1.toBitVec = tptr m ∧
    st.regs.X2.toBitVec = off (frameBase m) 32 ∧ st.regs.X3 = 3 ∧
    st.regs.X4.toBitVec = tailPtr m w ∧ st.regs.X5 = m.regs.X1 ∧
    st.regs.X19.toBitVec = wptr m := by
  have hload : (entryEnv m).load 1 24 8 = w.alphas.size.toUInt64.toBitVec :=
    load_word (env := entryEnv m) (r := 1) (off := 24) pre.2.2.1.alphas.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : st.regs.X0.toBitVec = frameBase m + BitVec.ofInt 64 0 := hm.regs .X0 (.ptr 0 0) rfl
    simpa only [BitVec.ofInt_ofNat, BitVec.add_zero] using h
  · exact hm.regs .X1 _ rfl
  · exact hm.regs .X2 _ rfl
  · exact UInt64.toBitVec_inj.mp (hm.regs .X3 _ rfl)
  · have h : st.regs.X4.toBitVec = ((entryEnv m).load 1 24 8) * 24#64 +
        (wptr m + 32#64) := by
      have he := hm.regs .X4
        (.bin .add .W64 (.bin .mul .W64 (.load 1 24 8) (.lit 24)) (.ptr 1 32)) rfl
      change (st.regs.getXReg .X4).toBitVec = _
      simpa only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat,
        show (entryEnv m).base 1 = wptr m from rfl] using he
    rw [h, hload, BitVec.add_comm]
    change (wptr m + BitVec.ofNat 64 32) +
      (BitVec.ofNat 64 w.alphas.size * BitVec.ofNat 64 24) = tailPtr m w
    rw [← BitVec.ofNat_mul, addr_add, Nat.mul_comm w.alphas.size]
  · exact UInt64.toBitVec_inj.mp (hm.regs .X5 _ rfl)
  · have h : st.regs.X19.toBitVec = wptr m + BitVec.ofInt 64 0 := hm.regs .X19 (.ptr 1 0) rfl
    simpa only [BitVec.ofInt_ofNat, BitVec.add_zero] using h

/-- Before the call, the old claim is copied to the mutable argument. -/
theorem callClaim (pre : FoldRoundsPre a s w m) (hm : Match (entryEnv m) callS st) :
    EWAt st.dmem (off (frameBase m) 32) w.claim := by
  obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.mp pre.2.2.1.claim
  have hload0 : (entryEnv m).load 1 0 8 = w.claim.c0.toBitVec :=
    load_word (env := entryEnv m) (r := 1) (off := 0) (by simpa using h0)
  have hload1 : (entryEnv m).load 1 8 8 = w.claim.c1.toBitVec :=
    load_word (env := entryEnv m) (r := 1) (off := 8) h1
  have hload2 : (entryEnv m).load 1 16 8 = w.claim.c2.toBitVec :=
    load_word (env := entryEnv m) (r := 1) (off := 16) h2
  apply NativeRustcVm.ewAt_iff.mpr
  refine ⟨?_, ?_, ?_⟩
  · have h := Match.wordAt_write hm (r := 0) (o := 32) rfl (by native_decide) (v := .load 1 0 8) (by native_decide)
    exact (by simpa only [Sym.eval, hload0, UInt64.ofBitVec_toBitVec] using h)
  · have h := Match.wordAt_write hm (r := 0) (o := 40) rfl (by native_decide) (v := .load 1 8 8) (by native_decide)
    change WordAt st.dmem (off (off (frameBase m) 32) 8) w.claim.c1
    rw [off_off]
    simpa only [Sym.eval, hload1, UInt64.ofBitVec_toBitVec] using h
  · have h := Match.wordAt_write hm (r := 0) (o := 48) rfl (by native_decide) (v := .load 1 16 8) (by native_decide)
    change WordAt st.dmem (off (off (frameBase m) 32) 16) w.claim.c2
    rw [off_off]
    simpa only [Sym.eval, hload2, UInt64.ofBitVec_toBitVec] using h

/-- The length written by the guarded resize. -/
theorem callLength (pre : FoldRoundsPre a s w m) (hm : Match (entryEnv m) callS st) :
    WordAt st.dmem (off (wptr m) alphasOff) (w.alphas.size + m.regs.X1.toNat).toUInt64 := by
  have hload : (entryEnv m).load 1 24 8 = w.alphas.size.toUInt64.toBitVec :=
    load_word (env := entryEnv m) (r := 1) (off := 24) pre.2.2.1.alphas.2.1
  have h := Match.wordAt_write hm (r := 1) (o := 24) rfl (by native_decide)
    (v := .bin .add .W64 (.load 1 24 8) (.reg .X1)) (by native_decide)
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs] at h
  change WordAt st.dmem (off (wptr m) alphasOff)
    (UInt64.ofBitVec ((entryEnv m).load 1 24 8 + m.regs.X1.toBitVec)) at h
  rw [hload] at h
  have hn : (w.alphas.size + m.regs.X1.toNat).toUInt64.toBitVec =
      w.alphas.size.toUInt64.toBitVec + m.regs.X1.toBitVec := by
    rw [show (w.alphas.size + m.regs.X1.toNat).toUInt64.toBitVec =
      BitVec.ofNat 64 (w.alphas.size + m.regs.X1.toNat) from rfl, BitVec.ofNat_add]
    rw [← UInt64.toNat_toBitVec m.regs.X1, BitVec.ofNat_toNat]
    rfl
  rwa [← hn, UInt64.ofBitVec_toBitVec] at h

omit [Host] in
private theorem asFr (h : Frame m 96 foldRoundsStack slots (outputs m) st) :
    Fr m 96 foldRoundsStack slots [] (InAny (outputs m)) st := by
  refine ⟨h.sp, by simp, ?_, ?_, h.kept⟩
  · intro p hp
    rw [NativeRustcVm.WordAt, Top.wordBytes_byteOf]
    exact h.frame p hp
  · exact fun p hp ↦ h.same p fun hq ↦ hp hq.symm

private theorem callerCtx (pre : FoldRoundsPre a s w m) :
    TCtx m 96 foldRoundsStack (tptr m) a (InAny (outputs m)) := by
  obtain ⟨⟨hs, hrc, -, ht, -⟩, hts, -, -, ⟨ho, -⟩⟩ := pre
  obtain ⟨hmt, hma, hta⟩ := hts.footprint
  have hfn := (frame_ok hs hframe).2.1
  refine ⟨hs, hrc, ht, hts.footprint, hframe, by native_decide, ?_, ?_, ?_, ?_⟩
  · rintro q ⟨r, hr, hq⟩
    simp only [outputs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact NativeRustcVm.Apart.not_inRange ho.2.2.2.2.2 ho.2.1 hrc.2.1 hq
    · exact NativeRustcVm.Apart.not_inRange ht.2.2 hmt.2 hrc.2.1 hq
  · rintro q ⟨r, hr, hq⟩
    simp only [outputs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact NativeRustcVm.Apart.not_inRange ho.2.2.2.1 ho.2.1 hma.2 hq
    · exact NativeRustcVm.Apart.not_inRange hta hmt.2 hma.2 hq
  · exact fun q hq ↦ ⟨⟨tptr m, tstateBytes⟩, by simp [outputs], hq⟩
  · rintro q ⟨r, hr, hq⟩
    simp only [outputs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact NativeRustcVm.Apart.not_inRange (apart_frame ho.2.2.2.2.1 hframe hs.2.1) ho.2.1 hfn hq
    · exact NativeRustcVm.Apart.not_inRange (apart_frame ht.1 hframe hs.2.1) hmt.2 hfn hq

private theorem tail_in (pre : FoldRoundsPre a s w m) :
    32 + 24 * w.alphas.size + 24 * m.regs.X1.toNat ≤ stateBytes := by
  have hs : w.alphas.size + m.regs.X1.toNat ≤ 30 := pre.2.2.2.1
  show 32 + 24 * w.alphas.size + 24 * m.regs.X1.toNat ≤ 13640
  omega

private theorem tail_apart (pre : FoldRoundsPre a s w m) {p : BitVec 64} {n : Nat}
    (ha : Apart (wptr m) stateBytes p n) : Apart (tailPtr m w) (24 * m.regs.X1.toNat) p n := by
  have hw : (wptr m).toNat + stateBytes ≤ 2 ^ 64 := pre.2.2.2.2.1.2.1
  have ht := tail_in pre
  have hs : 32 + 24 * w.alphas.size < stateBytes := by
    have hlen : w.alphas.size + m.regs.X1.toNat ≤ 30 := pre.2.2.2.1
    show 32 + 24 * w.alphas.size < 13640
    omega
  unfold Apart at ha ⊢
  rw [toNat_off (by omega)]
  omega

/-- The machine call has the plain sumcheck's exact precondition. -/
theorem callPre (pre : FoldRoundsPre a s w m) (hm : Match (entryEnv m) callS st) :
    SumcheckPlainPre a s w.claim st := by
  have hctx := callerCtx pre
  have hf := callFrame pre hm
  have hfr := asFr hf
  have hts := pre.2.1
  have ho := pre.2.2.2.2.1
  have hf96 : 96 + sumcheckPlainStack ≤ foldRoundsStack := le_rfl
  have hloc0 : OutOk st (tptr m) a (off (frameBase m) 0) 32 sumcheckPlainStack :=
    hctx.localOk hfr hf96 (o := 0) (by native_decide)
  have hloc32 : OutOk st (tptr m) a (off (frameBase m) 32) 24 sumcheckPlainStack :=
    hctx.localOk hfr hf96 (o := 32) (by native_decide)
  have htail0 : OutOk m (tptr m) a (tailPtr m w) (24 * m.regs.X1.toNat) foldRoundsStack :=
    ⟨NativeRustcVm.Mapped.sub ho.1 (tail_in pre),
      NativeRustcVm.NoWrap.sub ho.2.1 (tail_in pre), tail_apart pre ho.2.2.1,
      tail_apart pre ho.2.2.2.1, tail_apart pre ho.2.2.2.2.1, tail_apart pre ho.2.2.2.2.2⟩
  have htail := hctx.outOk hfr hf96 htail0
  have hframeApart := tail_apart pre (apart_frame ho.2.2.2.2.1 hframe pre.1.1.2.1)
  have hfN := (frame_ok pre.1.1 hframe).2.1
  change Apart (tailPtr m w) (24 * m.regs.X1.toNat) (frameBase m) 96 at hframeApart
  have hfn : (frameBase m).toNat + 96 ≤ 2 ^ 64 := hfN
  have e32 : (off (frameBase m) 32).toNat = (frameBase m).toNat + 32 := toNat_off (by omega)
  have hcopy : TStateAt st.dmem (tptr m) a s := by
    refine hts.frame hf.kept ?_ (hm.sameOutside (entryWf pre))
    intro p hp
    rcases callRegions pre hp with hp | hp
    · exact ⟨NativeRustcVm.Apart.not_inRange (apart_frame pre.1.2.2.2.1.1 hframe pre.1.1.2.1).symm
          hfN hts.footprint.1.2 hp,
        NativeRustcVm.Apart.not_inRange (apart_frame pre.1.2.2.2.1.2.1 hframe pre.1.1.2.1).symm
          hfN hts.footprint.2.1.2 hp⟩
    · have hp' := NativeRustcVm.InRange.of_sub hp ho.2.1 (by decide : 24 + 8 ≤ stateBytes)
      exact ⟨NativeRustcVm.Apart.not_inRange ho.2.2.1 ho.2.1 hts.footprint.1.2 hp',
        NativeRustcVm.Apart.not_inRange ho.2.2.2.1 ho.2.1 hts.footprint.2.1.2 hp'⟩
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := callArgs pre hm
  unfold SumcheckPlainPre SumcheckOk
  rw [h0, h1, h2, h3, h4, h5]
  refine ⟨hctx.stackOk hfr hf96, hctx.rcAt hfr hf96, hcopy, hctx.tstateOk hfr hf96,
    by native_decide, by native_decide, ?_, htail, ?_, callClaim pre hm, hloc32, ?_, ?_⟩
  · simpa only [off_zero] using hloc0
  all_goals unfold Apart at *
  · omega
  · rw [e32]; omega
  · rw [e32]; omega

end

end NativeRustcVmArm.Whir.FoldRounds
