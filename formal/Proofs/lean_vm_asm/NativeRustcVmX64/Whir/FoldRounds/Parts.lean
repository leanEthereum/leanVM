module

public import NativeRustcVmX64.Whir.FoldRounds.Basic
public import NativeRustcVmX64.Whir.TFrame
public meta import NativeRustcVm.Whir.Rep
public meta import NativeRustcVmX64.Spec.Sumcheck

namespace NativeRustcVmX64.Whir.FoldRounds

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Transcript (Frame)

@[expose] public section

abbrev outs (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (pA m) stateBytes q ∨ InRange (tA m) tstateBytes q

abbrev Same (m d : MachineData) := SameOutside m.dmem d.dmem
  (fun q ↦ outs m q ∨ InRange (stackBelow m foldRoundsStack) foldRoundsStack q)

end

public section

variable [Host] {m d : MachineData} {a : NativeRustcVm.Region} {s : TState} {w : WhirStateW}
private theorem hS (h : FoldRoundsPre a s w m) : StackOk m foldRoundsStack := h.1.1
private theorem hp (h : FoldRoundsPre a s w m) :
    OutOk m (tA m) a (pA m) stateBytes foldRoundsStack := h.2.2.2.2.2.1.1
private theorem ht (h : FoldRoundsPre a s w m) : TStateAt m.dmem (tA m) a s := h.2.1
private theorem hg (h : FoldRoundsPre a s w m) :
    GotAt m foldRoundsStack ([(tA m, tstateBytes), (a.addr, a.size), (pA m, stateBytes)] ++ rodataAreas)
      ["memcpy"] := h.2.2.2.2.2.2

omit [Host] in
private theorem hF : 96 ≤ foldRoundsStack := Nat.le_add_right _ _
omit [Host] in
private theorem hN : 96 + sumcheckPlainStack ≤ foldRoundsStack := le_rfl

theorem tail_bound (h : FoldRoundsPre a s w m) : tailOff w + 24 * count m ≤ stateBytes := by
  have hlen : w.alphas.size + count m ≤ 30 := h.2.2.2.2.1
  unfold tailOff stateBytes
  omega

theorem alpha_range (h : FoldRoundsPre a s w m) {q : BitVec 64} :
    InRange (alphaA m w) (24 * count m) q → InRange (pA m) stateBytes q :=
  Transcript.inRange_of_off (hp h).2.1 (tail_bound h)

private theorem count_range (h : FoldRoundsPre a s w m) {q : BitVec 64} :
    InRange (off (pA m) 24) 8 q → InRange (pA m) stateBytes q :=
  Transcript.inRange_of_off (hp h).2.1 (by native_decide)

private theorem frame_range (h : FoldRoundsPre a s w m) {q : BitVec 64} :
    InRange (fb m) 96 q → InRange (stackBelow m foldRoundsStack) foldRoundsStack q :=
  Transcript.inRange_frame_stack (hS h).2.1 (hS h).1 hF

theorem HeadAt.same' (hh : HeadAt m w d) (h : FoldRoundsPre a s w m) : Same m d :=
  SameOutside.mono hh.same fun _ hz ↦ hz.elim (fun hq ↦ .inr (frame_range h hq))
    (fun hq ↦ .inl (.inl (count_range h hq)))

private theorem got_keep (h : FoldRoundsPre a s w m) {d : MachineData} (hs : Same m d) :
    ∀ l ∈ ["memcpy"], ∀ i < 8, d.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
      m.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := by
  have hgot := (hg h).areas (areas' := [(pA m, stateBytes), (tA m, tstateBytes)]) (by
    intro ar ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp)
  apply GotAt.unchanged_vm hgot (hS h)
  · intro ar ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact (hp h).2.1
    · exact (ht h).footprint.1.2
  · intro q hq
    apply hs q
    rintro ((hr | hr) | hr)
    · exact hq (.inr ⟨(pA m, stateBytes), by simp, hr⟩)
    · exact hq (.inr ⟨(tA m, tstateBytes), by simp, hr⟩)
    · exact hq (.inl hr)

/-- The state and transcript are the only writable areas outside the frame. -/
theorem context (h : FoldRoundsPre a s w m) :
    TCtx m 96 foldRoundsStack (tA m) a (outs m) := by
  have hrc := h.1.2.1
  have htok := h.1.2.2.2.1
  have hfp := (ht h).footprint
  have hwp := hp h
  have hfnw := Transcript.frame_noWrap (hS h) hF
  refine ⟨hS h, hrc, htok, hfp, hF, fun _ ↦ Or.inr, ?_, ?_, ?_, ?_, ?_⟩
  · rintro q (hq | hq) hr
    · exact NativeRustcVm.Apart.not_inRange hwp.2.2.2.2.2 hwp.2.1 hrc.2.1 hq hr
    · exact NativeRustcVm.Apart.not_inRange htok.2.2 hfp.1.2 hrc.2.1 hq hr
  · rintro q (hq | hq) hr
    · exact NativeRustcVm.Apart.not_inRange hwp.2.2.2.1 hwp.2.1 hfp.2.1.2 hq hr
    · exact NativeRustcVm.Apart.not_inRange hfp.2.2 hfp.1.2 hfp.2.1.2 hq hr
  · rintro q (hq | hq) hr
    · exact NativeRustcVm.Apart.not_inRange
        (Transcript.apart_frame hwp.2.2.2.2.1 (hS h).1 hF) hwp.2.1 hfnw hq hr
    · exact NativeRustcVm.Apart.not_inRange
        (Transcript.apart_frame htok.1 (hS h).1 hF) hfp.1.2 hfnw hq hr
  · apply (hg h).areas
    intro ar har
    simp only [List.mem_cons, List.not_mem_nil, or_false] at har
    rcases har with rfl | rfl | rfl
    · simp
    · simp
    · exact List.mem_append_right _ rc_mem_rodata
  · intro st hs i hi
    exact got_keep h hs "memcpy" (by simp) i hi

private theorem init_transcript (h : FoldRoundsPre a s w m) (hh : HeadAt m w d) :
    TStateAt d.dmem (tA m) a s := by
  have c := context h
  apply (ht h).frame hh.frame.kept ?_ hh.same
  intro q hq
  rcases hq with hq | hq
  · exact c.stack_not_t (frame_range h hq)
  · have hb := count_range h hq
    have hp := hp h
    have hf := (ht h).footprint
    exact ⟨NativeRustcVm.Apart.not_inRange hp.2.2.1 hp.2.1 hf.1.2 hb,
      NativeRustcVm.Apart.not_inRange hp.2.2.2.1 hp.2.1 hf.2.1.2 hb⟩

/-- At the verified call setup every outgoing pointer satisfies the actual plain
sumcheck contract, including the claim's separation from the alpha output. -/
theorem call_pre (h : FoldRoundsPre a s w m) (hh : HeadAt m w d) : SumcheckPlainPre a s w.claim d := by
  have c := context h
  have hs : rspOf d = fb m := hh.frame.sp.trans (off_zero _)
  have hs' := hh.same' h
  have hwp := hp h
  have hn := c.hN
  have hc := c.h8
  have htotal := tail_bound h
  have hpo : (pA m).toNat + stateBytes ≤ 2 ^ 64 := hwp.2.1
  have hpa : (alphaA m w).toNat = (pA m).toNat + tailOff w := by
    apply toNat_off
    have hlim : tailOff w ≤ 32 + 24 * 30 := by
      have hl : w.alphas.size + count m ≤ 30 := h.2.2.2.2.1
      unfold tailOff
      omega
    unfold stateBytes at hpo
    omega
  have hlo : (pA m).toNat ≤ (alphaA m w).toNat := by omega
  have hhi : (alphaA m w).toNat + 24 * count m ≤ (pA m).toNat + stateBytes := by omega
  have subApart {b : BitVec 64} {l : Nat} (h : Apart (pA m) stateBytes b l) :
      Apart (alphaA m w) (24 * count m) b l := NativeRustcVm.Apart.mono h hlo hhi le_rfl le_rfl
  have ha : Apart (alphaA m w) (24 * count m) (stackBelow d sumcheckPlainStack)
      (sumcheckPlainStack + 8) := subApart (Transcript.apart_callee hwp.2.2.2.2.1 hs hn hN)
  have hlocal := c.localOk hh.frame.kept hs hN (ob := 32) (l := 32) (by native_decide) (by native_decide)
  have hclaim := c.localOk hh.frame.kept hs hN (ob := 8) (l := 24) (by native_decide) (by native_decide)
  have apartLocal (o sz : Nat) (hb : o + sz ≤ 96) :
      Apart (off (fb m) o) sz (alphaA m w) (24 * count m) := by
    apply NativeRustcVm.Apart.symm
    apply subApart
    have hf := Transcript.apart_frame hwp.2.2.2.2.1 hn hF
    change Apart (pA m) stateBytes (fb m) (96 + 8) at hf
    have hfnw : (fb m).toNat + (96 + 8) ≤ 2 ^ 64 := c.fnw
    apply NativeRustcVm.Apart.mono_right hf <;> rw [toNat_off (by omega)] <;> omega
  have localApart : Apart (claimA m) 24 (outA m) 32 := by
    change (off (fb m) 8).toNat + 24 ≤ (off (fb m) 32).toNat ∨ _
    have hfnw : (fb m).toNat + (96 + 8) ≤ 2 ^ 64 := c.fnw
    rw [toNat_off (by omega), toNat_off (by omega)]
    exact .inl (by omega)
  unfold SumcheckPlainPre SumcheckOk SumcheckClaimOk
  rw [hh.rsi, hh.rdi, hh.r8, hh.rcx, hh.r9, hh.rdx]
  refine ⟨⟨c.stackOk hh.frame.kept hs hN, c.rcAt hs' hs hN, init_transcript h hh,
    c.tstateOk hs hN, by native_decide, by native_decide, hlocal, ?_, apartLocal 32 32 (by native_decide), ?_⟩,
    ⟨hh.claim, hclaim, localApart, apartLocal 8 24 (by native_decide)⟩⟩
  · refine ⟨?_, NativeRustcVm.NoWrap.sub hwp.2.1 htotal, subApart hwp.2.2.1,
      subApart hwp.2.2.2.1, ha, subApart hwp.2.2.2.2.2⟩
    intro i hi
    change i < 24 * count m at hi
    apply hh.frame.kept
    change (m.dmem.get? (off (off (pA m) (tailOff w)) i)).isSome
    rw [off_off]
    exact hwp.1 _ (by omega)
  · have hstack : stackBelow d sumcheckPlainStack = stackBelow m foldRoundsStack :=
      Transcript.stackBelow_callee hs (by exact hn)
    apply NativeRustcVmX64.GotAt.callee (hg h) (got_keep h hs') (by rw [hstack])
    · rw [hstack]
      have := hN
      omega
    · intro ar har
      simp only [List.mem_cons, List.not_mem_nil, or_false] at har
      rcases har with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(tA m, tstateBytes), by simp, le_rfl, le_rfl⟩
      · exact ⟨(a.addr, a.size), by simp, le_rfl, le_rfl⟩
      · obtain ⟨r, hr, h1, h2⟩ := c.got_local (ob := 32) (n := 32) (by native_decide)
        exact ⟨r, by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl <;> simp [rc_mem_rodata], h1, h2⟩
      · exact ⟨(pA m, stateBytes), by simp, hlo, hhi⟩
      · obtain ⟨r, hr, h1, h2⟩ := c.got_local (ob := 8) (n := 24) (by native_decide)
        exact ⟨r, by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl <;> simp [rc_mem_rodata], h1, h2⟩
      · exact ⟨(rcAddr, 192), List.mem_cons_of_mem _ (List.mem_append_right _ rc_mem_rodata), le_rfl, le_rfl⟩

end

end NativeRustcVmX64.Whir.FoldRounds
