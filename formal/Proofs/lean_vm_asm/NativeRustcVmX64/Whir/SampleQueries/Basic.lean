module

public import NativeRustcVmX64.Whir.SampleQueries.InnerB
public import NativeRustcVm.Whir.Per

namespace NativeRustcVmX64.Whir.SampleQueries

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Whir NativeRustcVmX64.Vm.SampleQueries
open NativeRustcVmX64.Transcript (Frame frameEnv MidOk)
open NativeRustcVm (BufWordsAt WordAt EWAt)

@[expose] public section

abbrev transcript (m : MachineData) := reg m .rdi
abbrev depth (m : MachineData) := (reg m .rsi).toNat
abbrev count (m : MachineData) := (reg m .rdx).toNat
abbrev per (m : MachineData) := 192 / depth m
abbrev nOf (m : MachineData) (r : Nat) := min (per m) r
abbrev loc (m : MachineData) (o : Nat) := off (samplerFrame m) o
abbrev u (n : Nat) := BitVec.ofNat 64 n

/-- The caller's output and transcript, the only mutable areas outside the stack. -/
def outs (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (output m) queryBufBytes q ∨ InRange (transcript m) tstateBytes q

abbrev Body (m d : MachineData) := WFr m 144 sampleQueriesStack slots (outs m) d

def ModelAt (m : MachineData) (s0 : TState) (j r : Nat) (s : TState) (qs : List UInt64) : Prop :=
  auxP (depth m) (count m) (count m) s0 =
    (qs.toArray ++ (auxP (depth m) (count m - j) r s).1, (auxP (depth m) (count m - j) r s).2)

structure Static (m d : MachineData) : Prop where
  out : reg d .rbx = output m
  dep : reg d .r15 = reg m .rsi
  regPer : reg d .rbp = u (per m)
  fuel : reg d .r12 = u (count m)
  ts : reg d .r13 = transcript m
  locPer : WordAt d.dmem (loc m 32) (per m).toUInt64
  locT : WordAt d.dmem (loc m 40) (UInt64.ofBitVec (transcript m))
  locFuel : WordAt d.dmem (loc m 48) (count m).toUInt64

structure Outer (m : MachineData) (a : NativeRustcVm.Region) (s0 : TState) (j r : Nat)
    (s : TState) (qs : List UInt64) (d : MachineData) : Prop where
  body : Body m d
  static : Static m d
  idx : reg d .rax = u j
  rem : reg d .rcx = u r
  len : reg d .r14 = u qs.length
  fuel : j ≤ count m
  total : qs.length + r = count m
  ts : TStateAt d.dmem (transcript m) a s
  buf : BufWordsAt d.dmem (output m) queryCap qs
  model : ModelAt m s0 j r s qs

structure Challenge (m : MachineData) (a : NativeRustcVm.Region) (j r : Nat) (s : TState)
    (d : MachineData) : Prop where
  body : Body m d
  out : reg d .rbx = output m
  dep : reg d .r15 = reg m .rsi
  ts : TStateAt d.dmem (transcript m) a (sq s).2
  x : EWAt d.dmem (challengeSlot m) (sq s).1
  locJ : WordAt d.dmem (loc m 16) j.toUInt64
  locRem : WordAt d.dmem (loc m 24) r.toUInt64
  locPer : WordAt d.dmem (loc m 32) (per m).toUInt64
  locT : WordAt d.dmem (loc m 40) (UInt64.ofBitVec (transcript m))
  locFuel : WordAt d.dmem (loc m 48) (count m).toUInt64

structure Inner (m : MachineData) (a : NativeRustcVm.Region) (j r : Nat) (s : TState)
    (qs : List UInt64) (i : Nat) (d : MachineData) : Prop where
  ch : Challenge m a j r s d
  locN : WordAt d.dmem (loc m 56) (nOf m r).toUInt64
  locBytes : WordAt d.dmem (loc m 64) (8 * nOf m r).toUInt64
  negative : reg d .r13 = 0#64 - u (8 * i)
  limit : reg d .r12 = u (8 * qs.length) - u (8 * queryCap)
  shift : reg d .rbp = u (i * depth m)
  index : reg d .r14 = u (qs.length + i + 1)
  buf : BufWordsAt d.dmem (output m) queryCap
    (qs ++ (chunk (depth m) (sq s).1 (nOf m r)).toList.take i)

abbrev Post (a : NativeRustcVm.Region) (s : TState) (m : MachineData) (st : MachineState) :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ SampleQueriesPost a s m st.data

end

public section

variable [Labels] {a : NativeRustcVm.Region} {s : TState} {m d d' : MachineData}

omit [Labels] in
theorem hF : 144 ≤ sampleQueriesStack := Nat.le_add_right _ _
omit [Labels] in
theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 144 := by native_decide

theorem stack (h : SampleQueriesPre a s m) : StackOk m sampleQueriesStack := h.1.1

theorem outOk (h : SampleQueriesPre a s m) :
    OutOk m (transcript m) a (output m) queryBufBytes sampleQueriesStack := h.2.2.2.1.1

theorem count_le (h : SampleQueriesPre a s m) : count m ≤ queryCap := h.2.2.1

/-- Sampler writes cannot touch the constants, its input tape, or the GOT. -/
theorem context (h : SampleQueriesPre a s m) :
    TCtx m 144 sampleQueriesStack (transcript m) a (outs m) := by
  have rc : RcAt m sampleQueriesStack := h.1.2.1
  have ts : TStateOk m (transcript m) a sampleQueriesStack := h.1.2.2.2.1
  have fp := h.2.1.footprint
  have ho := outOk h
  have hn := Transcript.frame_noWrap (stack h) hF
  have hg := h.2.2.2.2
  refine ⟨stack h, rc, ts, fp, hF, fun _ ↦ Or.inr, ?_, ?_, ?_, ?_, ?_⟩
  · rintro q (hq | hq) hr
    · exact NativeRustcVm.Apart.not_inRange ho.2.2.2.2.2 ho.2.1 rc.2.1 hq hr
    · exact NativeRustcVm.Apart.not_inRange ts.2.2 fp.1.2 rc.2.1 hq hr
  · rintro q (hq | hq) hr
    · exact NativeRustcVm.Apart.not_inRange ho.2.2.2.1 ho.2.1 fp.2.1.2 hq hr
    · exact NativeRustcVm.Apart.not_inRange fp.2.2 fp.1.2 fp.2.1.2 hq hr
  · rintro q (hq | hq) hr
    · exact NativeRustcVm.Apart.not_inRange
        (Transcript.apart_frame ho.2.2.2.2.1 (stack h).1 hF) ho.2.1 hn hq hr
    · exact NativeRustcVm.Apart.not_inRange
        (Transcript.apart_frame ts.1 (stack h).1 hF) fp.1.2 hn hq hr
  · apply hg.areas
    intro ar har
    simp only [List.mem_cons, List.not_mem_nil, or_false] at har
    rcases har with rfl | rfl | rfl
    · simp
    · simp
    · exact List.mem_append_right _ rc_mem_rodata
  · intro st hs i hi
    have hgot := hg.areas (areas' := [(output m, queryBufBytes), (transcript m, tstateBytes)]) (by
      intro ar ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simp)
    refine GotAt.unchanged_vm hgot (stack h) ?_ ?_ "memcpy" (by simp) i hi
    · intro ar ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ho.2.1
      · exact fp.1.2
    · intro q hq
      apply hs q
      rintro ((hr | hr) | hr)
      · exact hq (.inr ⟨(output m, queryBufBytes), by simp, hr⟩)
      · exact hq (.inr ⟨(transcript m, tstateBytes), by simp, hr⟩)
      · exact hq (.inl hr)

/-- A frame-only block leaves the transcript and query buffer unchanged. -/
theorem buf_frame (h : SampleQueriesPre a s m) {qs : List UInt64} {L : Nat} (hL : L ≤ 152)
    (hs : SameOutside d.dmem d'.dmem (InRange (samplerFrame m) L))
    (hb : BufWordsAt d.dmem (output m) queryCap qs) : BufWordsAt d'.dmem (output m) queryCap qs := by
  have hn : (output m).toNat + queryBufBytes ≤ 2 ^ 64 := (outOk h).2.1
  have hlen : qs.length ≤ queryCap := hb.1
  refine ⟨hlen, NativeRustcVm.BytesAt.of_sameOutside hb.2.1 hs fun i hi hq ↦ ?_,
    NativeRustcVm.BytesAt.of_sameOutside hb.2.2 hs fun i hi hq ↦ ?_⟩
  · have hi' : i < 8 := hi
    exact (context h).ofr _ (.inl (inRange_off_self (by unfold queryBufBytes; omega) (by omega)))
      (Transcript.inRange_mono hq hL)
  · rw [NativeRustcVm.length_wordsBytes] at hi
    rw [show output m + 8#64 + BitVec.ofNat 64 i = off (output m) (8 + i) from off_off _ _ _] at hq
    exact (context h).ofr _ (.inl (inRange_off_self (by unfold queryBufBytes; omega) (by omega)))
      (Transcript.inRange_mono hq hL)

omit [Labels] in
/-- A saved local below offset 96 survives disjoint writes in the frame and the calls. -/
theorem local_keep {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    {o : Nat} {v : UInt64} (hv : WordAt d.dmem (loc m o) v)
    (hR : ∀ i < 8, ¬ R (loc m (o + i))) : WordAt d'.dmem (loc m o) v := by
  exact NativeRustcVm.BytesAt.of_sameOutside hv hs fun i hi hq ↦ hR i hi
    (by simpa only [loc, off_off] using hq)

/-- The prover-visible squeeze slot survives a call return-address push. -/
theorem challenge_keep (h : SampleQueriesPre a s m) {x : EW}
    (hs : SameOutside d.dmem d'.dmem (InRange (samplerFrame m) 8))
    (hx : EWAt d.dmem (challengeSlot m) x) : EWAt d'.dmem (challengeSlot m) x := by
  apply NativeRustcVm.BytesAt.of_sameOutside hx hs
  intro i hi hq
  rw [NativeRustcVm.length_ewBytes] at hi
  have hn : (samplerFrame m).toNat + 152 ≤ 2 ^ 64 := (context h).fnw
  rw [show challengeSlot m + BitVec.ofNat 64 i = loc m (72 + i) from off_off _ _ _,
    Sym.inRange_iff (by omega), toNat_off (by omega)] at hq
  omega

theorem low_miss (h : SampleQueriesPre a s m) {o i L : Nat} (hL : L ≤ o)
    (ho : o + 8 ≤ 152) (hi : i < 8) : ¬ InRange (samplerFrame m) L (loc m (o + i)) := by
  intro hq
  have hn : (samplerFrame m).toNat + 152 ≤ 2 ^ 64 := (context h).fnw
  rw [Sym.inRange_iff (by omega), toNat_off (by omega)] at hq
  omega

theorem Challenge.frame (h : SampleQueriesPre a s m) {s' : TState} {j r L : Nat}
    (hf : Body m d') (hL : L ≤ 16) (hs : SameOutside d.dmem d'.dmem (InRange (samplerFrame m) L))
    (hk : Kept d.dmem d'.dmem) (hb : reg d' .rbx = reg d .rbx) (hd : reg d' .r15 = reg d .r15)
    (hc : Challenge m a j r s' d) : Challenge m a j r s' d' := by
  have hn : (samplerFrame m).toNat + 152 ≤ 2 ^ 64 := (context h).fnw
  refine ⟨hf, hb.trans hc.out, hd.trans hc.dep, (context h).ts_frame hk (by omega) hs hc.ts, ?_,
    local_keep hs hc.locJ (fun _ hi ↦ low_miss h hL (by native_decide) hi),
    local_keep hs hc.locRem (fun _ hi ↦ low_miss h (by omega : L ≤ 24) (by native_decide) hi),
    local_keep hs hc.locPer (fun _ hi ↦ low_miss h (by omega : L ≤ 32) (by native_decide) hi),
    local_keep hs hc.locT (fun _ hi ↦ low_miss h (by omega : L ≤ 40) (by native_decide) hi),
    local_keep hs hc.locFuel (fun _ hi ↦ low_miss h (by omega : L ≤ 48) (by native_decide) hi)⟩
  apply NativeRustcVm.BytesAt.of_sameOutside hc.x hs
  intro i hi hq
  rw [NativeRustcVm.length_ewBytes] at hi
  rw [show challengeSlot m + BitVec.ofNat 64 i = loc m (72 + i) from off_off _ _ _,
    Sym.inRange_iff (by omega), toNat_off (by omega)] at hq
  omega

theorem Challenge.output (h : SampleQueriesPre a s m) {s' : TState} {j r : Nat}
    (hf : Body m d') (hs : SameOutside d.dmem d'.dmem (InRange (output m) queryBufBytes))
    (hk : Kept d.dmem d'.dmem) (hb : reg d' .rbx = reg d .rbx) (hd : reg d' .r15 = reg d .r15)
    (hc : Challenge m a j r s' d) : Challenge m a j r s' d' := by
  have c := context h
  have hn : (samplerFrame m).toNat + 152 ≤ 2 ^ 64 := c.fnw
  have keep : ∀ {o : Nat}, o + 8 ≤ 152 → ∀ {v}, WordAt d.dmem (loc m o) v →
      WordAt d'.dmem (loc m o) v := by
    intro o ho v hv
    apply local_keep hs hv
    intro i hi hq
    exact c.ofr _ (.inl hq) (inRange_off_self (by omega) (by omega))
  have ht := hc.ts.frame hk (fun q hq ↦ ⟨NativeRustcVm.Apart.not_inRange
    (outOk h).2.2.1 (outOk h).2.1 c.fp.1.2 hq, c.oa q (.inl hq)⟩) hs
  refine ⟨hf, hb.trans hc.out, hd.trans hc.dep, ht, ?_, keep (by native_decide) hc.locJ,
    keep (by native_decide) hc.locRem, keep (by native_decide) hc.locPer, keep (by native_decide) hc.locT,
    keep (by native_decide) hc.locFuel⟩
  apply NativeRustcVm.BytesAt.of_sameOutside hc.x hs
  intro i hi hq
  rw [NativeRustcVm.length_ewBytes] at hi
  rw [show challengeSlot m + BitVec.ofNat 64 i = loc m (72 + i) from off_off _ _ _] at hq
  exact c.ofr _ (.inl hq) (inRange_off_self (by omega) (by omega))

end

end NativeRustcVmX64.Whir.SampleQueries
