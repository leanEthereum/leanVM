module

public import NativeRustcVmArm.Whir.SampleQueries.Defs

/-! Access to the sampler's transcript and challenge storage from its frame. -/

namespace NativeRustcVmArm.Whir.SampleQueries

open NativeRustcArm NativeVm.Model NativeRustcVm.Transcript NativeRustcVmArm.Ring

public section

variable [Kraken.Labels] {a : NativeRustcVm.Region} {s : TState} {m : MachineData}

theorem pre_stack (h : SampleQueriesPre a s m) : StackOk m sampleQueriesStack := h.1.1

theorem pre_N (h : SampleQueriesPre a s m) : sampleQueriesStack ≤ m.regs.SP.toNat := h.1.1.2.1

omit [Kraken.Labels] in
theorem frame_le : 128 ≤ sampleQueriesStack := by unfold sampleQueriesStack; omega

/-- The state and output are both separated from the stack and read-only input areas. -/
theorem context (h : SampleQueriesPre a s m) : TCtx m 128 sampleQueriesStack (tA m) a (outs m) := by
  obtain ⟨⟨hs, hc, -, ht, -⟩, hts, -, ⟨ho, -⟩⟩ := h
  obtain ⟨htr, hpa, hap⟩ := hts.footprint
  have hf := (frame_ok hs frame_le).2.1
  refine ⟨hs, hc, ht, hts.footprint, frame_le, by decide, ?_, ?_, fun _ hp ↦ .inr hp, ?_⟩
  · rintro p (hp | hp)
    · exact NativeRustcVm.Apart.not_inRange ho.2.2.2.2.2 ho.2.1 hc.2.1 hp
    · exact NativeRustcVm.Apart.not_inRange ht.2.2 htr.2 hc.2.1 hp
  · rintro p (hp | hp)
    · exact NativeRustcVm.Apart.not_inRange ho.2.2.2.1 ho.2.1 hpa.2 hp
    · exact NativeRustcVm.Apart.not_inRange hap htr.2 hpa.2 hp
  · rintro p (hp | hp)
    · exact NativeRustcVm.Apart.not_inRange (apart_frame ho.2.2.2.2.1 frame_le hs.2.1) ho.2.1 hf hp
    · exact NativeRustcVm.Apart.not_inRange (apart_frame ht.1 frame_le hs.2.1) htr.2 hf hp

/-- The compiler's depth table is unchanged while the sampler runs. -/
theorem per_at (h : SampleQueriesPre a s m) {st : MachineData} (hf : SFr m st) :
    NativeRustcVm.BytesAt st.dmem (rodataAddr .perChallenge)
      NativeRustcVm.Data.Item.perChallenge.bytes := by
  have hr := h.1.2.2.1
  have ht := h.1.2.2.2.2
  have ho := h.2.2.2.2
  have no := h.2.2.2.1.2.1
  have nt := h.2.1.footprint.1.2
  have hn := hr.noWrap .perChallenge
  refine (hr.bytesAt .perChallenge).of_sameOutside hf.same fun i hi hh ↦ ?_
  rcases hh with hh | hh | hh
  · exact NativeRustcVm.Apart.not_inRange_add (hr.apart .perChallenge) hn (base_noWrap (pre_N h)) hi hh
  · exact NativeRustcVm.Apart.not_inRange_add (ho .perChallenge).symm hn no hi hh
  · exact NativeRustcVm.Apart.not_inRange_add (ht .perChallenge).symm hn nt hi hh

end

end NativeRustcVmArm.Whir.SampleQueries
