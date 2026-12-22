module

public import NativeRustcVmX64.Whir.GlueLevel.Exec
public import NativeRustcVmX64.Whir.MathFrame
public import NativeRustcVm.Arrays.ReadLemmas
public import NativeRustcVmX64.Transcript.Arith

namespace NativeRustcVmX64.Whir.Levels

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVm.Transcript NativeRustcVmX64.Transcript

public section

set_option linter.concreteInstances false in
/-- Byte equality outside the writes of the symbolic block. -/
theorem block_same [Kraken.Labels] {env : Env} {T : SState} {d : MachineData}
    (wf : env.WF) (hm : Match env T d) (R : BitVec 64 → Prop)
    (writes : ∀ w ∈ T.mem, ∀ b sz j, env.regions[w.r]? = some (b, sz) →
      w.off ≤ j → j < w.off + w.n → R (off b j)) : SameOutside env.mem0 d.dmem R := by
  intro q hq
  refine hm.get?_mem0 wf fun hw ↦ ?_
  obtain ⟨w, hw', b, sz, hb, j, lo, hi, rfl⟩ := written_off wf hw
  exact hq (writes w hw' b sz j hb lo hi)

/-- Any subregion of the caller's mapped frame above the callee's return word. -/
theorem in_frame {m0 mc : MachineData} {S F N o n : Nat} (hs : StackOk m0 S)
    (hk : Kept m0.dmem mc.dmem) (hsp : rspOf mc = stackBelow m0 F)
    (hle : F + N ≤ S) (ho : 8 ≤ o) (hot : o < F + 8) (hn : o + n ≤ F + 8) :
    WhirIn mc (off (stackBelow m0 F) o) n N := by
  have hw := frame_mapped hs (show F ≤ S by omega)
  have hb := stackBelow_toNat (m := m0) (n := F) (show F ≤ (rspOf m0).toNat by have := hs.1; omega)
  have hcb := stackBelow_toNat (m := m0) (n := F + N)
    (show F + N ≤ (rspOf m0).toNat by have := hs.1; omega)
  have htop := hs.2.1
  have hno : NativeRustcVm.NoWrap (stackBelow m0 F) (F + 8) := by
    unfold NativeRustcVm.NoWrap; rw [hb]; have := hs.1; omega
  refine ⟨⟨fun i hi ↦ hk _ ?_, hno.sub hn⟩, ?_⟩
  · rw [off_add]; exact hw _ (by omega)
  · unfold OffStack Apart
    rw [stackBelow_callee hsp (by have := hs.1; omega), hcb,
      toNat_off (by unfold NativeRustcVm.NoWrap at hno; omega), hb]
    have := hs.1
    omega

/-- The caller's low frame after a call, kept above its return address wherever
no output is written. -/
theorem after_call {m0 mc d : MachineData} {F N : Nat} {ss : Slots}
    (hf : Transcript.Frame m0 F ss 0 mc) (hs : StackOk m0 (F + N)) (hF : 8 ≤ F)
    (slots_ge : ∀ p ∈ ss, 8 ≤ p.1 ∧ p.1 + 8 ≤ F)
    {R : BitVec 64 → Prop} (hu : ∀ j, 8 ≤ j → j < F + 8 →
      (j ≥ F ∨ ∃ p ∈ ss, p.1 ≤ j ∧ j < p.1 + 8) → ¬ R (off (stackBelow m0 F) j))
    (sv : Saved mc d) (hsp : rspOf d = rspOf mc + 8#64)
    (same : SameOutside mc.dmem d.dmem (fun q ↦ R q ∨ InRange (stackBelow mc N) N q)) :
    Transcript.Frame m0 F ss 8 d := by
  have hbase : rspOf mc = stackBelow m0 F := by simpa [off] using hf.sp
  have hget : ∀ j, 8 ≤ j → j < F + 8 →
      (j ≥ F ∨ ∃ p ∈ ss, p.1 ≤ j ∧ j < p.1 + 8) →
      d.dmem.get? (off (stackBelow m0 F) j) = mc.dmem.get? (off (stackBelow m0 F) j) := by
    intro j h8 hj hp
    exact same _ fun h ↦ h.elim (hu j h8 hj hp) (Whir.not_inRange_callee hs hbase le_rfl hj)
  refine ⟨by rw [hsp, hbase], fun p hp ↦ ?_, fun j hj ↦ ?_,
    kept_trans hf.kept sv.2, fun r hr hn ↦ (sv.1 r hr).trans (hf.regs r hr hn)⟩
  · refine bytesAt_congr (hf.slot p hp) fun i hi ↦ ?_
    rw [off_add]
    have hp' := slots_ge p hp
    rw [NativeRustcVm.length_wordBytes] at hi
    exact hget _ (by omega) (by omega) (Or.inr ⟨p, hp, by omega, by omega⟩)
  · exact (hget _ (by omega) (by omega) (Or.inl (by omega))).trans (hf.ret j hj)

end
end NativeRustcVmX64.Whir.Levels
