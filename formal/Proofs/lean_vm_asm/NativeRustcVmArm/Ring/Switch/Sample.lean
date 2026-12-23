module

public import Bridge.NativeRustcVmArm.Code.Vm.TStateSampleChallenges.Names
public import NativeRustcVmArm.Ring.Switch.Entry
import NativeRustcVm.Transcript.Loop

/-! The two `sample_challenges` calls fill the eight coefficients of each map. -/

namespace NativeRustcVmArm.Ring.Switch

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Ring
open NativeRustcVm.Transcript NativeRustcVmArm.Vm.RingSwitch

@[expose] public section

/-- The two sampled buffers and the state used across subsequent calls. -/
structure G2 (a : NativeRustcVm.Region) (s : TState) (f g : Array EW) (m0 m : MachineData) : Prop
    extends G1 a s m0 m where
  fs : f.size = 8
  gs : g.size = 8
  fAt : NativeRustcVm.EWsAt m.dmem (off (fb m0) fOff) f.toList
  gAt : NativeRustcVm.EWsAt m.dmem (off (fb m0) gOff) g.toList

end

public section


/-- Read the two sampled arrays directly from their buffers. -/
theorem arr_of_sample {d : Mem 64} {b : BitVec 64} {xs : Array EW}
    (h : NativeRustcVm.EWsAt d b xs.toList) (hs : xs.size = 8) :
    (NativeRustcVm.ewsOf d b 8).toArray = xs := by
  have he := NativeRustcVm.ewsOf_of_ewsAt h
  rw [Array.length_toList, hs] at he
  rw [he, Array.toArray_toList]

variable [Host] {k : Nat} {m0 : MachineData} {a : NativeRustcVm.Region} {s : TState}

private theorem sample_call (h : RingSwitchPre a s m0) {st : MachineState} {next : Int64}
    (hsc : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateSampleChallenges.entryLabel)
      (SampleChallengesPre a s) (SampleChallengesPost a s)) {s1 : TState} (hG : G1 a s1 m0 st.data)
    {o : Nat} (ho : o < 464) (hle : o + 192 ≤ 464)
    (hslots : ∀ p ∈ slots, p.1 + 8 ≤ 464 ∧ (p.1 + 8 ≤ o ∨ o + 192 ≤ p.1))
    (h0 : st.data.regs.X0 = m0.regs.X0) (h1 : st.data.regs.X1.toBitVec = off (fb m0) o)
    (h2 : st.data.regs.X2.toNat = 8)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.TStateSampleChallenges.entryLabel ∧ retOf st.data = next)
    {R : MachineState → Prop}
    (cont : ∀ m xs s2, (sampleChallenges 8).run s1 = some (xs, s2) → xs.size = 8 →
      G1 a s2 m0 m → NativeRustcVm.EWsAt m.dmem (off (fb m0) o) xs.toList →
      SameOutside st.data.dmem m.dmem (fun q ↦ InRange (off (fb m0) o) 192 q ∨
        InRange (tA m0) tstateBytes q ∨ InRange (stackBelow st.data sampleChallengesStack) sampleChallengesStack q) →
      Eventually (step1 Host.exe) R ⟨m, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hn : 464 + sampleChallengesStack ≤ ringSwitchStack := by native_decide
  have hout : OutOk st.data (tA m0) a (off (fb m0) o) 192 sampleChallengesStack :=
    ⟨(local_readable h hG.fr hle).1, (local_readable h hG.fr hle).2,
      local_apart h ho hle (t_frame h).symm, local_apart h ho hle (w_frame h).symm,
      local_offStack h hG.fr ho hn,
      local_apart h ho hle (apart_frame (hN h) frame_le h.2.1.2.2).symm⟩
  refine hG.fr.leafIn (hN h) hn hle keep_cs hslots (outs_frame h) (hsc a s1) hpc ?_
    (fun _ q ↦ ⟨?_, q.2.2⟩) fun m hf q hcs ↦ ?_
  · refine ⟨hG.fr.stackOk h.1 (by native_decide) hn, rc_of h hG.fr hn, ?_, ?_, ?_⟩
    · rw [h0]; exact hG.ts
    · rw [h0]; exact tok_of h hG.fr hn
    · rw [h0, h1, h2]; exact hout
  · apply NativeRustcVm.SameOutside.mono q.2.1
    intro p hp
    rcases hp with hp | hp | hp
    · exact .inr (.inl (by rwa [h1, h2] at hp))
    · exact .inr (.inr (.inr (by rwa [h0] at hp)))
    · exact .inl hp
  · obtain ⟨⟨xs, s2, hrun, hxs, ht⟩, hsame, -⟩ := q
    rw [h2] at hrun hsame
    rw [h0] at ht hsame
    rw [h1] at hxs hsame
    have hsz := hrun
    rw [sampleChallenges_eq] at hsz
    exact cont m xs s2 hrun (pushes_size hsz)
      ⟨hf, (hcs .X19 rfl).trans hG.x19, (hcs .X20 rfl).trans hG.x20,
        (hcs .X21 rfl).trans hG.x21, ht⟩ hxs hsame

/-- The challenges `f` and `g`, sampled in order. -/
theorem stepSample (hp : Placed code k) (h : RingSwitchPre a s m0)
    (hsc : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateSampleChallenges.entryLabel)
      (SampleChallengesPre a s) (SampleChallengesPost a s)) {m : MachineData} (hG : G1 a s m0 m)
    {R : MachineState → Prop}
    (cont : ∀ m' f g s1 s2, (sampleChallenges 8).run s = some (f, s1) →
      (sampleChallenges 8).run s1 = some (g, s2) → G2 a s2 f g m0 m' →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b4Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  have hwf := envM_wf h hG.fr
  have hm := matchM h hG.fr
  refine exec_then (hb b2_in_code (by simp [b2]) hp) run_b2 hwf hm fun st hm' hpc ↦ ?_
  have hf := framed_block hG.fr hm hm' hwf rfl rfl (by native_decide)
  have hd := hm'.dmem_eq hwf rfl
  have hg : G1 a s m0 st.data :=
    ⟨hf, (Match.reg_eq hm hm' (r := .X19) rfl rfl).trans hG.x19,
      (Match.reg_eq hm hm' (r := .X20) rfl rfl).trans hG.x20,
      (Match.reg_eq hm hm' (r := .X21) rfl rfl).trans hG.x21, by rw [hd]; exact hG.ts⟩
  have h0 : st.data.regs.X0 = m0.regs.X0 :=
    reg_of hm' (r := .X0) (v := .reg .X21) rfl (by simp [Sym.eval, hG.x21])
  have h2 := congrArg UInt64.toNat (reg_of hm' (r := .X2) (v := .lit 8) rfl rfl)
  have hnext : k + b2Offset + b2.length = k + b3Offset := by rw [Nat.add_assoc, b2_next]
  refine sample_call h hsc hg (o := fOff) (by native_decide) (by native_decide) (by native_decide) h0
    (hm'.regs .X1 (.ptr 0 8) rfl) h2 (by simpa only [PcOk, hnext] using hpc) ?_
  intro m f s1 hrf hfs hG hfat _
  have hwf := envM_wf h hG.fr
  have hm := matchM h hG.fr
  refine exec_then (hb b3_in_code (by simp [b3]) hp) run_b3 hwf hm fun st hm' hpc ↦ ?_
  have hf := framed_block hG.fr hm hm' hwf rfl rfl (by native_decide)
  have hd := hm'.dmem_eq hwf rfl
  have hg : G1 a s1 m0 st.data :=
    ⟨hf, (Match.reg_eq hm hm' (r := .X19) rfl rfl).trans hG.x19,
      (Match.reg_eq hm hm' (r := .X20) rfl rfl).trans hG.x20,
      (Match.reg_eq hm hm' (r := .X21) rfl rfl).trans hG.x21, by rw [hd]; exact hG.ts⟩
  have h0 : st.data.regs.X0 = m0.regs.X0 :=
    reg_of hm' (r := .X0) (v := .reg .X21) rfl (by simp [Sym.eval, hG.x21])
  have h2 := congrArg UInt64.toNat (reg_of hm' (r := .X2) (v := .lit 8) rfl rfl)
  have hnext : k + b3Offset + b3.length = k + b4Offset := by rw [Nat.add_assoc, b3_next]
  refine sample_call h hsc hg (o := gOff) (by native_decide) (by native_decide) (by native_decide) h0
    (hm'.regs .X1 (.ptr 0 200) rfl) h2 (by simpa only [PcOk, hnext] using hpc) ?_
  intro m' g s2 hrg hgs hG' hgat hsame
  refine cont m' f g s1 s2 hrf hrg ⟨hG', hfs, hgs, ?_, hgat⟩
  have hn : 464 + sampleChallengesStack ≤ ringSwitchStack := by native_decide
  have hsize : (f.toList.flatMap NativeRustcVm.ewBytes).length = 192 := by
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hfs]
  apply NativeRustcVm.BytesAt.of_sameOutside (show NativeRustcVm.EWsAt st.data.dmem _ _ by rw [hd]; exact hfat) hsame
  intro i hi hq
  rw [hsize] at hi
  have hf' := (local_readable h hf (o := fOff) (n := 192) (by native_decide)).2
  rcases hq with hq | hq | hq
  · exact NativeRustcVm.Apart.not_inRange_add (NativeRustcVm.apart_of_le (fbw h)
      (by decide : fOff + 192 ≤ 464) (by decide : gOff + 192 ≤ 464) (.inl (by native_decide)))
      hf' (local_readable h hf (by native_decide)).2 hi hq
  · exact NativeRustcVm.Apart.not_inRange_add (local_apart h (by native_decide) (by native_decide) (t_frame h).symm)
      hf' (t_noWrap h) hi hq
  · exact NativeRustcVm.Apart.not_inRange_add (local_offStack h hf (by native_decide) hn) hf'
      (base_noWrap (hf.stackOk h.1 (by native_decide) hn).2.1) hi hq

end

end NativeRustcVmArm.Ring.Switch
