module

public import NativeRustcVmX64.Tables.TablePhase.Mid
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWSqueeze.Names

/-! # `table_phase` on x86-64 -/

namespace NativeRustcVmX64.Tables.TablePhase

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Tables NativeRustcVmX64.Vm.TablePhase
open NativeRustcVmX64.Bus.Gkr (Fr written_fb)
open NativeRustcVm (EWAt WordAt InRange)

public section

variable [Host] {k : Nat}

/-- `table_phase` samples the challenge, computes the powers and target, and returns the
result of `table_sumcheck`. -/
theorem tablePhase_spec (hp : Placed code k)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hpow : Spec (Labels.label NativeRustcVmX64.Vm.Powers.entryLabel) PowersPre PowersPost)
    (hdot : Spec (Labels.label NativeRustcVmX64.Vm.Dot.entryLabel) DotPre DotPost)
    (hsum : ∀ a s heights bus, Spec (Labels.label NativeRustcVmX64.Vm.TableSumcheck.entryLabel)
      (TableSumcheckPre a s heights bus) (TableSumcheckPost a s heights bus))
    {a : NativeRustcVm.Region} {s : TState} {L : LayoutW} {bus : BusResultW} :
    Spec (Labels.label NativeRustcVmX64.Vm.TablePhase.entryLabel) (TablePhasePre a s L bus) (TablePhasePost a s L bus) := by
  intro m0 h
  rw [show Labels.label NativeRustcVmX64.Vm.TablePhase.entryLabel = Host.addrOf (k + b0Offset) from
    hp.label NativeRustcVmX64.Vm.TablePhase.entry_at]
  have p := pre_parts h
  have hS := p.1
  have c := ctx h N_ge
  have hwf := frame_wf (m0 := m0) (d := m0) (F := 176) (rest := []) (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b0Offset + b0.length)).toBitVec)
    ⟨frame_mapped hS N_ge, frame_noWrap hS N_ge⟩ (by simp) (List.pairwise_singleton _ _)
  have hm0 : Match (frameEnv m0 m0 176 [] (fun _ ↦ 0) (Host.addrOf (k + b0Offset + b0.length)).toBitVec)
      entryS m0 :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨off_frame_F.symm.trans (eval_ptr0 176).symm, trivial⟩ trivial trivial trivial
  obtain ⟨hpro, h0, hregs⟩ := after_eq run_b0 ▸ ok_b0
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) run_b0 hwf (fun _ _ ↦ rfl) hm0
    fun st1 hm hpc1 ↦ ?_
  have fr1 : St m0 0 st1.data := Fr.of_prologue hS N_ge hwf hm hpro slots_le slots_cs h0
  have hs : NativeRustcVm.SameOutside m0.dmem st1.data.dmem
      (NativeRustcVm.InRange (stackBelow m0 176) 176) :=
    fun _ hq ↦ hm.get?_mem0 hwf fun hw ↦ hq (written_fb hS N_ge (fun w hw ↦ ⟨h0 w hw,
      belowRet_spec (belowRet_of_pro hpro) w hw (h0 w hw)⟩) hw)
  have hts := tstate_keep h p.2.2.2.1 (hm.kept hwf) hs fun _ hq ↦ .inl (frame_in h hq)
  have edi : reg st1.data .rdi = off (stackBelow m0 176) 80 :=
    (hm.regs _ _ (hregs (.rdi, .ptr 0 80) (by simp))).trans (eval_ptr0 80)
  have esi : reg st1.data .rsi = reg m0 .rdi := hm.regs _ _ (hregs (.rsi, .reg .rdi) (by simp))
  have hle : 176 + squeezeStack ≤ N := by native_decide
  have hat : At m0 176 st1.data := at_call h fr1 (o := 0) (by native_decide)
  have ho := local_out h hat hle (o := 80) (n := 24) (by native_decide) (by native_decide)
  have hpre : SqueezePre s.sponge st1.data := by
    have ht := c.tstateOk hat hle
    have hn : spongeBytes ≤ tstateBytes := by native_decide
    unfold SqueezePre
    rw [esi, edi]
    refine ⟨c.stackOk hat hle, c.rcAt hat hle, ⟨fun i hi ↦ hts.footprint.1.1 i (lt_of_lt_of_le hi hn),
      hts.footprint.1.2.mono hn, ?_, ?_⟩, hts.sponge, ho.1, ho.2.1, ?_, ho.2.2.2.2.2,
      ho.2.2.2.2.1, ?_⟩
    · exact Apart.symm' (Apart.sub (Apart.symm' ht.1) (Nat.le_refl _) (by omega))
    · exact Apart.symm' (Apart.sub (Apart.symm' ht.2.2) (Nat.le_refl _) (by omega))
    · exact Apart.sub ho.2.2.1 (Nat.le_refl _) (by omega)
    · refine got_call h fr1 (o := 0) (by native_decide) hle (by native_decide) ?_
      intro l hl b hb
      have hl' : l ∈ (["memcpy", "memset"] : List Label) := List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hl))
      have hg := ((got h).1 l hl').2.2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact Apart.sub (hg (reg m0 .rdi, tstateBytes) (by simp)) (Nat.le_refl _) (by simpa using hn)
      · exact got_apart_frame (got h) hS hl' (ob := 80) (len := 24) N_ge (by native_decide)
      · exact hg _ (by simp)
  let X := fun q ↦ NativeRustcVm.InRange (off (stackBelow m0 176) 80) 24 q ∨
    NativeRustcVm.InRange (reg m0 .rdi) spongeBytes q
  refine Fr.call hS N_ge (c := 0) (lo := 80) (len := 24) (by native_decide) hle
    (fun p hp ↦ let hs := call_slots p hp; ⟨hs.1, by omega, hs.2.2⟩) (by native_decide)
    (fun _ ↦ outs_not_frame h) (X := X) (fun _ hq ↦ hq.elim .inr
      (fun hq ↦ .inl (.inl (inRange_mono hq (by native_decide))))) (hsq s.sponge) fr1 hpc1 hpre
    (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ hq' ↦ by
      rw [edi, esi] at hq'; exact hq'.elim (fun hq ↦ .inr (.inl hq))
        fun hq ↦ hq.elim (fun hq ↦ .inr (.inr hq)) .inl, hq.2.2.2⟩)
    fun m2 fr2 hq hs2 hcs2 ↦ ?_
  obtain ⟨hxi, hsp, -, hsv⟩ := hq
  rw [edi] at hxi
  rw [esi] at hsp
  have hcal : ∀ q, NativeRustcVm.InRange (stackBelow st1.data squeezeStack) squeezeStack q ∨
      NativeRustcVm.InRange (off (stackBelow m0 176) 80) 24 q →
      ¬NativeRustcVm.InRange (reg m0 .rdi) tstateBytes q ∧
      ¬NativeRustcVm.InRange a.addr a.size q := fun _ hq ↦ c.stack_not_t (hq.elim
        (fun hq ↦ (c.inRange_callee hat hle hq).1)
        (fun hq ↦ frame_in h (inRange_of_off (c.noWrap_frame.mono (by decide : 176 ≤ 184))
          (o := 80) (l := 24) (by native_decide) hq)))
  have hts2 : TStateAt m2.dmem (reg m0 .rdi) a { s with sponge := s.sponge.squeeze.2 } := by
    refine hts.with_sponge hsv.2 hcal (fun q hq ↦ hs2 q fun hq' ↦ ?_) hsp
    rcases hq' with hs | hx | ht
    · exact hq (.inr (.inl hs))
    · exact hq (.inr (.inr hx))
    · obtain ⟨j, hj, hw, he⟩ := touch_of_inRange (o := 0) (n := spongeBytes) hts.footprint.1.2
        (show 0 + spongeBytes ≤ tstateBytes by native_decide) (by rwa [off_zero])
      exact hq (.inl ⟨j, hj, hw.2, he⟩)
  refine mid1 hp hpow hdot hsum h (st := ⟨m2, _⟩) rfl fr2 ?_ ?_ ?_ ?_ ?_ hxi hts2
  · exact (hcs2 .r12 rfl).trans (hm.regs _ _ (hregs (.r12, .reg .rdi) (by simp)))
  · exact (hcs2 .r15 rfl).trans (hm.regs _ _ (hregs (.r15, .reg .rsi) (by simp)))
  · exact (hcs2 .r14 rfl).trans (hm.regs _ _ (hregs (.r14, .reg .rdx) (by simp)))
  · exact (hcs2 .rbx rfl).trans (hm.regs _ _ (hregs (.rbx, .reg .rcx) (by simp)))
  · exact (hcs2 .r13 rfl).trans ((hm.regs _ _ (hregs (.r13, .ptr 0 80) (by simp))).trans (eval_ptr0 80))

end
end NativeRustcVmX64.Tables.TablePhase
