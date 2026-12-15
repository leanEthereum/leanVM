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
  have hwf := frame_wf (m0 := m0) (d := m0) (F := 240) (rest := []) (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b0Offset + b0.length)).toBitVec)
    ⟨frame_mapped hS N_ge, frame_noWrap hS N_ge⟩ (by simp) (List.pairwise_singleton _ _)
  have hm0 : Match (frameEnv m0 m0 240 [] (fun _ ↦ 0) (Host.addrOf (k + b0Offset + b0.length)).toBitVec)
      entryS m0 :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨off_frame_F.symm.trans (eval_ptr0 240).symm, trivial⟩ trivial trivial trivial
  obtain ⟨hpro, h0, hregs, hslot⟩ := after_eq run_b0 ▸ ok_b0
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) run_b0 hwf (fun _ _ ↦ rfl) hm0
    fun st1 hm hpc1 ↦ ?_
  have fr1 : St m0 0 st1.data := Fr.of_prologue hS N_ge hwf hm hpro slots_le slots_cs h0
  have hs : NativeRustcVm.SameOutside m0.dmem st1.data.dmem
      (NativeRustcVm.InRange (stackBelow m0 240) 240) :=
    fun _ hq ↦ hm.get?_mem0 hwf fun hw ↦ hq (written_fb hS N_ge (fun w hw ↦ ⟨h0 w hw,
      belowRet_spec (belowRet_of_pro hpro) w hw (h0 w hw)⟩) hw)
  have hts := tstate_keep h p.2.2.2.1 (hm.kept hwf) hs fun _ hq ↦ .inl (frame_in h hq)
  have edi : reg st1.data .rdi = off (stackBelow m0 240) 144 :=
    (hm.regs _ _ (hregs (.rdi, .ptr 0 144) (by simp))).trans (eval_ptr0 144)
  have esi : reg st1.data .rsi = reg m0 .rdi := hm.regs _ _ (hregs (.rsi, .reg .rdi) (by simp))
  have hspill := wordAt_write hm (r := 0) (o := 16) rfl (by omega) hslot
  have hev : WordAt st1.data.dmem (off (stackBelow m0 240) 16) (UInt64.ofBitVec (reg m0 .rcx)) := hspill
  have hle : 240 + squeezeStack ≤ N := by decide
  have hat : At m0 240 st1.data := at_call h fr1 (o := 0) (by decide)
  have ho := local_out h hat hle (o := 144) (n := 24) (by decide) (by decide)
  have hpre : SqueezePre s.sponge st1.data := by
    have ht := c.tstateOk hat hle
    have hn : spongeBytes ≤ tstateBytes := by decide
    unfold SqueezePre
    rw [esi, edi]
    refine ⟨c.stackOk hat hle, c.rcAt hat hle, ⟨fun i hi ↦ hts.footprint.1.1 i (lt_of_lt_of_le hi hn),
      hts.footprint.1.2.mono hn, ?_, ?_⟩, hts.sponge, ho.1, ho.2.1, ?_, ho.2.2.2.2.2,
      ho.2.2.2.2.1, ?_⟩
    · exact Apart.symm' (Apart.sub (Apart.symm' ht.1) (Nat.le_refl _) (by omega))
    · exact Apart.symm' (Apart.sub (Apart.symm' ht.2.2) (Nat.le_refl _) (by omega))
    · exact Apart.sub ho.2.2.1 (Nat.le_refl _) (by omega)
    · refine got_call h fr1 (o := 0) (by decide) hle (by decide) ?_
      intro l hl b hb
      have hl' : l ∈ (["memcpy", "memset"] : List Label) := List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hl))
      have hg := ((got h).1 l hl').2.2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact Apart.sub (hg (reg m0 .rdi, tstateBytes) (by simp)) (Nat.le_refl _) (by simpa using hn)
      · exact got_apart_frame (got h) hS hl' (ob := 144) (len := 24) N_ge (by decide)
      · exact hg _ (by simp)
  let X := fun q ↦ NativeRustcVm.InRange (off (stackBelow m0 240) 144) 24 q ∨
    NativeRustcVm.InRange (reg m0 .rdi) spongeBytes q
  refine Fr.call hS N_ge (c := 0) (lo := 144) (len := 24) (by decide) hle
    (fun p hp ↦ let hs := call_slots p hp; ⟨hs.1, by omega, hs.2.2⟩) (by decide)
    (fun _ ↦ outs_not_frame h) (X := X) (fun _ hq ↦ hq.elim .inr
      (fun hq ↦ .inl (.inl (inRange_mono hq (by decide))))) (hsq s.sponge) fr1 hpc1 hpre
    (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ hq' ↦ by
      rw [edi, esi] at hq'; exact hq'.elim (fun hq ↦ .inr (.inl hq))
        fun hq ↦ hq.elim (fun hq ↦ .inr (.inr hq)) .inl, hq.2.2.2⟩)
    fun m2 fr2 hq hs2 hcs2 ↦ ?_
  obtain ⟨hxi, hsp, -, hsv⟩ := hq
  rw [edi] at hxi
  rw [esi] at hsp
  have hcal : ∀ q, NativeRustcVm.InRange (stackBelow st1.data squeezeStack) squeezeStack q ∨
      NativeRustcVm.InRange (off (stackBelow m0 240) 144) 24 q →
      ¬NativeRustcVm.InRange (reg m0 .rdi) tstateBytes q ∧
      ¬NativeRustcVm.InRange a.addr a.size q := fun _ hq ↦ c.stack_not_t (hq.elim
        (fun hq ↦ (c.inRange_callee hat hle hq).1)
        (fun hq ↦ frame_in h (inRange_of_off (c.noWrap_frame.mono (by decide : 240 ≤ 248))
          (o := 144) (l := 24) (by decide) hq)))
  have hts2 : TStateAt m2.dmem (reg m0 .rdi) a { s with sponge := s.sponge.squeeze.2 } := by
    refine hts.with_sponge hsv.2 hcal (fun q hq ↦ hs2 q fun hq' ↦ ?_) hsp
    rcases hq' with hs | hx | ht
    · exact hq (.inr (.inl hs))
    · exact hq (.inr (.inr hx))
    · obtain ⟨j, hj, hw, he⟩ := touch_of_inRange (o := 0) (n := spongeBytes) hts.footprint.1.2
        (show 0 + spongeBytes ≤ tstateBytes by decide) (by rwa [off_zero])
      exact hq (.inl ⟨j, hj, hw.2, he⟩)
  have hv := local_out h hat hle (o := 16) (n := 8) (by decide) (by decide)
  have hev2 := NativeRustcVmX64.Arrays.wordAt_congr hev
    (local_keep h hat hle hs2 (o := 16) (n := 8) (by decide) (by decide) fun q hq hvq ↦ by
      rcases hq with hxi | ht
      · exact NativeRustcVm.Apart.not_inRange (local_apart h (by decide) (by decide) (by decide)) ho.2.1 hv.2.1 hxi hvq
      · exact NativeRustcVm.Apart.not_inRange (Apart.symm' hv.2.2.1) hts.footprint.1.2 hv.2.1
          (inRange_mono ht (by decide)) hvq)
  refine mid1 hp hpow hdot hsum h (st := ⟨m2, _⟩) rfl fr2 ?_ ?_ ?_ ?_ hev2 hxi hts2
  · exact (hcs2 .r12 rfl).trans (hm.regs _ _ (hregs (.r12, .reg .rdi) (by simp)))
  · exact (hcs2 .r15 rfl).trans (hm.regs _ _ (hregs (.r15, .reg .rsi) (by simp)))
  · exact (hcs2 .rbx rfl).trans (hm.regs _ _ (hregs (.rbx, .reg .rdx) (by simp)))
  · exact (hcs2 .rbp rfl).trans ((hm.regs _ _ (hregs (.rbp, .ptr 0 144) (by simp))).trans (eval_ptr0 144))

end
end NativeRustcVmX64.Tables.TablePhase
