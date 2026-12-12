module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Entry0

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm (Region)

public section

variable {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW} {m0 : MachineData}

abbrev argPairs (m0 : MachineData) := [((argsRegion m0 5).addr, 40)]

section
variable [Labels]

theorem arg_alias {env : Env} (h0 : env.base 0 = fbA m0) (h1 : env.base 1 = (argsRegion m0 5).addr)
    (i : Nat) :
    (Sym.ptr 0 ((280 + 8 * i : Nat) : Int)).eval env = env.base 1 + BitVec.ofInt 64 ((8 * i : Nat) : Int) := by
  simp only [Sym.eval, h0, h1, BitVec.ofInt_natCast, argsRegion]
  rw [show 280 + 8 * i = F + (8 + 8 * i) by simp only [F, ← Nat.add_assoc]]
  exact (frame_add F (8 + 8 * i)).trans (by rw [BitVec.ofNat_add, BitVec.add_assoc])

theorem args_wf (h : PreOk a s inst first claim iw m0) {d : MachineData} (hb : Body m0 d)
    {ret : BitVec 64} : (frameEnv m0 d F (argPairs m0) (fun _ ↦ 0) ret).WF := by
  have hn := frame_noWrap h.stack (F := F) (by decide)
  have ha := h.args.2
  have hr : (rspOf m0 + 8#64).toNat = (rspOf m0).toNat + 8 := NativeRustcVm.toNat_add_ofNat (by omega)
  refine frame_wf ⟨Mapped.keeps (frame_mapped h.stack (by decide)) hb.fr.kept, hn⟩ ?_
    (List.pairwise_pair.mpr ?_)
  · intro r hr'
    rcases List.mem_singleton.mp hr' with rfl
    change NativeRustcVm.Mapped d.dmem (rspOf m0 + 8#64) 40 ∧ NativeRustcVm.NoWrap (rspOf m0 + 8#64) 40
    exact ⟨Mapped.keeps h.args.1 hb.fr.kept, by unfold NativeRustcVm.NoWrap; rw [hr]; omega⟩
  · change NativeRustcVm.Apart (fbA m0) (F + 8) (rspOf m0 + 8#64) 40
    unfold NativeRustcVm.Apart
    rw [hr, (context h).fr]
    have := h.stack.1
    have : F ≤ N := by decide
    omega

theorem args_match {d : MachineData} (hb : Body m0 d) {ret : BitVec 64} :
    Match (frameEnv m0 d F (argPairs m0) (fun _ ↦ 0) ret) (argsS [] []) d :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial
    ⟨arg_alias rfl rfl 0, arg_alias rfl rfl 1, arg_alias rfl rfl 2, arg_alias rfl rfl 3, arg_alias rfl rfl 4, trivial⟩

theorem args_load (h : PreOk a s inst first claim iw m0) {d : MachineData} (hb : Body m0 d)
    {env : Env} (he : env.mem0 = d.dmem) (hb1 : env.base 1 = (argsRegion m0 5).addr)
    {i : Nat} (hi : i < 5) : env.load 1 (8 * i) 8 = stackArg m0 i := by
  rw [NativeRustcVmX64.Arrays.load8_eq, he, hb1, stackArg]
  change (NativeRustcVm.wordOf d.dmem (off (rspOf m0 + 8#64) (8 * i))).toBitVec =
    (NativeRustcVm.wordOf m0.dmem (off (rspOf m0) (8 + 8 * i))).toBitVec
  rw [show off (rspOf m0) (8 + 8 * i) = off (rspOf m0 + 8#64) (8 * i) from (off_off _ _ _).symm]
  apply congrArg UInt64.toBitVec
  apply NativeRustcVm.wordOf_congr
  intro j hj
  rw [show off (rspOf m0 + 8#64) (8 * i) + BitVec.ofNat 64 j =
    off (rspOf m0 + 8#64) (8 * i + j) from off_add _ _ _]
  apply read_kept h hb.same (r := argsRegion m0 5) (by simp [reads])
  change NativeRustcVm.InRange (rspOf m0 + 8#64) 40 (off (rspOf m0 + 8#64) (8 * i + j))
  exact inRange_off_self (by omega) (by decide)

end

variable [Host] {k : Nat}

/-- The prologue's call to `squeeze`, including the two stack arguments saved around it. -/
theorem squeeze_open (hp : Placed code k) (h : PreOk a s inst first claim iw m0)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b3Offset))
    (hI : BeforeSqueeze a s m0 st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b4Offset) ∧ Challenge a s inst m0 u.data) st := by
  let env := frameEnv m0 st.data F (argPairs m0) (fun _ ↦ 0) (Host.addrOf (k + b3Offset + b3.length)).toBitVec
  have hwf : env.WF := args_wf h hI.body
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) run_b3 hwf (fun _ _ ↦ rfl) hpc
    (args_match hI.body) fun m1 hm hp1 ↦ ?_
  have hw := after_eq run_b3 ▸ (show FrameOnly (after b3 (argsS [] [])) from by unfold FrameOnly; decide +kernel)
  have hb : BodyAt m0 0 m1.data := hI.body.frameBlock h.stack hwf hm (by decide +kernel) hw
  have ht : reg m1.data .rdi = tA m0 := (hm.regs .rdi (.reg .r15) (by decide +kernel)).trans hI.r15
  have hts : TStateAt m1.data.dmem (tA m0) a s :=
    hI.ts.frame (hm.kept hwf) (fun _ hq ↦ (context h).stack_not_t hq) (stack_block h.stack hwf hw hm)
  have hSc : F + squeezeStack ≤ N := by decide
  have hc := context h
  have hat := hb.at h
  have htok := hc.tstateOk hat hSc
  have hfp := hts.footprint
  have hpre : SqueezePre s.sponge m1.data := by
    unfold SqueezePre
    rw [ht]
    have h1 : (tA m0).toNat + 688 ≤ (stackBelow m1.data squeezeStack).toNat ∨
        (stackBelow m1.data squeezeStack).toNat + (squeezeStack + 8) ≤ (tA m0).toNat := htok.1
    have h2 : (tA m0).toNat + 688 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ (tA m0).toNat := htok.2.2
    have hn : (tA m0).toNat + 688 ≤ 2 ^ 64 := hfp.1.2
    refine ⟨hc.stackOk hat hSc, hc.rcAt hat hSc,
      ⟨fun j hj ↦ hfp.1.1 j (by change j < 328 at hj; change j < 688; omega), ?_, ?_, ?_⟩,
      hts.sponge, protectedGot h hb hSc ?_⟩
    · show (tA m0).toNat + 328 ≤ 2 ^ 64; omega
    · show (tA m0).toNat + 328 ≤ _ ∨ _ ≤ (tA m0).toNat; omega
    · show (tA m0).toNat + 328 ≤ _ ∨ _ ≤ (tA m0).toNat; omega
    · intro l hl x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · have ho : NativeRustcX64.Apart (gotAddr l) 8 (tA m0) 688 :=
          (h.got.1 l hl).2.2.2 (tA m0, tstateBytes) (by simp [openWrites])
        unfold NativeRustcX64.Apart at ho ⊢
        change (gotAddr l).toNat + 8 ≤ (tA m0).toNat ∨ (tA m0).toNat + 328 ≤ (gotAddr l).toNat
        omega
      · exact (h.got.1 l hl).2.2.2 _ (by simp [reads, rcRegion])
  refine call_then hp1 (hsq s.sponge) hpre fun u hpu hsp hpost ↦ .done _ ?_
  obtain ⟨hax, hdx, hsq', hmem, hsv⟩ := hpost
  rw [ht] at hsq' hmem
  have hmem' : NativeRustcVm.SameOutside m1.data.dmem u.data.dmem
      (fun q ↦ NativeRustcVm.InRange (stackBelow m1.data squeezeStack) squeezeStack q ∨
        NativeRustcVm.InRange (tA m0) tstateBytes q) := fun q hq ↦ hmem q fun hq' ↦
    hq (hq'.elim (fun hs ↦ .inr (inRange_mono hs (by decide))) Or.inl)
  have hout : ∀ q, NativeRustcVm.InRange (tA m0) tstateBytes q →
      Out m0 q ∧ ¬ NativeRustcVm.InRange (fbA m0) (F + 8) q := fun q hq ↦ external_out h t_mem hq
  have hb' := call_external h hb hSc hsv hsp hmem' hout
  have hts' : TStateAt u.data.dmem (tA m0) a { s with sponge := s.sponge.squeeze.2 } := by
    refine hts.with_sponge hsv.2 (R := NativeRustcVm.InRange (stackBelow m1.data squeezeStack) squeezeStack)
      (fun _ hq ↦ hc.stack_not_t (stack_call h.stack hb hSc hq)) (fun q hq ↦ hmem q ?_) hsq'
    rintro (hs | hs)
    · obtain ⟨j, hj, hj', he⟩ := touch_of_inRange (o := 0) (n := spongeBytes) hfp.1.2
        (by change 0 + spongeBytes ≤ tstateBytes; decide)
        (by rwa [off_zero])
      exact hq (.inl ⟨j, hj, hj'.2, he⟩)
    · exact hq (.inr hs)
  have keep {o : Nat} (ho : o + 16 ≤ F + 8) {v : BitVec 64} (hw : frameWord m0 m1.data o v) :
      frameWord m0 u.data o v := frame_call_keep h.stack hb hSc hmem' ho
    (fun j _ hj hq ↦ (hout _ hq).2 (inRange_off_self (by omega) (by
      have hn : (fbA m0).toNat + (F + 8) ≤ 2 ^ 64 := hc.noWrap_frame
      omega))) hw
  refine ⟨by rwa [Nat.add_assoc, b3_next] at hpu, hb', hts', hax, hdx,
    (hsv.1 .rbx rfl).trans ((hm.regs .rbx (.reg .rbx) (by decide +kernel)).trans hI.rbx),
    (hsv.1 .r13 rfl).trans ((hm.regs .r13 (.load 1 0 8) (by decide +kernel)).trans
      (args_load h hI.body (env := env) rfl rfl (i := 0) (by decide))),
    (hsv.1 .rbp rfl).trans ((hm.regs .rbp (.reg .rbp) (by decide +kernel)).trans hI.rbp),
    (hsv.1 .r15 rfl).trans ((hm.regs .r15 (.reg .r15) (by decide +kernel)).trans hI.r15),
    keep (by decide) (frame_block_keep hwf hm (by decide +kernel) (by decide) (by decide +kernel) hI.firstPtr),
    keep (by decide) ?_, keep (by decide) ?_⟩
  · have hs := frame_store hm (o := 104) (by decide) (.reg .r13) (by decide +kernel)
    change frameWord m0 m1.data 104 (reg st.data .r13) at hs
    rw [hI.r13] at hs
    rwa [h.instCount, BitVec.ofNat_toNat]
  · have hs := frame_store hm (o := 184) (by decide) (.reg .r14) (by decide +kernel)
    change frameWord m0 m1.data 184 (reg st.data .r14) at hs
    rwa [hI.r14] at hs

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
