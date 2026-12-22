module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Body
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWSqueeze.Names
public import NativeRustcVmX64.Arrays.Common

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm (Region)

public section

abbrev Stk (m0 : MachineData) := NativeRustcVm.InRange (stackBelow m0 N) N

variable {m0 d d' : MachineData}

theorem stack_write (hs : StackOk m0 N) {rest : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hwf : (frameEnv m0 d F rest vs ret).WF) (hw : FrameOnly S)
    {q : BitVec 64} (hq : Written (frameEnv m0 d F rest vs ret) S q) : Stk m0 q :=
  inRange_frame_stack hs.2.1 hs.1 (by native_decide) (written_frame hwf hw hq)

theorem stack_block [Labels] (hs : StackOk m0 N) {rest : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hwf : (frameEnv m0 d F rest vs ret).WF) (hw : FrameOnly S)
    (hm : Match (frameEnv m0 d F rest vs ret) S d') : NativeRustcVm.SameOutside d.dmem d'.dmem (Stk m0) :=
  fun _ hq ↦ hm.get?_mem0 hwf (fun hh ↦ hq (stack_write hs hwf hw hh))

theorem stack_call (hs : StackOk m0 N) (hb : BodyAt m0 0 d) {Sc : Nat} (hSc : F + Sc ≤ N)
    {q : BitVec 64} (hq : NativeRustcVm.InRange (stackBelow d Sc) Sc q) : Stk m0 q := by
  have hsp : rspOf d = fbA m0 := by simpa only [off_zero] using hb.fr.sp
  exact (inRange_callee hsp hs.2.1 hs.1 hSc hq).1

theorem protectedGot [Labels] {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
    (h : PreOk a s inst first claim iw m0) {Sc : Nat} (hb : BodyAt m0 0 d) (hSc : F + Sc ≤ N)
    {rs : List (BitVec 64 × Nat)}
    (hap : ∀ l ∈ ["memcpy"], ∀ x ∈ rs, NativeRustcX64.Apart (gotAddr l) 8 x.1 x.2) :
    GotAt d Sc rs ["memcpy"] := by
  refine (context h).gotAt (hb.at h) hSc h.got hb.same (fun q hq ↦ ?_) hap
  obtain ⟨r, hr, hq⟩ := hq
  rcases List.mem_cons.mp hr with rfl | hr
  · exact Or.inl hq
  · exact Or.inr ⟨(r.addr, r.size), List.mem_map.mpr ⟨r, List.mem_append_left _ hr, rfl⟩,
      (Areas.ok h.areas (List.mem_append_left _ hr)).2, hq⟩

theorem testAl {d : MachineData} {b : Bool} (h : OkAl d b) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg d .rax) (reg d .rax)) 0#64 = !b := by
  have hx : low .W8 (reg d .rax) = BitVec.ofNat 8 b.toNat := by
    apply BitVec.eq_of_toNat_eq
    change (reg d .rax).toNat % 256 = b.toNat % 256
    cases b <;> exact h
  simp only [CmpOp.apply, BinOp.apply, hx, BitVec.and_self]
  cases b <;> native_decide

/-- The first block leaves the challenge at body RSP + 248. -/
structure Challenge (a : Region) (s : TState) (inst : Array EW) (m0 d : MachineData) : Prop where
  body : Body m0 d
  ts : TStateAt d.dmem (tA m0) a { s with sponge := s.sponge.squeeze.2 }
  gamma : NativeRustcVm.EWAt d.dmem (off (fbA m0) 256) s.sponge.squeeze.1
  rbx : reg d .rbx = reg m0 .r8
  rbp : reg d .rbp = reg m0 .r9
  transcript : frameWord m0 d 0 (tA m0)
  firstPtr : frameWord m0 d 8 (reg m0 .rcx)
  instSize : frameWord m0 d 136 (BitVec.ofNat 64 inst.size)
  instPtr : frameWord m0 d 240 (reg m0 .rsi)

variable [Host] {k : Nat} {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m0 : MachineData}

/-- The pinned prologue samples the challenge directly, without a grind call. -/
theorem begin_open (hp : Placed code k) (h : PreOk a s inst first claim iw m0)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel)
      (SqueezePre sp) (SqueezePost sp)) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b1Offset) ∧ Challenge a s inst m0 u.data)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have hwf := frame_only_wf h.stack (d := m0) (fun _ hx ↦ hx)
    (vs := fun _ ↦ 0) (ret := (Host.addrOf (k + b0Offset + b0.length)).toBitVec)
  have hm0 : Match (frameEnv m0 m0 F [] (fun _ ↦ 0) (Host.addrOf (k + b0Offset + b0.length)).toBitVec) entryS m0 :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf (fun _ _ ↦ rfl) rfl hm0
    fun m1 hm hp1 ↦ ?_
  obtain ⟨hf, hw⟩ := after_eq run_b0 ▸ b0_ok
  have hso := stack_block h.stack hwf hw hm
  have hb : BodyAt m0 0 m1.data := ⟨Frame.of_prologue Frame.entry hwf hm hf slots_le' slots_cs,
    fun q hq ↦ hso q fun hh ↦ hq ⟨_, .head _, hh⟩⟩
  let gamma := off (fbA m0) 256
  have hd : reg m1.data .rdi = gamma := hm.regs .rdi (.ptr 0 256) (by native_decide)
  have ht : reg m1.data .rsi = tA m0 := hm.regs .rsi (.reg .rdi) (by native_decide)
  have hSc : F + squeezeStack ≤ N := by native_decide
  have cx := context h
  have ha := hb.at h
  have hg := cx.outOk_frame ha hSc (o := 256) (n := 24) (by native_decide) (by native_decide)
  have ht' := h.ts.frame hb.fr.kept (fun _ hq ↦ cx.stack_not_t hq) hso
  have tok := cx.tstateOk ha hSc
  have hpre : SqueezePre s.sponge m1.data := by
    unfold SqueezePre
    rw [hd, ht]
    refine ⟨cx.stackOk ha hSc, cx.rcAt ha hSc, ?_, ht'.sponge, hg.1, hg.2.1, ?_,
      hg.2.2.2.2.2, hg.2.2.2.2.1, protectedGot h hb hSc ?_⟩
    · have hfp := ht'.footprint.1
      have hsize : spongeBytes ≤ tstateBytes := by native_decide
      refine ⟨fun j hj ↦ hfp.1 j (Nat.lt_of_lt_of_le hj hsize), ?_, ?_, ?_⟩
      · change (tA m0).toNat + spongeBytes ≤ 2 ^ 64
        have hno : (tA m0).toNat + tstateBytes ≤ 2 ^ 64 := hfp.2
        omega
      · rcases tok.1 with h | h <;> first | exact .inr h | exact .inl (by omega)
      · rcases tok.2.2 with h | h <;> first | exact .inr h | exact .inl (by omega)
    · have hsize : spongeBytes ≤ tstateBytes := by native_decide
      change NativeRustcVm.Apart (off (stackBelow m0 F) 256) 24 (tA m0) spongeBytes
      rcases hg.2.2.1 with h | h <;> first | exact .inl h | exact .inr (by omega)
    · intro l hl x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · have ho : NativeRustcX64.Apart (gotAddr l) 8 (tA m0) tstateBytes :=
          (h.got.1 l hl).2.2.2 _ (List.mem_map.mpr ⟨tRegion m0, List.mem_append_left _ t_mem, rfl⟩)
        have hsize : spongeBytes ≤ tstateBytes := by native_decide
        change NativeRustcVm.Apart (gotAddr l) 8 (tA m0) spongeBytes
        rcases ho with h | h <;> first | exact .inl h | exact .inr (by omega)
      · exact got_apart_frame h.got h.stack hl (by native_decide) (by change 256 + 24 ≤ F; native_decide)
      · exact (h.got.1 l hl).2.2.2 _ (by simp [reads, rcRegion])
  refine call_then hp1 (hsq s.sponge) hpre fun u hpu hsp hpost ↦ .done _ ?_
  obtain ⟨hgamma, hspg, hmem, hsv⟩ := hpost
  rw [hd] at hgamma
  rw [ht] at hspg
  rw [hd, ht] at hmem
  have hframe {q : BitVec 64} (hq : NativeRustcVm.InRange gamma 24 q) :
      NativeRustcVm.InRange (fbA m0) F q := off_in (cx.noWrap_frame.mono (by omega)) (by native_decide) hq
  have htstate {q : BitVec 64} (hq : NativeRustcVm.InRange (tA m0) spongeBytes q) :
      NativeRustcVm.InRange (tA m0) tstateBytes q := inRange_mono hq (by native_decide)
  have hmem' : NativeRustcVm.SameOutside m1.data.dmem u.data.dmem
      (fun q ↦ NativeRustcVm.InRange (stackBelow m1.data squeezeStack) squeezeStack q ∨
        NativeRustcVm.InRange gamma 24 q ∨ NativeRustcVm.InRange (tA m0) spongeBytes q) :=
    NativeRustcVm.SameOutside.mono hmem fun _ hq ↦ hq.elim (.inr ∘ .inl) fun hq ↦ hq.elim (.inr ∘ .inr) .inl
  have hn : (fbA m0).toNat + 456 ≤ 2 ^ 64 := cx.noWrap_frame
  have hgammaN : gamma.toNat = (fbA m0).toNat + 256 :=
    toNat_off (by omega)
  have htailN : (off (fbA m0) 400).toNat = (fbA m0).toNat + 400 :=
    toNat_off (by omega)
  have hnot {j : Nat} (hj : j < F + 8) {q : BitVec 64} (he : q = off (fbA m0) j)
      (hq : NativeRustcVm.InRange (tA m0) spongeBytes q) : False := by
    subst q
    have hj' : j < 456 := hj
    exact (external_out h t_mem (htstate hq)).2 (inRange_off_self hj' (by native_decide))
  have hb' := hb.call h.stack hSc hsv hsp hmem' (fun q hq ↦ by
    rcases hq with hq | hq
    · refine ⟨frame_inside h.stack (hframe hq), not_inRange_of_apart ?_ hg.2.1 ?_ hq⟩
      · unfold NativeRustcVm.Apart
        rw [hgammaN, htailN]
        omega
      · unfold NativeRustcVm.NoWrap
        rw [htailN]
        omega
    · have ho := external_out h t_mem (htstate hq)
      exact ⟨ho.1, fun hq' ↦ ho.2 (protected_tail h.stack hq')⟩)
  have ht'' : TStateAt u.data.dmem (tA m0) a {s with sponge := s.sponge.squeeze.2} := by
    refine ht'.with_sponge hsv.2 (R := Stk m0) (fun _ hq ↦ cx.stack_not_t hq)
      (fun q hq ↦ hmem' q ?_) hspg
    rintro (hc | hc | hc)
    · exact hq (.inr (stack_call h.stack hb hSc hc))
    · exact hq (.inr (cx.inRange_frame (hframe hc)))
    · obtain ⟨j, hj, hj', e⟩ := touch_of_inRange (o := 0) (n := spongeBytes) ht'.footprint.1.2
        (by change spongeBytes ≤ tstateBytes; native_decide) (by rwa [off_zero])
      exact hq (.inl ⟨j, hj, hj'.2, e⟩)
  have keep {o : Nat} (ho : o + 16 ≤ F + 8) (hdj : o + 16 ≤ 256)
      {v : BitVec 64} (hword : frameWord m0 m1.data o v) : frameWord m0 u.data o v :=
    frame_call_keep h.stack hb hSc hmem' ho (fun j _ hj hq ↦ by
      rcases hq with hq | hq
      · rw [inRange_iff' hg.2.1] at hq
        have hjN : (off (fbA m0) j).toNat = (fbA m0).toNat + j := toNat_off (by omega)
        change gamma.toNat ≤ (off (fbA m0) j).toNat ∧ _ at hq
        rw [hgammaN, hjN] at hq
        omega
      · exact hnot (by omega) rfl hq) hword
  refine ⟨by rwa [Nat.add_assoc, b0_next] at hpu, hb', ht'', hgamma,
    (hsv.1 .rbx rfl).trans (hm.regs .rbx (.reg .r8) (by native_decide)),
    (hsv.1 .rbp rfl).trans (hm.regs .rbp (.reg .r9) (by native_decide)),
    keep (by native_decide) (by native_decide) (frame_store hm (o := 0) (by native_decide) (.reg .rdi) (by native_decide)),
    keep (by native_decide) (by native_decide) (frame_store hm (o := 8) (by native_decide) (.reg .rcx) (by native_decide)),
    keep (by native_decide) (by native_decide) ?_,
    keep (by native_decide) (by native_decide) (frame_store hm (o := 240) (by native_decide) (.reg .rsi) (by native_decide))⟩
  rw [h.instCount, BitVec.ofNat_toNat]
  exact frame_store hm (o := 136) (by native_decide) (.reg .rdx) (by native_decide)

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
