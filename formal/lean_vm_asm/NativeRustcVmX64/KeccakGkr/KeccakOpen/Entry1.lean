module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.EntrySqueeze
public import NativeRustcVmX64.Code.Vm.EWMul.Names

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm (Region)

public section

abbrev productArg (d : MachineData) := ewArg (reg d .rdi) (reg d .rsi) * ewArg (reg d .rdx) (reg d .rcx)

theorem product_ret {m m' : MachineData} (h : EWMulPost m m') :
    reg m' .rax = (productArg m).c0.toBitVec ∧ reg m' .rdx = (productArg m).c1.toBitVec := ⟨h.1, h.2.1⟩

structure BeforeBatch (a : Region) (s : TState) (inst : Array EW) (claim : KeccakClaimW)
    (m0 d : MachineData) : Prop where
  body : Body m0 d
  ts : TStateAt d.dmem (tA m0) a { s with sponge := s.sponge.squeeze.2 }
  rax : reg d .rax = (s.sponge.squeeze.1 * openInputValue m0).c0.toBitVec
  rdx : reg d .rdx = (s.sponge.squeeze.1 * openInputValue m0).c1.toBitVec
  r14 : reg d .r14 = s.sponge.squeeze.1.c0.toBitVec
  r15 : reg d .r15 = s.sponge.squeeze.1.c1.toBitVec
  rbx : reg d .rbx = reg m0 .r9
  r13 : reg d .r13 = stackArg m0 0
  r12 : reg d .r12 = claim.value.c1.toBitVec
  claim0 : frameWord m0 d 32 claim.value.c0.toBitVec
  claimPtr : frameWord m0 d 96 (reg m0 .r8)
  tPtr : frameWord m0 d 24 (tA m0)
  firstPtr : frameWord m0 d 16 (reg m0 .rcx)
  instSize : frameWord m0 d 104 (BitVec.ofNat 64 inst.size)
  instPtr : frameWord m0 d 184 (reg m0 .rsi)

structure Batched (a : Region) (s : TState) (inst : Array EW) (claim : KeccakClaimW)
    (m0 d : MachineData) : Prop where
  body : Body m0 d
  ts : TStateAt d.dmem (tA m0) a { s with sponge := s.sponge.squeeze.2 }
  rax : reg d .rax = (s.sponge.squeeze.1 * (openCommitted m0 + s.sponge.squeeze.1 * openInputValue m0)).c0.toBitVec
  rdx : reg d .rdx = (s.sponge.squeeze.1 * (openCommitted m0 + s.sponge.squeeze.1 * openInputValue m0)).c1.toBitVec
  rbx : reg d .rbx = BitVec.ofNat 64 inst.size
  r14 : reg d .r14 = oA m0
  r12 : reg d .r12 = claim.value.c1.toBitVec
  claim0 : frameWord m0 d 32 claim.value.c0.toBitVec
  claimPtr : frameWord m0 d 96 (reg m0 .r8)
  tPtr : frameWord m0 d 24 (tA m0)
  firstPtr : frameWord m0 d 16 (reg m0 .rcx)
  gamma0 : frameWord m0 d 88 s.sponge.squeeze.1.c0.toBitVec
  gamma1 : frameWord m0 d 80 s.sponge.squeeze.1.c1.toBitVec
  instSize : frameWord m0 d 104 (BitVec.ofNat 64 inst.size)
  instPtr : frameWord m0 d 184 (reg m0 .rsi)

variable [Host] {k : Nat} {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m0 : MachineData}

private abbrev claimEnv (m0 d : MachineData) (ret : BitVec 64) : Env :=
  { frameEnv m0 d F (argPairs m0 ++ [(reg m0 .r8, 16)]) (fun _ ↦ 0) ret with roRegions := [1, 2] }

private theorem claim_wf (h : PreOk a s inst first claim iw m0) {d : MachineData} (hb : Body m0 d)
    {ret : BitVec 64} : (claimEnv m0 d ret).WFRo := by
  have hwf := args_wf h hb (ret := ret)
  have hf := Areas.ok h.areas (List.mem_append_right (openWrites m0)
    (by simp [reads] : (⟨reg m0 .r8, NativeRustcVm.KeccakGkr.claimBytes⟩ : Region) ∈ reads a inst m0))
  have ha := Areas.stack_read h.areas
    (by simp [reads] : (⟨reg m0 .r8, NativeRustcVm.KeccakGkr.claimBytes⟩ : Region) ∈ reads a inst m0)
  apply Env.wf_of_ro
  · exact ⟨⟨hwf.mapped 0 _ _ rfl, hwf.noWrap 0 _ _ rfl⟩,
      ⟨hwf.mapped 1 _ _ rfl, hwf.noWrap 1 _ _ rfl⟩,
      ⟨Mapped.keeps (fun i hi ↦ hf.1 i (by change i < 16 at hi; change i < 768; omega)) hb.fr.kept,
        by change (reg m0 .r8).toNat + 16 ≤ 2 ^ 64
           have hn : (reg m0 .r8).toNat + 768 ≤ 2 ^ 64 := hf.2
           omega⟩, trivial⟩
  · intro r r' b b' n n' hr hne h0 h1
    have hzero : r = 0 := by
      cases r with
      | zero => rfl
      | succ r => cases r with
        | zero => simp at hr
        | succ r => cases r with
          | zero => simp at hr
          | succ r => simp at h0
    subst r
    cases h0
    cases r' with
    | zero => exact (hne rfl).elim
    | succ r' => cases r' with
      | zero =>
        cases h1
        exact hwf.disjoint 0 1 _ _ _ _ (by decide) rfl rfl
      | succ r' => cases r' with
        | zero =>
          cases h1
          change NativeRustcVm.Apart (fbA m0) (F + 8) (reg m0 .r8) 16
          change NativeRustcVm.Apart (stackBelow m0 N) (N + 8) (reg m0 .r8) 768 at ha
          unfold NativeRustcVm.Apart at ha ⊢
          rw [(context h).fr, (context h).stk] at *
          have := h.stack.1
          have : F ≤ N := by decide
          omega
        | succ r' => simp at h1

private theorem claim_match {d : MachineData} (hb : Body m0 d) (hbp : reg d .rbp = reg m0 .r8)
    {ret : BitVec 64} : Match (claimEnv m0 d ret) inputMulS d := by
  refine match_ofMachine_ro (sregions := [280, 40, 16]) (known := [(.rsp, .ptr 0 8)])
    (labels := []) (bounds := []) (aliases :=
      [(Sym.ptr 0 280, 1, 0), (.ptr 0 288, 1, 8), (.ptr 0 296, 1, 16), (.ptr 0 304, 1, 24),
        (.ptr 0 312, 1, 32), (.reg .rbp, 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩ ⟨hb.fr.sp, trivial⟩ trivial trivial ?_
  exact ⟨arg_alias rfl rfl 0, arg_alias rfl rfl 1, arg_alias rfl rfl 2, arg_alias rfl rfl 3,
    arg_alias rfl rfl 4, by change reg d .rbp = reg m0 .r8 + 0#64; rw [BitVec.add_zero, hbp], trivial⟩

omit [Host] in
private theorem written_ro {d : MachineData} {ret : BitVec 64} {S : SState} {q : BitVec 64}
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ F)
    (hwf : (claimEnv m0 d ret).WFRo)
    (hq : Written (claimEnv m0 d ret) S q) : NativeRustcVm.InRange (fbA m0) F q := by
  obtain ⟨w, hw', b, sz, hb, h1, h2⟩ := hq
  obtain ⟨hr, hle⟩ := hw w hw'
  rw [hr] at hb
  cases hb
  have hn : NativeRustcVm.NoWrap (fbA m0) (F + 8) := hwf.noWrap 0 _ _ rfl
  have hlt : NativeRustcVm.NoWrap (fbA m0) F := hn.mono (Nat.le_add_right F 8)
  change (fbA m0).toNat + w.off ≤ q.toNat at h1
  change q.toNat < (fbA m0).toNat + w.off + w.n at h2
  exact (inRange_iff' hlt).2 ⟨by omega, by omega⟩

private theorem ro_kept {d d' : MachineData} {ret : BitVec 64} {S : SState}
    (hwf : (claimEnv m0 d ret).WFRo) (hm : Match (claimEnv m0 d ret) S d')
    (hw : ∀ w ∈ S.mem, w.r = 0) {j : Nat} (hj : j < F + 8)
    (hmiss : ∀ w ∈ S.mem, w.off + w.n ≤ j ∨ j < w.off) :
    d'.dmem.get? (off (fbA m0) j) = d.dmem.get? (off (fbA m0) j) := by
  refine hm.get?_mem0_ro hwf fun ⟨w, hw', b, sz, hb, h1, h2⟩ ↦ ?_
  rw [hw w hw'] at hb
  cases hb
  have hn : (fbA m0).toNat + (F + 8) ≤ 2 ^ 64 := hwf.noWrap 0 _ _ rfl
  have hq := toNat_off (b := fbA m0) (j := j) (by omega)
  rw [hq] at h1 h2
  change (fbA m0).toNat + w.off ≤ (fbA m0).toNat + j at h1
  change (fbA m0).toNat + j < (fbA m0).toNat + w.off + w.n at h2
  exact (hmiss w hw').elim (fun h ↦ by omega) (fun h ↦ by omega)

/-- Multiply the input-word evaluation by the batching challenge. -/
theorem mul_input (hp : Placed code k) (h : PreOk a s inst first claim iw m0)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b4Offset)) (hI : Challenge a s inst m0 st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b5Offset) ∧ BeforeBatch a s inst claim m0 u.data) st := by
  obtain ⟨d, pc⟩ := st
  cases hpc
  let env := claimEnv m0 d (Host.addrOf (k + b4Offset + b4.length)).toBitVec
  have hwf : env.WFRo := claim_wf h hI.body
  have hmatch : Match env inputMulS d := claim_match hI.body hI.rbp
  refine exec_then_ro (infix_of b4_in_code (by simp [b4]) hp) run_b4 hwf (fun _ _ ↦ rfl) hmatch
    fun m hm hpc ↦ ?_
  have hw : ∀ w ∈ (after b4 inputMulS).mem, w.r = 0 ∧ w.off + w.n ≤ 112 := by decide +kernel
  have hw' := after_eq run_b4 ▸ hw
  have hso : NativeRustcVm.SameOutside d.dmem m.data.dmem (Stk m0) := fun q hq ↦
    hm.get?_mem0_ro hwf fun hv ↦ hq (inRange_frame_stack h.stack.2.1 h.stack.1 (by decide)
      (written_ro (fun w h' ↦ ⟨(hw' w h').1, Nat.le_trans (hw' w h').2 (by decide)⟩) hwf hv))
  have keep {j : Nat} (hj : j < F + 8)
      (hmiss : ∀ w ∈ (after b4 inputMulS).mem, w.off + w.n ≤ j ∨ j < w.off) :
      m.data.dmem.get? (off (fbA m0) j) = d.dmem.get? (off (fbA m0) j) :=
    ro_kept hwf hm (fun w h' ↦ (hw' w h').1) hj (after_eq run_b4 ▸ hmiss)
  have hsafe {j : Nat} (hj : j < F + 8) (hlo : 112 ≤ j) :=
    keep hj fun w hw'' ↦ Or.inl (Nat.le_trans (hw w hw'').2 hlo)
  have hb : BodyAt m0 0 m.data := by
    refine ⟨⟨hm.regs .rsp (.ptr 0 0) (by decide +kernel), fun p hp' ↦ ?_, fun j hj ↦ ?_,
      kept_trans hI.body.fr.kept (hm.kept_ro hwf), fun r hr hn ↦ ?_⟩, fun q hq ↦
      (hso q (fun hs ↦ hq ⟨_, .head _, hs⟩)).trans (hI.body.same q hq)⟩
    · apply bytesAt_congr (hI.body.fr.slot p hp')
      intro i hi
      have hi' : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
      have := slots_le p hp'
      rw [off_add]
      exact hsafe (by omega) (by omega)
    · rw [hsafe (by omega) (by have hF : F = 272 := rfl; omega)]
      exact hI.body.fr.ret j hj
    · cases r <;> contradiction
  have hclaim : NativeRustcVm.EWAt d.dmem (reg m0 .r8) claim.value := by
    refine bytesAt_congr h.claimAt.1 fun j hj ↦ ?_
    rw [NativeRustcVm.length_ewBytes] at hj
    apply read_kept h hI.body.same (r := ⟨reg m0 .r8, NativeRustcVm.KeccakGkr.claimBytes⟩) (by simp [reads])
    change NativeRustcVm.InRange (reg m0 .r8) 768 (off (reg m0 .r8) j)
    exact inRange_off_self (by omega) (by decide)
  rw [NativeRustcVm.ewAt_iff] at hclaim
  have h0 : env.load 2 0 8 = claim.value.c0.toBitVec := by
    apply load_of_wordAt
    change NativeRustcVm.WordAt d.dmem (reg m0 .r8 + 0#64) claim.value.c0
    rw [BitVec.add_zero]
    exact hclaim.1
  have h1 : env.load 2 8 8 = claim.value.c1.toBitVec := load_of_wordAt hclaim.2
  have h1arg : env.load 1 8 8 = stackArg m0 1 := args_load h hI.body rfl rfl (i := 1) (by decide)
  have h2arg : env.load 1 16 8 = stackArg m0 2 := args_load h hI.body rfl rfl (i := 2) (by decide)
  have harg : productArg m.data = s.sponge.squeeze.1 * openInputValue m0 := by
    change ewArg (reg m.data .rdi) (reg m.data .rsi) * ewArg (reg m.data .rdx) (reg m.data .rcx) = _
    rw [show reg m.data .rdi = reg d .rax from hm.regs .rdi (.reg .rax) (by decide +kernel),
      show reg m.data .rsi = reg d .rdx from hm.regs .rsi (.reg .rdx) (by decide +kernel),
      show reg m.data .rdx = env.load 1 8 8 from hm.regs .rdx (.load 1 8 8) (by decide +kernel),
      show reg m.data .rcx = env.load 1 16 8 from hm.regs .rcx (.load 1 16 8) (by decide +kernel),
      hI.rax, hI.rdx, h1arg, h2arg]
    rfl
  have hSc : F + ewMulStack ≤ N := by decide
  refine call_then hpc hmul (hb.callStack h.stack hSc) fun u hpu hsp hpost ↦ .done _ ?_
  obtain ⟨ha, hx⟩ := product_ret hpost
  rw [harg] at ha hx
  have hsv := hpost.2.2.2
  have hmem := hpost.2.2.1
  have hb' := call_pure h.stack hb hSc hsv hsp hmem
  have hts : TStateAt u.data.dmem (tA m0) a { s with sponge := s.sponge.squeeze.2 } :=
    hI.ts.frame (kept_trans (hm.kept_ro hwf) hsv.2) (fun _ hq ↦ (context h).stack_not_t hq) (R := Stk m0)
      (fun q hq ↦ (hmem q (fun hh ↦ hq (stack_call h.stack hb hSc hh))).trans (hso q hq))
  have keepCall {o : Nat} (ho : o + 16 ≤ F + 8) {v : BitVec 64} (hw : frameWord m0 m.data o v) :
      frameWord m0 u.data o v :=
    frame_call_keep (W := fun _ ↦ False) h.stack hb hSc
      (fun q hq ↦ hmem q fun hh ↦ hq (.inl hh)) ho (by simp) hw
  have w32 : frameWord m0 m.data 32 claim.value.c0.toBitVec := by
    have hw := wordAt_write hm (r := 0) (b := fbA m0) (sz := F + 8) (o := 40) (v := .load 2 0 8)
      rfl (by decide) (by decide +kernel)
    change frameWord m0 m.data 32 (env.load 2 0 8) at hw
    rwa [h0] at hw
  have w96 : frameWord m0 m.data 96 (reg m0 .r8) := by
    have hw := wordAt_write hm (r := 0) (b := fbA m0) (sz := F + 8) (o := 104) (v := .reg .rbp)
      rfl (by decide) (by decide +kernel)
    change frameWord m0 m.data 96 (reg d .rbp) at hw
    rwa [hI.rbp] at hw
  have w24 : frameWord m0 m.data 24 (tA m0) := by
    have hw := wordAt_write hm (r := 0) (b := fbA m0) (sz := F + 8) (o := 32) (v := .reg .r15)
      rfl (by decide) (by decide +kernel)
    change frameWord m0 m.data 24 (reg d .r15) at hw
    rwa [hI.r15] at hw
  refine ⟨by rwa [Nat.add_assoc, b4_next] at hpu, hb', hts, ha, hx,
    (hsv.1 .r14 rfl).trans ((hm.regs .r14 (.reg .rax) (by decide +kernel)).trans hI.rax),
    (hsv.1 .r15 rfl).trans ((hm.regs .r15 (.reg .rdx) (by decide +kernel)).trans hI.rdx),
    (hsv.1 .rbx rfl).trans ((hm.regs .rbx (.reg .rbx) (by decide +kernel)).trans hI.rbx),
    (hsv.1 .r13 rfl).trans ((hm.regs .r13 (.reg .r13) (by decide +kernel)).trans hI.r13),
    (hsv.1 .r12 rfl).trans ((hm.regs .r12 (.load 2 8 8) (by decide +kernel)).trans h1),
    keepCall (by decide) w32, keepCall (by decide) w96, keepCall (by decide) w24,
    keepCall (by decide) ?_, keepCall (by decide) ?_, keepCall (by decide) ?_⟩
  · exact frame_keep hI.firstPtr (fun j hj hj' ↦ keep (by have hF : F = 272 := rfl; omega) (by
      intro w hw'; have ht : ∀ w ∈ (after b4 inputMulS).mem, w.off + w.n ≤ 8 ∨ 32 ≤ w.off := by decide +kernel
      exact (ht w hw').elim (fun h ↦ .inl (by omega)) (fun h ↦ .inr (by omega))))
  · exact frame_keep hI.instSize (fun j hj hj' ↦ hsafe (by have hF : F = 272 := rfl; omega) (by omega))
  · exact frame_keep hI.instPtr (fun j hj hj' ↦ hsafe (by have hF : F = 272 := rfl; omega) (by omega))

/-- Add the committed value, then multiply by the batching challenge again. -/
theorem mul_batch (hp : Placed code k) (h : PreOk a s inst first claim iw m0)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b5Offset)) (hI : BeforeBatch a s inst claim m0 st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b6Offset) ∧ Batched a s inst claim m0 u.data) st := by
  let env := frameEnv m0 st.data F (argPairs m0) (fun _ ↦ 0) (Host.addrOf (k + b5Offset + b5.length)).toBitVec
  have hwf : env.WF := args_wf h hI.body
  refine exec_at (infix_of b5_in_code (by simp [b5]) hp) run_b5 hwf (fun _ _ ↦ rfl) hpc
    (args_match hI.body) fun m hm hpc' ↦ ?_
  have hw := after_eq run_b5 ▸ (show FrameOnly (after b5 (argsS [] [])) from by unfold FrameOnly; decide +kernel)
  have hb : BodyAt m0 0 m.data := hI.body.frameBlock h.stack hwf hm (by decide +kernel) hw
  have harg : productArg m.data =
      s.sponge.squeeze.1 * (openCommitted m0 + s.sponge.squeeze.1 * openInputValue m0) := by
    change ewArg (reg m.data .rdi) (reg m.data .rsi) * ewArg (reg m.data .rdx) (reg m.data .rcx) = _
    rw [show reg m.data .rdi = reg st.data .r14 from hm.regs .rdi (.reg .r14) (by decide +kernel),
      show reg m.data .rsi = reg st.data .r15 from hm.regs .rsi (.reg .r15) (by decide +kernel),
      show reg m.data .rdx = reg st.data .rbx ^^^ reg st.data .rax from
        hm.regs .rdx (.bin .xor .W64 (.reg .rbx) (.reg .rax)) (by decide +kernel),
      show reg m.data .rcx = reg st.data .r13 ^^^ reg st.data .rdx from
        hm.regs .rcx (.bin .xor .W64 (.reg .r13) (.reg .rdx)) (by decide +kernel),
      hI.r14, hI.r15, hI.rbx, hI.r13, hI.rax, hI.rdx, NativeRustcVmX64.Arrays.ewArg_xor]
    rfl
  have hSc : F + ewMulStack ≤ N := by decide
  refine call_then hpc' hmul (hb.callStack h.stack hSc) fun u hpu hsp hpost ↦ .done _ ?_
  obtain ⟨ha, hx⟩ := product_ret hpost
  rw [harg] at ha hx
  have hsv := hpost.2.2.2
  have hmem := hpost.2.2.1
  have hb' := call_pure h.stack hb hSc hsv hsp hmem
  have hts : TStateAt u.data.dmem (tA m0) a { s with sponge := s.sponge.squeeze.2 } :=
    hI.ts.frame (kept_trans (hm.kept hwf) hsv.2) (fun _ hq ↦ (context h).stack_not_t hq) (R := Stk m0)
      (fun q hq ↦ (hmem q (fun hh ↦ hq (stack_call h.stack hb hSc hh))).trans
        (stack_block h.stack hwf hw hm q hq))
  have keepCall {o : Nat} (ho : o + 16 ≤ F + 8) {v : BitVec 64} (hw : frameWord m0 m.data o v) :
      frameWord m0 u.data o v := frame_call_keep (W := fun _ ↦ False) h.stack hb hSc
    (fun q hq ↦ hmem q fun hh ↦ hq (.inl hh)) ho (by simp) hw
  have keep {o : Nat} (ho : o + 16 ≤ F + 8)
      (hmiss : ∀ w ∈ (after b5 (argsS [] [])).mem, w.r = 0 → w.off + w.n ≤ o + 8 ∨ o + 16 ≤ w.off)
      {v : BitVec 64} (hw : frameWord m0 st.data o v) : frameWord m0 u.data o v :=
    keepCall ho (frame_block_keep hwf hm (by decide +kernel) ho (after_eq run_b5 ▸ hmiss) hw)
  have w88 : frameWord m0 m.data 88 s.sponge.squeeze.1.c0.toBitVec := by
    have hw := frame_store hm (o := 88) (by decide) (.reg .r14) (by decide +kernel)
    change frameWord m0 m.data 88 (reg st.data .r14) at hw
    rwa [hI.r14] at hw
  have w80 : frameWord m0 m.data 80 s.sponge.squeeze.1.c1.toBitVec := by
    have hw := frame_store hm (o := 80) (by decide) (.reg .r15) (by decide +kernel)
    change frameWord m0 m.data 80 (reg st.data .r15) at hw
    rwa [hI.r15] at hw
  refine ⟨by rwa [Nat.add_assoc, b5_next] at hpu, hb', hts, ha, hx,
    (hsv.1 .rbx rfl).trans ((hm.regs .rbx (.load 0 112 8) (by decide +kernel)).trans
      (frame_load (o := 104) hI.instSize)),
    (hsv.1 .r14 rfl).trans ((hm.regs .r14 (.load 1 32 8) (by decide +kernel)).trans
      (args_load h hI.body (env := env) rfl rfl (i := 4) (by decide))),
    (hsv.1 .r12 rfl).trans ((hm.regs .r12 (.reg .r12) (by decide +kernel)).trans hI.r12),
    keep (by decide) (by decide +kernel) hI.claim0, keep (by decide) (by decide +kernel) hI.claimPtr,
    keep (by decide) (by decide +kernel) hI.tPtr, keep (by decide) (by decide +kernel) hI.firstPtr,
    keepCall (by decide) w88, keepCall (by decide) w80,
    keep (by decide) (by decide +kernel) hI.instSize, keep (by decide) (by decide +kernel) hI.instPtr⟩

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
