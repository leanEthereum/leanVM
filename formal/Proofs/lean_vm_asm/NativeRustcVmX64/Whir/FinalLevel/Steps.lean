module

public import NativeRustcVmX64.Whir.FinalLevel.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.FinalLevel.Names
public import NativeRustcVmX64.Got

/-!
# Final-level tests, exit, and loader slots
-/

namespace NativeRustcVmX64.Whir.Levels.FL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmX64.Whir.Levels
open NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.FinalLevel

@[expose] public section

abbrev cAl : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)

abbrev out42 : SState := after b42 body
abbrev out41 : SState := after b41 body

private theorem exit_b42 : exec b42 body = some (out42, .ret (.load 0 2256 8)) :=
  run_b42.trans (by unfold out42; rw [after_eq run_b42])

private theorem ok_b42 : EpiOk 2256 slots out42 = true ∧ out42.mem = [] ∧
    out42.reg .rax = some (.un .trunc .W32 (.reg .r15)) := by decide +kernel

private theorem exit_b41 : exec b41 body = some (out41, .fall) :=
  run_b41.trans (by unfold out41; rw [after_eq run_b41])

private theorem ok_b41 : MidOk 2256 8 slots out41 = true ∧ out41.mem = [] ∧
    out41.reg .r15 = some (.lit 0) := by decide +kernel

theorem body_some (r : Reg64) : (body.reg r).isSome = true := by cases r <;> decide

/-- A block whose registers are its start's leaves the machine's registers. -/
theorem regs_same [Kraken.Labels] {env : Env} {S : SState} {d d' : MachineData} (hm0 : Match env body d)
    (hm : Match env S d') (hS : S.regs = body.regs) : ∀ r, reg d' r = reg d r := fun r ↦ by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (body_some r)
  exact Match.reg_eq hm0 hm hv (by unfold SState.reg at hv ⊢; rw [hS]; exact hv)

theorem al_trunc (x : BitVec 64) : (UnOp.apply .trunc .W32 x).toNat % 256 = x.toNat % 256 := by
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth]
  show x.toNat % 2 ^ 32 % 2 ^ 64 % 256 = _
  omega

theorem cAl_eval [Kraken.Labels] (env : Env) :
    cAl.eval env = decide ((env.regs .rax).toNat % 256 = 0) := by
  simp only [SBool.eval, Sym.eval]
  exact testAl_eq _

theorem okWord_toNat (b : Bool) : (okWord b).toNat = if b then 1 else 0 := by
  cases b <;> rfl

/-- A block's label is its address. -/
theorem label_of_infix [Host] {F bl : List Directive} {k j : Nat} {l : Label} (hp : Placed F k)
    (hb : bl.IsInfixAt F j) (h0 : bl[0]? = some (.label l)) :
    Kraken.Labels.label! l = Host.addrOf (k + j) := by
  apply hp.label
  cases bl with
  | nil => simp at h0
  | cons x xs =>
    have h := (List.IsInfixAt.cons hb).1
    rw [h]
    exact h0

/-- The machine state of the body (RSP at `40`) is `body`'s. -/
theorem match_body [Kraken.Labels] {m0 d : MachineData} (hf : Fr m0 8 d) {ret : BitVec 64} :
    Match (argEnv m0 d 2256 24 [] (fun _ ↦ 0) ret) body d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨Frame.rsp_evalA hf.frame, trivial⟩ trivial trivial trivial

section
variable [Kraken.Labels] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {ba : BasisAddrs} {b : BasisW}
  {w : WhirStateW} {rounds : Array EW} {m0 : MachineData}

namespace Ctx

variable (c : Ctx a s level ba b w rounds m0)
include c

/-- Stack and query/transcript writes preserve the loader's slots. -/
theorem got_bytes {d : MachineData} {o : Nat} (hf : Fr m0 o d) :
    ∀ l ∈ ["memcpy", "memset"], ∀ i < 8,
      d.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
        m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := by
  have hg := c.got.areas (areas' := [(tA m0, tstateBytes), (pA m0, whirBytes)])
    (by intro ar har; simp only [List.mem_cons, List.not_mem_nil, or_false] at har; rcases har with rfl | rfl <;> simp)
  apply NativeRustcVmX64.GotAt.unchanged_vm hg c.stack
  · intro ar har
    simp only [List.mem_cons, List.not_mem_nil, or_false] at har
    rcases har with rfl | rfl
    · exact c.ts.footprint.1.2
    · exact c.pout.1.2.1
  · intro q hq
    apply hf.same q
    rintro (hs | hp | ht)
    · exact hq (.inl hs)
    · exact hq (.inr ⟨(pA m0, whirBytes), by simp,
        hp⟩)
    · exact hq (.inr ⟨(tA m0, tstateBytes), by simp, ht⟩)

/-- Transport the loader slots to a callee's contained stack and protected areas. -/
theorem got_call {d : MachineData} {o N : Nat} (hf : Fr m0 o d) (ho : o ≤ 2256)
    (hle : 2256 - o + N ≤ finalLevelStack) {areas : List (BitVec 64 × Nat)}
    {symbols : List Label} (hlabels : symbols.Sublist ["memcpy", "memset"])
    (hcover : ∀ ar ∈ areas, ∃ b ∈ (stackBelow m0 finalLevelStack, finalLevelStack + 8) ::
      ([(tA m0, tstateBytes), (a.addr, a.size), (pA m0, whirBytes),
        (rspOf m0 + 8#64, 24)] ++ rodataAreas),
      b.1.toNat ≤ ar.1.toNat ∧ ar.1.toNat + ar.2 ≤ b.1.toNat + b.2) :
    GotAt d N areas symbols := by
  have g := c.geo
  have hsp : (rspOf d).toNat = (rspOf m0).toNat - 2256 + o := by
    rw [hf.frame.sp]
    exact c.loc_toNat (by omega)
  have hd : (stackBelow d N).toNat = (rspOf m0).toNat - 2256 + o - N := by
    rw [stackBelow_toNat (by rw [hsp]; rw [stack_eq] at hle; have := g.hN; omega), hsp]
  apply NativeRustcVmX64.GotAt.callee (c.got.symbols hlabels)
    (fun l hl i hi => c.got_bytes hf l (hlabels.subset hl) i hi) _ _ hcover <;>
    rw [hd, c.stk_toNat] <;> have := g.hN <;> rw [stack_eq] at * <;> omega

/-- Local buffers are protected by the caller's stack separation. -/
theorem got_loc {areas : List (BitVec 64 × Nat)} {j n : Nat} (hj : j < 2288)
    (hn : j + n ≤ 2264) :
    ∃ b ∈ (stackBelow m0 finalLevelStack, finalLevelStack + 8) :: areas,
      b.1.toNat ≤ (loc m0 j).toNat ∧ (loc m0 j).toNat + n ≤ b.1.toNat + b.2 := by
  have hN := c.geo.hN
  refine ⟨(stackBelow m0 finalLevelStack, finalLevelStack + 8), by simp, ?_, ?_⟩
  · change (stackBelow m0 finalLevelStack).toNat ≤ (loc m0 j).toNat
    rw [c.stk_toNat, c.loc_toNat hj]
    omega
  · change (loc m0 j).toNat + n ≤
      (stackBelow m0 finalLevelStack).toNat + (finalLevelStack + 8)
    rw [c.stk_toNat, c.loc_toNat hj, stack_eq]
    omega

omit c in
/-- Round constants are among the caller's read-only inputs. -/
theorem got_rc (_c : Ctx a s level ba b w rounds m0) :
    ∃ b ∈ (stackBelow m0 finalLevelStack, finalLevelStack + 8) ::
      ([(tA m0, tstateBytes), (a.addr, a.size), (pA m0, whirBytes),
        (rspOf m0 + 8#64, 24)] ++ rodataAreas),
      b.1.toNat ≤ rcAddr.toNat ∧ rcAddr.toNat + 192 ≤ b.1.toNat + b.2 := by
  have hrc : (rcAddr, 192) ∈ rodataAreas := by
    change (rodataAddr .keccakRC, NativeRustcVm.Data.Item.bytes .keccakRC |>.length) ∈ rodataAreas
    exact List.mem_map.mpr ⟨.keccakRC, by decide, rfl⟩
  exact ⟨(rcAddr, 192), by simp [hrc], le_rfl, le_rfl⟩

end Ctx

omit [Kraken.Labels] in
/-- The frame's changes are the contract's. -/
theorem changes_of {m0 d : MachineData} (hs : Sm m0 d) :
    ChangesIn m0 d finalLevelStack [⟨pA m0, whirBytes⟩, ⟨tA m0, tstateBytes⟩] :=
  NativeRustcVm.SameOutside.mono hs fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact Or.inr hq
    · exact Or.inl ⟨_, List.mem_cons_self,
        hq⟩
    · exact Or.inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hq⟩

end


variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {ba : BasisAddrs} {b : BasisW}
  {w : WhirStateW} {rounds : Array EW} {m0 : MachineData} {k : Nat}

/-- **A `bool` tested**: AL `0` goes to `l`, else to the next block; nothing else changes. -/
theorem test_spec (hp : Placed code k) (c : Ctx a s level ba b w rounds m0) {bl : List Directive}
    {j : Nat} (hb : bl.IsInfixAt code j) (hlen : bl.length = 2) {l : Label}
    (hx : exec bl body = some (after bl body, .cond cAl l))
    (hok : (after bl body).mem = [] ∧ (after bl body).regs = body.regs) {st : MachineState}
    (hf : Fr m0 8 st.data) (hpc : st.pc = Host.addrOf (k + j)) {x : Bool}
    (hal : (reg st.data .rax).toNat % 256 = (okWord x).toNat) :
    Eventually (step1 Host.exe) (fun st' ↦ (∀ r, reg st'.data r = reg st.data r) ∧
      st'.data.dmem = st.data.dmem ∧
      st'.pc = if x then Host.addrOf (k + j + 2) else Kraken.Labels.label! l) st := by
  have hwf := c.wf0 hf.frame.kept (ret := 0)
  have hm := match_body hf (ret := 0)
  refine exec_at (infix_of hb (by intro h; rw [h] at hlen; cases hlen) hp) hx hwf nofun hpc hm
    fun st' hm' hpc' ↦ .done _ ⟨regs_same hm hm' hok.2, hm'.dmem_eq hwf hok.1, ?_⟩
  simp only [PcOk, cAl_eval] at hpc'
  have h' : ((argEnv m0 st.data 2256 24 []).regs .rax).toNat % 256 = (okWord x).toNat := hal
  rw [hpc', hlen, h']
  cases x <;> rfl

/-- **A block without writes or register changes** ending in a conditional branch. -/
theorem cond_spec (hp : Placed code k) (c : Ctx a s level ba b w rounds m0) {bl : List Directive}
    {j : Nat} (hb : bl.IsInfixAt code j) (hne : bl ≠ []) {l : Label} {cnd : SBool}
    (hx : exec bl body = some (after bl body, .cond cnd l))
    (hok : (after bl body).mem = [] ∧ (after bl body).regs = body.regs) {st : MachineState}
    (hf : Fr m0 8 st.data) (hpc : st.pc = Host.addrOf (k + j)) :
    Eventually (step1 Host.exe) (fun st' ↦ (∀ r, reg st'.data r = reg st.data r) ∧
      st'.data.dmem = st.data.dmem ∧
      st'.pc = if cnd.eval (argEnv m0 st.data 2256 24 [] (fun _ ↦ 0) 0) then Kraken.Labels.label! l
        else Host.addrOf (k + j + bl.length)) st := by
  have hwf := c.wf0 hf.frame.kept (ret := 0)
  have hm := match_body hf (ret := 0)
  exact exec_at (infix_of hb hne hp) hx hwf nofun hpc hm
    fun st' hm' hpc' ↦ .done _ ⟨regs_same hm hm' hok.2, hm'.dmem_eq hwf hok.1, hpc'⟩

/-- The epilogue returns the verdict in R15B and restores the saved registers. -/
theorem exit_spec (hp : Placed code k) (c : Ctx a s level ba b w rounds m0) {st : MachineState}
    (hf : Fr m0 8 st.data) (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.FinalLevel.b42Offset)) :
    Eventually (step1 Host.exe)
      (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
        boolRet st'.data = (reg st.data .r15).toNat % 256 ∧ st'.data.dmem = st.data.dmem ∧
        Saved m0 st'.data) st := by
  have hwf := c.wf0 hf.frame.kept (ret := 0)
  have hm := match_body hf (ret := 0)
  refine exec_at (infix_of b42_in_code (by simp [b42]) hp) exit_b42 hwf nofun hpc hm
    fun st' hm' hpc' ↦ ?_
  obtain ⟨hepi, hmem, hrax⟩ := ok_b42
  obtain ⟨hsv, hrsp⟩ := Frame.epilogueA hf.frame hwf hm' hepi
  simp only [PcOk, Sym.eval] at hpc'
  refine .done _ ⟨hpc'.trans (Frame.load_retA hf.frame c.stack (by rw [stack_eq]; omega)), hrsp,
    ?_, hm'.dmem_eq hwf hmem, hsv⟩
  rw [boolRet, show reg st'.data .rax = _ from hm'.regs .rax _ hrax]
  exact al_trunc _

/-- Rejection clears R15D before entering the shared epilogue. -/
theorem fail_spec (hp : Placed code k) (c : Ctx a s level ba b w rounds m0) {st : MachineState}
    (hf : Fr m0 8 st.data) (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.FinalLevel.b41Offset)) :
    Eventually (step1 Host.exe)
      (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
        boolRet st'.data = 0 ∧ st'.data.dmem = st.data.dmem ∧ Saved m0 st'.data) st := by
  have hwf := c.wf0 hf.frame.kept (ret := 0)
  have hm := match_body hf (ret := 0)
  refine exec_at (infix_of b41_in_code (by simp [b41]) hp) exit_b41 hwf nofun hpc hm
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid, hmem, hrax⟩ := ok_b41
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmem
  have hf1 : Fr m0 8 st1.data :=
    ⟨Frame.of_blockA hf.frame hwf hm1 hmid slots_le, by rw [Sm, hd]; exact hf.same⟩
  have h0 : reg st1.data .r15 = 0 := hm1.regs .r15 _ hrax
  simp only [PcOk] at hpc1
  exact Eventually.mono (exit_spec hp c hf1 hpc1) fun st' ⟨h1, h2, h3, h4, h5⟩ ↦
    ⟨h1, h2, (by rw [h3, h0]; rfl), h4.trans hd, h5⟩

/-- **The postcondition** from the exit at `NativeRustcVmX64.Vm.FinalLevel.label_26`, AL the verdict. -/
theorem post42 (hp : Placed code k) (c : Ctx a s level ba b w rounds m0) {st : MachineState}
    (hf : Fr m0 8 st.data) (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.FinalLevel.b42Offset))
    (hal : (reg st.data .r15).toNat % 256 =
      (okWord (runF level b w rounds m0 s).isSome).toNat)
    (hnext : NextAt st.data.dmem (tA m0) a (runF level b w rounds m0 s)) :
    Eventually (step1 Host.exe) (Goal a s level b w rounds m0) st :=
  Eventually.mono (exit_spec hp c hf hpc) fun st' ⟨h1, h2, h3, h4, h5⟩ ↦
    ⟨h1, h2, (by show boolRet st'.data = _; rw [h3, hal]), (by rw [h4]; exact hnext),
      (by unfold ChangesIn; rw [h4]; exact changes_of hf.same), h5⟩

/-- **A rejection** with RAX's low byte `0` at `NativeRustcVmX64.Vm.FinalLevel.label_26`. -/
theorem none42 (hp : Placed code k) (c : Ctx a s level ba b w rounds m0) {st : MachineState}
    (hf : Fr m0 8 st.data) (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.FinalLevel.b42Offset))
    (h0 : (reg st.data .r15).toNat % 256 = 0) (hnone : runF level b w rounds m0 s = none) :
    Eventually (step1 Host.exe) (Goal a s level b w rounds m0) st :=
  post42 hp c hf hpc (by rw [h0, hnone]; rfl) (by rw [hnone]; intro _ _ h; cases h)

/-- **A rejection** at `NativeRustcVmX64.Vm.FinalLevel.label_25`. -/
theorem none41 (hp : Placed code k) (c : Ctx a s level ba b w rounds m0) {st : MachineState}
    (hf : Fr m0 8 st.data) (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.FinalLevel.b41Offset))
    (hnone : runF level b w rounds m0 s = none) :
    Eventually (step1 Host.exe) (Goal a s level b w rounds m0) st :=
  Eventually.mono (fail_spec hp c hf hpc) fun st' ⟨h1, h2, h3, h4, h5⟩ ↦ by
    simp only [runF] at hnone
    exact ⟨h1, h2, (by show boolRet st'.data = _; rw [h3, hnone]; rfl),
      (by rw [hnone]; intro _ _ h; cases h),
      (by unfold ChangesIn; rw [h4]; exact changes_of hf.same), h5⟩

/-- `NativeRustcVmX64.Vm.FinalLevel.label_25`'s address. -/
theorem l25 (hp : Placed code k) : Kraken.Labels.label! NativeRustcVmX64.Vm.FinalLevel.label_25 = Host.addrOf (k + NativeRustcVmX64.Vm.FinalLevel.b41Offset) :=
  label_of_infix hp b41_in_code rfl

/-- `NativeRustcVmX64.Vm.FinalLevel.label_26`'s address. -/
theorem l26 (hp : Placed code k) : Kraken.Labels.label! NativeRustcVmX64.Vm.FinalLevel.label_26 = Host.addrOf (k + NativeRustcVmX64.Vm.FinalLevel.b42Offset) :=
  label_of_infix hp b42_in_code rfl


end
end NativeRustcVmX64.Whir.Levels.FL
