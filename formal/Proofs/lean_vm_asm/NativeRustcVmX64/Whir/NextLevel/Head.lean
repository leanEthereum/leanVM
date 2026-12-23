module

public import NativeRustcVmX64.Whir.NextLevel.Facts
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadCommitment.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateSampleChallenges.Names
public import NativeRustcVmX64.Whir.GlueLevel.Mem
import NativeVm.Equiv.Transcript

namespace NativeRustcVmX64.Whir.Levels.NL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Transcript NativeRustcVmX64.Whir NativeRustcVmX64.Whir.Levels
open NativeRustcVmX64.Vm.NextLevel LeanVM.Parameters

public section

abbrev envNL (m d : MachineData) (rest : List (BitVec 64 × Nat) := []) (ret : BitVec 64 := 0) :=
  argEnv m d 256 24 rest (fun _ ↦ 0) ret

theorem nlSlots : ∀ p ∈ slots, p.1 + 8 ≤ 256 := by native_decide

theorem nlSlotCS : ∀ p ∈ slots, calleeSaved p.2 = true := by native_decide

section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m d : MachineData}

theorem PrefixInput.frame_base (c : PrefixInput a s level w m) :
    (prefixFrame m).toNat = (rspOf m).toNat - 256 :=
  stackBelow_toNat ((by decide : 256 ≤ nextLevelStack).trans c.stack.1)

theorem PrefixInput.args_base (c : PrefixInput a s level w m) :
    (rspOf m + 8#64).toNat = (rspOf m).toNat + 8 := by
  have hn := c.args.2
  rw [BitVec.toNat_add]
  change ((rspOf m).toNat + 8) % 2 ^ 64 = _
  omega

theorem PrefixInput.region (c : PrefixInput a s level w m) (hk : Kept m.dmem d.dmem) :
    NativeRustcVm.Mapped d.dmem (prefixFrame m) 288 ∧ NativeRustcVm.NoWrap (prefixFrame m) 288 := by
  have hFrame := frame_mapped c.stack (by decide : 256 ≤ nextLevelStack)
  have hbot := c.frame_base
  have htop := c.args_base
  have hn := c.args.2
  have hs : 256 ≤ (rspOf m).toNat := (by decide : 256 ≤ nextLevelStack).trans c.stack.1
  refine ⟨fun i hi ↦ hk _ ?_, ?_⟩
  · by_cases h : i < 264
    · exact hFrame i h
    · have he : prefixFrame m + BitVec.ofNat 64 i = rspOf m + 8#64 + BitVec.ofNat 64 (i - 264) := by
        apply BitVec.eq_of_toNat_eq
        rw [NativeRustcVm.toNat_add_ofNat (by omega), NativeRustcVm.toNat_add_ofNat (by omega), hbot, htop]
        omega
      rw [he]
      exact c.args.1 _ (by omega)
  · show (prefixFrame m).toNat + 288 ≤ 2 ^ 64
    omega

theorem PrefixInput.wf (c : PrefixInput a s level w m) (hk : Kept m.dmem d.dmem) {ret : BitVec 64} :
    (envNL m d [] ret).WF := argEnv_wf (c.region hk) (by simp) (List.pairwise_singleton _ _)

theorem PrefixInput.wfWork (c : PrefixInput a s level w m) (hk : Kept m.dmem d.dmem)
    {o n : Nat} (h : o + n ≤ whirBytes) (hn : 0 < n) {ret : BitVec 64} :
    (envNL m d [(off (stackArg m 2) o, n)] ret).WF := by
  have ho := c.workOut
  have hF := c.frame_base
  have hA := c.args_base
  have hN : 256 ≤ (rspOf m).toNat := (by decide : 256 ≤ nextLevelStack).trans c.stack.1
  have hapart := Transcript.apart_frame ho.2.2.2.2.1 c.stack.1 (by decide : 256 ≤ nextLevelStack)
  have hargs : (rspOf m + 8#64).toNat + 24 ≤ 2 ^ 64 := by rw [hA]; exact c.args.2
  have hfull : NativeRustcVm.Apart (prefixFrame m) 288 (stackArg m 2) whirBytes := by
    change (prefixFrame m).toNat + 288 ≤ (stackArg m 2).toNat ∨
      (stackArg m 2).toNat + whirBytes ≤ (prefixFrame m).toNat
    change (stackArg m 2).toNat + whirBytes ≤ (prefixFrame m).toNat ∨
      (prefixFrame m).toNat + 264 ≤ (stackArg m 2).toNat at hapart
    have harg := c.argW
    change (rspOf m + 8#64).toNat + 24 ≤ (stackArg m 2).toNat ∨
      (stackArg m 2).toNat + whirBytes ≤ (rspOf m + 8#64).toNat at harg
    omega
  have hno : (stackArg m 2).toNat + whirBytes ≤ 2 ^ 64 := ho.2.1
  have haddr : (off (stackArg m 2) o).toNat = (stackArg m 2).toNat + o := toNat_off (by omega)
  have hsub : NativeRustcVm.Apart (prefixFrame m) 288 (off (stackArg m 2) o) n :=
    NativeRustcVm.Apart.mono_right hfull (by omega) (by omega)
  refine argEnv_wf (c.region hk) ?_ (List.pairwise_pair.mpr hsub)
  intro x hx
  rw [List.mem_singleton] at hx
  subst x
  refine ⟨fun i hi ↦ hk _ ?_, NativeRustcVm.NoWrap.sub ho.2.1 h⟩
  rw [off_add]
  exact ho.1 _ (by omega)

/-- The prologue and every later call leave the incoming stack arguments unchanged. -/
theorem PrefixInput.arg (c : PrefixInput a s level w m) {i : Nat} (hi : i < 3)
    (hs : SameOutside m.dmem d.dmem (fun p ↦ prefixOut m w p ∨ InRange (stackBelow m nextLevelStack) nextLevelStack p)) :
    NativeRustcVm.WordAt d.dmem (rspOf m + BitVec.ofNat 64 (8 + 8 * i)) (UInt64.ofBitVec (stackArg m i)) := by
  have hn := c.args.2
  have ha := c.args_base
  have hN := c.stack.1
  have hq : NativeRustcVm.Mapped m.dmem (rspOf m + BitVec.ofNat 64 (8 + 8 * i)) 8 := by
    intro j hj
    rw [show rspOf m + BitVec.ofNat 64 (8 + 8 * i) + BitVec.ofNat 64 j =
      (rspOf m + 8#64) + BitVec.ofNat 64 (8 * i + j) from by rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]]
    exact c.args.1 _ (by omega)
  have hWord := NativeRustcVm.wordAt_of_mapped hq
  change NativeRustcVm.WordAt m.dmem _ (UInt64.ofBitVec (stackArg m i)) at hWord
  refine NativeRustcVm.BytesAt.of_sameOutside hWord hs fun j hj hwr ↦ ?_
  rw [NativeRustcVm.length_wordBytes] at hj
  have he : rspOf m + BitVec.ofNat 64 (8 + 8 * i) + BitVec.ofNat 64 j =
      (rspOf m + 8#64) + BitVec.ofNat 64 (8 * i + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  rw [he] at hwr
  have hin : InRange (rspOf m + 8#64) 24 ((rspOf m + 8#64) + BitVec.ofNat 64 (8 * i + j)) :=
    inRange_off_self (by omega) (by omega)
  have hnarg : NativeRustcVm.NoWrap (rspOf m + 8#64) 24 := by show _ ≤ _; rw [ha]; exact hn
  rcases hwr with (hw | ht) | hf
  · exact not_inRange_of_apart c.argW hnarg c.workOut.2.1 hin (c.pending_range hw)
  · exact not_inRange_of_apart c.argT hnarg c.ts.footprint.1.2 hin ht
  · rw [Sym.inRange_iff (NativeRustcVm.NoWrap.mono (noWrap_stackBelow c.stack) (by omega)),
      stackBelow_toNat hN, toNat_off (by omega), ha] at hf
    omega

theorem nlMatch (h : PrefixBody m w d) {ret : BitVec 64} : Match (envNL m d [] ret) body d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨Frame.rsp_evalA h.fr, trivial⟩ trivial trivial trivial

end

section
variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m : MachineData} {alphas : Array EW} {k : Nat}

/-- All prefix rejections use the same zero verdict and epilogue. -/
theorem prefixReject13 (hp : Placed code k) (c : PrefixInput a s level w m) {st : MachineState}
    (hpc : st.pc = Labels.label label_13) (hb : PrefixBody m w st.data)
    (hz : reg st.data .r14 = 0#64) (hm : prefixRun m s level w alphas = none) :
    Eventually (step1 Host.exe) (PrefixGoal a s level w alphas m) st := by
  have hwf := c.wf (ret := 0) hb.fr.kept
  refine exec_at (infix_of b20_in_code (by native_decide) hp) run_b20 hwf nofun
    (hpc.trans (hp.label label_13_at)) (nlMatch hb) fun d hd hret ↦ .done _ ?_
  have hs : Match (envNL m st.data) (after b20 body) d.data := after_eq run_b20 ▸ hd
  obtain ⟨hsv, hsp⟩ := Frame.epilogueA hb.fr hwf hs (by native_decide)
  have hend : d.data.dmem = st.data.dmem := hs.dmem_eq hwf (by native_decide)
  have ha : reg d.data .rax = UnOp.apply .trunc .W32 (reg st.data .r14) :=
    hs.regs _ (.un .trunc .W32 (.reg .r14)) (by native_decide)
  refine ⟨hret.trans (Frame.load_retA hb.fr c.stack (by native_decide)), hsp, ?_, ?_, ?_, ?_, hsv⟩
  · change OkAl d.data (prefixRun m s level w alphas).isSome
    rw [hm]
    change (reg d.data .rax).toNat % 256 = 0
    rw [ha, hz]
    rfl
  · change NextAt d.data.dmem (reg m .rdi) a (prefixRun m s level w alphas)
    rw [hm]; intro _ _ he; cases he
  · intro w' s' h'
    change prefixRun m s level w alphas = some (w', s') at h'
    rw [hm] at h'; cases h'
  · rw [show ChangesIn m d.data nextLevelStack _ = ChangesIn m st.data nextLevelStack _ from by
      unfold ChangesIn; rw [hend]]
    exact c.changes hb.same

theorem prefixReject (hp : Placed code k) (c : PrefixInput a s level w m) {st : MachineState}
    (hpc : st.pc = Labels.label label_12) (hb : PrefixBody m w st.data)
    (hm : prefixRun m s level w alphas = none) :
    Eventually (step1 Host.exe) (PrefixGoal a s level w alphas m) st := by
  have hwf := c.wf (ret := 0) hb.fr.kept
  refine exec_at (infix_of b19_in_code (by native_decide) hp) run_b19 hwf nofun
    (hpc.trans (hp.label label_12_at)) (nlMatch hb) fun d hd hnext ↦ ?_
  have hs : Match (envNL m st.data) (after b19 body) d.data := after_eq run_b19 ▸ hd
  have hdmem : d.data.dmem = st.data.dmem := hs.dmem_eq hwf (by native_decide)
  have hf := Frame.of_blockA hb.fr hwf hs (o' := 8) (by native_decide) nlSlots
  have hz : reg d.data .r14 = 0#64 := hs.regs _ (.lit 0) (by native_decide)
  simp only [PcOk] at hnext
  rw [Nat.add_assoc, b19_next] at hnext
  exact prefixReject13 hp c (hnext.trans (hp.label label_13_at).symm)
    ⟨hf, fun p hp ↦ by rw [hdmem]; exact hb.same p hp⟩ hz hm

end
end
end NativeRustcVmX64.Whir.Levels.NL

namespace NativeRustcVmX64.Whir.Levels.NL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Transcript NativeRustcVmX64.Whir NativeRustcVmX64.Whir.Levels
open NativeRustcVmX64.Vm.NextLevel LeanVM.Parameters

@[expose] public section
def zeroAL : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)

structure PrefixRegs (m d : MachineData) : Prop where
  index : reg d .rbx = reg m .rsi
  transcript : reg d .r15 = reg m .rdi
  rate : reg d .r13 = reg m .rdx
  count : reg d .r12 = reg m .rcx
  mu : reg d .rbp = stackArg m 1
end

public section
variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m : MachineData} {alphas : Array EW} {k : Nat}

omit [Host] in
theorem PrefixRegs.keep {d d' : MachineData} (h : PrefixRegs m d)
    (hk : ∀ r, calleeSaved r = true → reg d' r = reg d r) : PrefixRegs m d' :=
  ⟨(hk _ rfl).trans h.index, (hk _ rfl).trans h.transcript, (hk _ rfl).trans h.rate,
    (hk _ rfl).trans h.count, (hk _ rfl).trans h.mu⟩

theorem nlQuiet (c : PrefixInput a s level w m) (hp : Placed code k)
    {b : List Directive} {j : Nat} (hb : b.IsInfixAt code j) (hne : b ≠ []) {S : SState} {x : Exit}
    (hx : exec b body = some (S, x)) (nf : ∀ l, x ≠ .call l)
    (hmid : MidOk 256 8 slots S = true) (hmem : S.mem = []) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + j)) (hf : PrefixBody m w st.data) {R : MachineState → Prop}
    (cont : ∀ st', Match (envNL m st.data) S st'.data →
      PcOk (envNL m st.data) x (Host.addrOf (k + j + b.length)) st' →
      PrefixBody m w st'.data → st'.data.dmem = st.data.dmem → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hwf := c.wf (ret := 0) hf.fr.kept
  refine exec_at (infix_of hb hne hp) hx hwf (fun l h ↦ False.elim (nf l h)) hpc (nlMatch hf)
    fun d hm hpc' ↦ ?_
  have hd : d.data.dmem = st.data.dmem := hm.dmem_eq hwf hmem
  exact cont d hm hpc' ⟨Frame.of_blockA hf.fr hwf hm hmid nlSlots, fun p hp ↦ by
    rw [hd]; exact hf.same p hp⟩ hd

theorem zeroAL_eval {d : MachineData} {b : Bool} (h : OkAl d b)
    {ret : BitVec 64} : zeroAL.eval (envNL m d [] ret) = !b := by
  simp only [zeroAL, SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, BitVec.and_self]
  change ((low .W8 (ext .W8 (low .W8 (reg d .rax)))) == 0#8) = !b
  rw [Bool.eq_iff_iff, beq_iff_eq, ← BitVec.toNat_inj, toNat_low, toNat_ext, toNat_low]
  change (boolRet d % 256 = 0) ↔ _
  rw [show boolRet d = (okWord b).toNat from h]
  cases b <;> native_decide

theorem prefixCommitOpen {s' : TState} (c : PrefixInput a s level w m)
    (hr : (nlCommit m).run s = some ((), s')) : OpenOk a s' := by
  unfold nlCommit at hr
  rw [NativeVm.Equiv.readCommitment_run] at hr
  rcases hd : readDigest.run s with _ | ⟨digest, t⟩ <;> rw [hd] at hr
  · cases hr
  cases hr
  refine ⟨fun r hmem ↦ ?_, c.narrow.2⟩
  rcases Array.mem_push.mp hmem with he | rfl
  · rw [NativeVm.Math.KeepsRoots.readDigest.keeps _ _ _ hd] at he
    exact c.narrow.1 r he
  · exact c.width

omit [Host] in
private theorem width_eval (x : BitVec 64) (hw : 3 * 2 ^ x.toNat ≤ maxLeafWords) :
    (BinOp.apply .shl .W64 3#64 (UnOp.apply .trunc .W32 x)).toNat = 3 * 2 ^ x.toNat := by
  have hx : x.toNat < 64 := by
    by_contra hn
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 64 ≤ x.toNat by omega)
    have : maxLeafWords < 2 ^ 64 := by native_decide
    omega
  have hv : 3 * 2 ^ x.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hw (by native_decide)
  have hs : shiftCount .W64 (UnOp.apply .trunc .W32 x) = x.toNat := by
    simp only [shiftCount, shiftMask, toNat_low, UnOp.apply, toNat_ext, Width.bits]
    rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 8)]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 6) hx
  simp only [BinOp.apply, low_W64, ext_W64, hs, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt hv

omit [Host] in
private theorem height_eval (x y z : BitVec 64) (hx : x.toNat ≤ 30) (hz : z.toNat < 64) :
    (z + (if (!x.ult y) = true then x - y else 0#64)).toNat = x.toNat - y.toNat + z.toNat := by
  by_cases h : x.toNat < y.toNat
  · simp [BitVec.ult, h, Nat.sub_eq_zero_of_le (Nat.le_of_lt h)]
  · have hs : y ≤ x := by rw [BitVec.le_def]; omega
    simp only [BitVec.ult, h, decide_false, Bool.not_false, ↓reduceIte, BitVec.toNat_add,
      BitVec.toNat_sub_of_le hs]
    omega

private def widthSym : Sym := .bin .shl .W64 (.lit 3) (.un .trunc .W32 (.reg .r8))
private def heightSym : Sym := .bin .add .W64 (.reg .r9)
  (.ite (SBool.cmp .ult .W64 (.load 0 272 8) (.reg .r8)).not
    (.bin .sub .W64 (.load 0 272 8) (.reg .r8)) (.lit 0))

/-- The first call uses the saturating height and the full cubic row width. Its failure returns
directly through the epilogue; success reaches the pending-record checks. -/
theorem prefixCommit (hp : Placed code k) (c : PrefixInput a s level w m)
    (hrc : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateReadCommitment.entryLabel)
      (ReadCommitmentPre a s) (ReadCommitmentPost a s)) {R : MachineState → Prop}
    (reject : ∀ st, PrefixGoal a s level w alphas m st → R st)
    (cont : ∀ st s₁, st.pc = Host.addrOf (k + b2Offset) → PrefixBody m w st.data →
      PrefixRegs m st.data → reg st.data .r14 = 0#64 → TStateAt st.data.dmem (reg m .rdi) a s₁ →
      OpenOk a s₁ → (nlCommit m).run s = some ((), s₁) → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Labels.label entryLabel⟩ := by
  let ret := Host.addrOf (k + b0Offset + b0.length)
  let env := envNL m m [] ret.toBitVec
  have hwf : env.WF := c.wf (fun _ h ↦ h)
  have hm : Match env t0 m := match_ofMachine ⟨rfl, trivial⟩ ⟨match_rspA, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b0_in_code (by native_decide) hp) run_b0 hwf (fun _ _ ↦ rfl)
    (hp.label entry_at) hm fun d hd hpc ↦ ?_
  have hs : Match env (after b0 t0) d.data := after_eq run_b0 ▸ hd
  have hf : Transcript.Frame m 256 slots 0 d.data :=
    Frame.of_prologueA Frame.entry hwf hs (by native_decide) nlSlots nlSlotCS
  have hW : ∀ x ∈ (after b0 t0).mem, x.r = 0 ∧ x.off + x.n ≤ 256 := by native_decide
  have hsame : SameOutside m.dmem d.data.dmem (InRange (prefixFrame m) 256) :=
    sameOutside_low hwf hs (r := 0) rfl (by native_decide) hW
  have ctx := c.context
  have hcall : PrefixCall m w a s d.data :=
    ⟨hf, SameOutside.mono hsame fun _ hh ↦ .inr (ctx.frame_stack hh),
      ctx.ts_frame (hs.kept hwf) (by native_decide) hsame c.ts⟩
  have hload : env.load 0 272 8 = stackArg m 1 := by
    have hh := c.arg (d := m) (i := 1) (by native_decide) (fun _ _ ↦ rfl)
    have he := load_argA (F := 256) (A := 24) (d := m) (rest := []) (vars := fun _ ↦ 0)
      (ret := ret.toBitVec) hh
    simpa only [UInt64.toBitVec_ofBitVec] using he
  have hrdi : reg d.data .rdi = reg m .rdi := hs.regs _ (.reg .rdi) (by native_decide)
  have hregs : PrefixRegs m d.data :=
    ⟨hs.regs _ (.reg .rsi) (by native_decide), hs.regs _ (.reg .rdi) (by native_decide),
      hs.regs _ (.reg .rdx) (by native_decide), hs.regs _ (.reg .rcx) (by native_decide),
      (hs.regs _ (.load 0 272 8) (by native_decide)).trans hload⟩
  have hg : (heightSym.eval env).toNat = nlHeight m := by
    simp only [heightSym, Sym.eval, SBool.eval, CmpOp.apply, low_W64, BinOp.apply, ext_W64, hload]
    exact height_eval _ _ _ c.mu c.nextRate
  have hw : (widthSym.eval env).toNat = nlWidth m := width_eval _ c.width
  have hrsi : (reg d.data .rsi).toNat = nlHeight m :=
    (congrArg BitVec.toNat (hs.regs _ heightSym (by native_decide))).trans hg
  have hrdx : (reg d.data .rdx).toNat = nlWidth m :=
    (congrArg BitVec.toNat (hs.regs _ widthSym (by native_decide))).trans hw
  have hrcx : (reg d.data .rcx).toNat = nlWidth m :=
    (congrArg BitVec.toNat (hs.regs _ widthSym (by native_decide))).trans hw
  have hzero : reg d.data .r14 = 0#64 := hs.regs _ (.lit 0) (by native_decide)
  have hle : 256 + readCommitmentStack ≤ nextLevelStack := by native_decide
  refine call0 ctx hcall.fr hcall.same nlSlots hle (hrc a s) (Lf := fun _ ↦ False)
    (fun d' hq ↦ ⟨hq.2.2.2, SameOutside.mono hq.2.2.1 fun p hh ↦ ?_⟩)
    (fun _ h ↦ h.elim) (fun _ _ _ _ h ↦ h) hpc ?_ fun e hpc' hb hq _ ↦ ?_
  · exact hh.elim (fun ht ↦ .inr (.inr (.inr (hrdi ▸ ht)))) .inl
  · unfold ReadCommitmentPre
    rw [hrdi]
    exact ⟨ctx.stackOk hf.kept hcall.sp hle, ctx.rcAt hcall.same hcall.sp hle, hcall.ts,
      ctx.tstateOk hcall.sp hle, c.roots,
      ctx.got_callee hcall.same hcall.sp hle (fun ar har ↦ ⟨ar, by simp [har], le_rfl, le_rfl⟩)⟩
  · obtain ⟨hal, hnext, _, hsv⟩ := hq
    have hAl : OkAl e.data ((nlCommit m).run s).isSome := by rwa [hrsi, hrdx, hrcx] at hal
    have hn : NextAt e.data.dmem (reg m .rdi) a ((nlCommit m).run s) := by
      rwa [hrdi, hrsi, hrdx, hrcx] at hnext
    have hpc1 : e.pc = Host.addrOf (k + b1Offset) := by rwa [Nat.add_assoc, b0_next] at hpc'
    refine nlQuiet c hp b1_in_code (by native_decide) run_b1 (by intro l h; cases h)
      (by native_decide) (by native_decide) hpc1 hb fun f hf hp1 hf' hmem ↦ ?_
    change f.pc = (if zeroAL.eval (envNL m e.data) then Labels.label label_13
      else Host.addrOf (k + b1Offset + b1.length)) at hp1
    rw [zeroAL_eval hAl] at hp1
    rcases hr : (nlCommit m).run s with _ | ⟨⟨⟩, s₁⟩
    · simp [hr] at hp1
      have hzf : reg f.data .r14 = 0#64 :=
        (hf.regs _ (.reg .r14) (by native_decide)).trans ((hsv.1 _ rfl).trans hzero)
      exact Eventually.mono (prefixReject13 hp c hp1 hf' hzf (by rw [prefixRun_eq, hr]; rfl)) reject
    · simp [hr, Nat.add_assoc, b1_next] at hp1
      have hR := hregs.keep hsv.1
      have hkeep : ∀ r, calleeSaved r = true → reg f.data r = reg e.data r := by
        intro r hr
        exact hf.regs _ (.reg r) (by cases r <;> first | contradiction | rfl)
      exact cont f s₁ hp1 hf' (hR.keep hkeep) ((hkeep _ rfl).trans ((hsv.1 _ rfl).trans hzero))
        (hmem ▸ hn () s₁ hr) (prefixCommitOpen c hr) hr

end
end NativeRustcVmX64.Whir.Levels.NL

namespace NativeRustcVmX64.Whir.Levels.NL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Transcript NativeRustcVmX64.Whir NativeRustcVmX64.Whir.Levels
open NativeRustcVmX64.Vm.NextLevel LeanVM.Parameters

public section
section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m d : MachineData}

theorem PrefixInput.work_kept (c : PrefixInput a s level w m)
    (hs : SameOutside m.dmem d.dmem
      (fun p ↦ prefixOut m w p ∨ InRange (stackBelow m nextLevelStack) nextLevelStack p)) :
    WhirAt d.dmem (stackArg m 2) w := by
  have ho := c.workOut
  have hbound := c.pending_bound
  have hn : (stackArg m 2).toNat + whirBytes ≤ 2 ^ 64 := ho.2.1
  apply GlueLevel.state_of_same_prefix c.work
  intro j hj
  change d.dmem.get? (off (stackArg m 2) j) = m.dmem.get? (off (stackArg m 2) j)
  apply hs _
  have hwork : InRange (stackArg m 2) whirBytes (off (stackArg m 2) j) :=
    inRange_off_self (by dsimp [GlueLevel.pos, gluedOff, gluedBytes] at hj hbound; omega) (by omega)
  rintro ((hp | ht) | hf)
  · exact off_not_in (N := whirBytes) hn
      (by dsimp [GlueLevel.pos, gluedOff, gluedBytes] at hj hbound; omega)
      (by dsimp [gluedOff, gluedBytes, whirBytes] at hbound ⊢; omega)
      (Or.inl (by exact hj)) hp
  · exact not_inRange_of_apart ho.2.2.1 ho.2.1 c.ts.footprint.1.2 hwork ht
  · exact not_inRange_of_apart ho.2.2.2.2.1 ho.2.1 (noWrap_stackBelow c.stack) hwork
      (Transcript.inRange_mono hf (by omega))

theorem PrefixInput.outputSub (c : PrefixInput a s level w m) {N o n : Nat}
    (hframe : Transcript.Frame m 256 slots 0 d)
    (hle : 256 + N ≤ nextLevelStack) (hn : o < whirBytes) (ho : o + n ≤ whirBytes) :
    OutOk d (reg m .rdi) a (off (stackArg m 2) o) n N := by
  have hsp : rspOf d = prefixFrame m := by rw [hframe.sp, off_zero]
  have hout := c.workOut
  have hno : (stackArg m 2).toNat + whirBytes ≤ 2 ^ 64 := hout.2.1
  have ha : (off (stackArg m 2) o).toNat = (stackArg m 2).toNat + o := toNat_off (by omega)
  have shrink : ∀ {p z}, Apart (stackArg m 2) whirBytes p z → Apart (off (stackArg m 2) o) n p z :=
    fun h ↦ (NativeRustcVm.Apart.mono_right h.symm (by omega) (by omega)).symm
  refine ⟨fun i hi ↦ hframe.kept _ ?_, NativeRustcVm.NoWrap.sub hout.2.1 ho, shrink hout.2.2.1,
    shrink hout.2.2.2.1, offStack_callee (shrink hout.2.2.2.2.1) c.stack hsp hle,
    shrink hout.2.2.2.2.2⟩
  rw [off_add]
  exact hout.1 _ (by omega)

theorem PrefixInput.gotSub (c : PrefixInput a s level w m) {N : Nat}
    (hsp : rspOf d = prefixFrame m) (hle : 256 + N ≤ nextLevelStack)
    (hs : SameOutside m.dmem d.dmem
      (fun p ↦ prefixOut m w p ∨ InRange (stackBelow m nextLevelStack) nextLevelStack p))
    {rs : List (BitVec 64 × Nat)}
    (hc : ∀ ar ∈ rs, ∃ b ∈ [(reg m .rdi, tstateBytes), (a.addr, a.size), (stackArg m 2, whirBytes),
        (rspOf m + 8#64, 24)] ++ rodataAreas,
      b.1.toNat ≤ ar.1.toNat ∧ ar.1.toNat + ar.2 ≤ b.1.toNat + b.2) : GotAt d N rs ["memcpy"] := by
  have hf := c.frame_base
  have hn := c.stack.1
  have hsb := stackBelow_toNat hn
  have hcal : (stackBelow d N).toNat = (rspOf m).toNat - 256 - N := by
    rw [stackBelow_toNat (by rw [hsp, hf]; omega), hsp, hf]
  refine GotAt.callee (c.got.symbols (by decide : ["memcpy"].Sublist ["memcpy", "memset"]))
    (fun l hl i hi ↦ c.gotBytes hs l (List.mem_cons.mpr (.inl (List.mem_singleton.mp hl))) i hi)
    (by rw [hsb, hcal]; omega) (by rw [hsb, hcal]; omega) ?_
  intro ar har
  obtain ⟨b, hb, hr⟩ := hc ar har
  exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

omit [Labels] in
theorem prefixOpenKeep {α : Type} {step : VM α} (hk : NativeVm.Math.KeepsRoots step)
    {x : α} {s' : TState} (hr : step.run s = some (x, s')) (ho : OpenOk a s) : OpenOk a s' :=
  ⟨by rw [hk.keeps _ _ _ hr]; exact ho.1, ho.2⟩

end

section
variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m : MachineData} {k : Nat}

omit [Host] in
private theorem guard_le {x y : BitVec 64} (h : x.toNat ≤ y.toNat) :
    (!x.ult y && !(x == y)) = false := by
  rcases Nat.lt_or_eq_of_le h with hl | he
  · simp [BitVec.ult, hl]
  · simp [BitVec.eq_of_toNat_eq he]

omit [Host] in
private theorem sample_size {n : Nat} {s s' : TState} {xs : Array EW}
    (h : (sampleChallenges n).run s = some (xs, s')) : xs.size = n := by
  have key : ∀ (l : List Nat) (acc : Array EW) (s s' : TState) (xs : Array EW),
      (l.foldlM (fun acc _ ↦ do pure (acc.push (← sampleChallenge))) acc : VM (Array EW)).run s =
        some (xs, s') → xs.size = acc.size + l.length := by
    intro l
    induction l with
    | nil =>
      intro acc s s' xs h
      simp only [List.foldlM_nil, StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; simp
    | cons x l ih =>
      intro acc s s' xs h
      simp only [List.foldlM_cons, StateT.run_bind, sampleChallenge_run] at h
      have := ih _ _ _ _ h
      simp at this ⊢
      omega
  have := key _ _ _ _ _ h
  simpa using this

private theorem pointCountKeep (c : PrefixInput a s level w m) {d e : MachineData}
    (hsp : rspOf d = prefixFrame m)
    (hs : SameOutside d.dmem e.dmem (fun p ↦
      InRange (off (pendingAddr m w) 40) (24 * nlMu m) p ∨ InRange (reg m .rdi) tstateBytes p ∨
      InRange (stackBelow d sampleChallengesStack) sampleChallengesStack p))
    (hc : NativeRustcVm.WordAt d.dmem (pointRegion m w) (nlMu m).toUInt64) :
    NativeRustcVm.WordAt e.dmem (pointRegion m w) (nlMu m).toUInt64 := by
  have hroom : 24 * nlMu m ≤ 720 := by have := c.mu; unfold stackCap at this; omega
  refine NativeRustcVm.BytesAt.of_sameOutside hc hs fun i hi hh ↦ ?_
  rw [NativeRustcVm.length_wordBytes] at hi
  have hp : InRange (pendingAddr m w) gluedBytes (off (pointRegion m w) i) := by
    rw [off_off]
    exact inRange_off_self (by unfold gluedBytes; omega) (by native_decide)
  have hw := c.pending_range hp
  rcases hh with hP | hT | hS
  · have hmiss : ¬ InRange (off (pendingAddr m w) 40) (24 * nlMu m)
        (off (pendingAddr m w) (32 + i)) :=
      off_not_in (N := gluedBytes) (x := 32 + i) (o := 40) (l := 24 * nlMu m)
        (NativeRustcVm.NoWrap.sub c.workOut.2.1 c.pending_bound) (by unfold gluedBytes; omega)
        (by unfold gluedBytes; omega) (Or.inl (Nat.add_lt_add_left hi 32))
    exact hmiss (by rwa [← off_off (pendingAddr m w) 32 i])
  · exact not_inRange_of_apart c.workOut.2.2.1 c.workOut.2.1 c.ts.footprint.1.2 hw hT
  · have hs' : InRange (stackBelow m nextLevelStack) nextLevelStack
        (off (pointRegion m w) i) := Whir.inRange_callee (F := 256) c.stack hsp (by native_decide) hS
    exact not_inRange_of_apart c.workOut.2.2.2.2.1 c.workOut.2.1 (noWrap_stackBelow c.stack)
      hw (Transcript.inRange_mono hs' (Nat.le_succ_of_le (Nat.le_add_right _ _)))

private theorem samplePoint (hp : Placed code k) (c : PrefixInput a s level w m)
    (hsc : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel)
      (SampleChallengesPre a s) (SampleChallengesPost a s))
    {f : MachineState} {s₁ : TState} (hpc4 : f.pc = Host.addrOf (k + b4Offset))
    (hb3 : PrefixBody m w f.data) (hr3 : PrefixRegs m f.data)
    (hfc : reg f.data .rcx = stackArg m 2) (hfa : reg f.data .rax = BitVec.ofNat 64 w.glued.size)
    (ht : TStateAt f.data.dmem (reg m .rdi) a s₁) (ho : OpenOk a s₁)
    {R : MachineState → Prop}
    (cont : ∀ d ood s₂, d.pc = Host.addrOf (k + b5Offset) → PrefixBody m w d.data →
      PrefixRegs m d.data → reg d.data .r14 = pendingAddr m w →
      NativeRustcVm.BufEWAt d.data.dmem (pointRegion m w) stackCap ood.toList →
      TStateAt d.data.dmem (reg m .rdi) a s₂ → OpenOk a s₂ →
      (sampleChallenges (nlMu m)).run s₁ = some (ood, s₂) → Eventually (step1 Host.exe) R d) :
    Eventually (step1 Host.exe) R f := by
  let re := (Host.addrOf (k + b4Offset + b4.length)).toBitVec
  let env := envNL m f.data [(pendingAddr m w, 2576)] re
  have hw : env.WF := c.wfWork hb3.fr.kept c.pending_bound (by native_decide)
  have halias : pending.eval env = pendingAddr m w := by
    change 760#64 + (reg f.data .rcx + reg f.data .rax * 2576#64) =
      stackArg m 2 + BitVec.ofNat 64 (760 + 2576 * w.glued.size)
    rw [hfc, hfa, ← BitVec.ofNat_mul, BitVec.ofNat_add, Nat.mul_comm w.glued.size]
    rw [← BitVec.add_assoc, BitVec.add_comm 760#64, BitVec.add_assoc]
  have hg : Match env t4 f.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨Frame.rsp_evalA hb3.fr, trivial⟩ trivial trivial
    ⟨halias.trans (by change _ = pendingAddr m w + 0#64; rw [BitVec.add_zero]), trivial⟩
  refine exec_at (infix_of b4_in_code (by native_decide) hp) run_b4 hw (fun _ _ ↦ rfl) hpc4 hg
    fun g hg' hpc5 ↦ ?_
  have hg'' : Match env (after b4 t4) g.data := after_eq run_b4 ▸ hg'
  have hfg := Frame.of_blockA hb3.fr hw hg'' (o' := 0) (by native_decide) nlSlots
  have hwr : ∀ x ∈ (after b4 t4).mem, (x.r = 0 ∧ x.off + x.n ≤ 8) ∨
      (x.r = 1 ∧ x.off + x.n ≤ 40) := by native_decide
  have hpt : reg g.data .r14 = pendingAddr m w := (hg''.regs _ pending (by native_decide)).trans halias
  have hgi : reg g.data .rdi = reg m .rdi := (hg''.regs _ (.reg .r15) (by native_decide)).trans hr3.transcript
  have hgd : reg g.data .rdx = stackArg m 1 := (hg''.regs _ (.reg .rbp) (by native_decide)).trans hr3.mu
  have hgs : reg g.data .rsi = off (pendingAddr m w) 40 := by
    have he := hg''.regs .rsi (.bin .add .W64 pending (.lit 40)) (by native_decide)
    change reg g.data .rsi = pending.eval env + 40#64 at he
    rwa [halias] at he
  have hc : NativeRustcVm.WordAt g.data.dmem (pointRegion m w) (UInt64.ofBitVec (stackArg m 1)) := by
    have hw := wordAt_write hg'' (r := 1) (o := 32) (v := .reg .rbp) rfl (by native_decide) (by native_decide)
    change NativeRustcVm.WordAt g.data.dmem (pointRegion m w) (UInt64.ofBitVec (reg f.data .rbp)) at hw
    rwa [hr3.mu] at hw
  have hs : SameOutside f.data.dmem g.data.dmem
      (fun p ↦ InRange (prefixFrame m) 8 p ∨ InRange (pendingAddr m w) gluedBytes p) := by
    apply block_same hw hg''
    intro x hx b sz j hregion hlo hhi
    rcases hwr x hx with ⟨h0, hn⟩ | ⟨h1, hn⟩
    · rw [h0] at hregion; cases hregion
      exact .inl (inRange_off_self (by omega) (by native_decide))
    · rw [h1] at hregion; cases hregion
      exact .inr (inRange_off_self (by unfold gluedBytes; omega) (by native_decide))
  have ctx := c.context
  have hgf : PrefixCall m w a s₁ g.data := by
    refine ⟨hfg, fun p hp ↦ ?_, ?_⟩
    · rw [hs p fun hh ↦ hp (hh.elim (fun h ↦ .inr (ctx.frame_stack (Transcript.inRange_mono h (by native_decide))))
        (fun h ↦ .inl (.inl h)))]
      exact hb3.same p hp
    · refine ht.frame (hg''.kept hw) (fun p hp ↦ ?_) hs
      rcases hp with hs | hp
      · exact ctx.stack_not_t (ctx.frame_stack (Transcript.inRange_mono hs (by native_decide)))
      · have ho' := c.workOut
        exact ⟨fun ht ↦ not_inRange_of_apart ho'.2.2.1 ho'.2.1 ctx.fp.1.2 (c.pending_range hp) ht,
          ctx.oa _ (.inl hp)⟩
  have hle : 256 + sampleChallengesStack ≤ nextLevelStack := by native_decide
  have hroom : 24 * nlMu m ≤ 720 := by have := c.mu; unfold stackCap at this; omega
  let o := gluedOff + 8 + gluedBytes * w.glued.size + 40
  have hgo : reg g.data .rsi = off (stackArg m 2) o := hgs.trans (off_off _ _ _)
  have hn : o + 24 * nlMu m ≤ whirBytes := by
    have h := c.pending_bound; unfold o gluedBytes at *; omega
  have inPoint {p} (hq : InRange (reg g.data .rsi) (24 * (reg g.data .rdx).toNat) p) :
      InRange (pendingAddr m w) gluedBytes p := by
    rw [hgs, hgd] at hq
    exact Transcript.inRange_of_off (NativeRustcVm.NoWrap.sub c.workOut.2.1 c.pending_bound)
      (by change 40 + 24 * nlMu m ≤ 2576; omega) hq
  refine call0 ctx hgf.fr hgf.same nlSlots hle (hsc a s₁) (Lf := fun _ ↦ False)
    (fun e hq ↦ ⟨hq.2.2, SameOutside.mono hq.2.1 fun p hh ↦ ?_⟩)
    (fun _ h ↦ h.elim) (fun _ _ _ _ h ↦ h) hpc5 ?_ fun d hpc' hd hq hsame ↦ ?_
  · rcases hh with hh | hh | hh
    · exact .inr (.inr (.inl (inPoint hh)))
    · exact .inr (.inr (.inr (hgi ▸ hh)))
    · exact .inl hh
  · unfold SampleChallengesPre
    rw [hgi, hgo, hgd]
    refine ⟨ctx.stackOk hgf.fr.kept hgf.sp hle, ctx.rcAt hgf.same hgf.sp hle, hgf.ts,
      ctx.tstateOk hgf.sp hle, ?_, ?_⟩
    · exact c.outputSub hgf.fr hle (by
        have h := c.pending_bound; unfold o gluedBytes at *; omega) hn
    · apply c.gotSub hgf.sp hle hgf.same
      intro ar har
      simp only [List.mem_cons, List.not_mem_nil, or_false] at har
      rcases har with rfl | rfl | rfl | rfl
      · exact ⟨_, by simp, le_rfl, le_rfl⟩
      · exact ⟨_, by simp, le_rfl, le_rfl⟩
      · have hoa : (off (stackArg m 2) o).toNat = (stackArg m 2).toNat + o :=
          toNat_off (by have h : (stackArg m 2).toNat + whirBytes ≤ 2 ^ 64 := c.workOut.2.1
                        have h' := c.pending_bound; unfold o gluedBytes at *; omega)
        refine ⟨(stackArg m 2, whirBytes), by simp, ?_, ?_⟩
        · change (stackArg m 2).toNat ≤ (off (stackArg m 2) o).toNat
          rw [hoa]; omega
        · change (off (stackArg m 2) o).toNat + 24 * nlMu m ≤ (stackArg m 2).toNat + whirBytes
          rw [hoa]; omega
      · exact ⟨_, List.mem_append_right _ rc_mem_rodata, le_rfl, le_rfl⟩
  · obtain ⟨⟨ood, s₂, hr, hpoint, hts⟩, hch, hsv⟩ := hq
    rw [hgi] at hts
    rw [hgd] at hr
    rw [hgs] at hpoint
    have hcnt' : NativeRustcVm.WordAt d.data.dmem (pointRegion m w) ood.size.toUInt64 := by
      have hlen := sample_size hr
      rw [hlen]
      have hword : NativeRustcVm.WordAt g.data.dmem (pointRegion m w) (nlMu m).toUInt64 := by
        convert hc using 2; simp [nlMu]
      rw [hgs, hgd, hgi] at hch
      exact pointCountKeep c hgf.sp hch hword
    have hBuf : NativeRustcVm.BufEWAt d.data.dmem (pointRegion m w) stackCap ood.toList :=
      ⟨by rw [Array.length_toList, sample_size hr]; exact c.mu,
        by simpa using hcnt', by
          change NativeRustcVm.EWsAt d.data.dmem (off (pointRegion m w) 8) ood.toList
          rw [off_off]; exact hpoint⟩
    have hRegs : PrefixRegs m g.data :=
      ⟨(hg''.regs _ (.reg .rbx) (by native_decide)).trans hr3.index,
        (hg''.regs _ (.reg .r15) (by native_decide)).trans hr3.transcript,
        (hg''.regs _ (.reg .r13) (by native_decide)).trans hr3.rate,
        (hg''.regs _ (.reg .r12) (by native_decide)).trans hr3.count,
        (hg''.regs _ (.reg .rbp) (by native_decide)).trans hr3.mu⟩
    rw [Nat.add_assoc, b4_next] at hpc'
    exact cont d ood s₂ hpc' hd (hRegs.keep hsv.1) ((hsv.1 _ rfl).trans hpt) hBuf hts
      (prefixOpenKeep (NativeVm.Math.KeepsRoots.sampleChallenges _) hr ho) hr

/-- The pending slot is selected from the live glued count. Both capacity guards fall through
under the caller's bounds, and the sample call fills the point behind its count word. -/
theorem prefixPoint (hp : Placed code k) (c : PrefixInput a s level w m)
    (hsc : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel)
      (SampleChallengesPre a s) (SampleChallengesPost a s))
    {st : MachineState} {s₁ : TState} (hpc : st.pc = Host.addrOf (k + b2Offset))
    (hb : PrefixBody m w st.data) (hr : PrefixRegs m st.data)
    (ht : TStateAt st.data.dmem (reg m .rdi) a s₁) (ho : OpenOk a s₁)
    {R : MachineState → Prop}
    (cont : ∀ d ood s₂, d.pc = Host.addrOf (k + b5Offset) → PrefixBody m w d.data →
      PrefixRegs m d.data → reg d.data .r14 = pendingAddr m w →
      NativeRustcVm.BufEWAt d.data.dmem (pointRegion m w) stackCap ood.toList →
      TStateAt d.data.dmem (reg m .rdi) a s₂ → OpenOk a s₂ →
      (sampleChallenges (nlMu m)).run s₁ = some (ood, s₂) → Eventually (step1 Host.exe) R d) :
    Eventually (step1 Host.exe) R st := by
  have hwf : (envNL m st.data [(stackArg m 2, 760)]).WF := by
    simpa only [off_zero] using c.wfWork (o := 0) (n := 760) (ret := 0) hb.fr.kept (by native_decide) (by native_decide)
  have harg := c.arg (i := 2) (by native_decide) hb.same
  have hload : (envNL m st.data [(stackArg m 2, 760)]).load 0 280 8 = stackArg m 2 := by
    have h := load_argA (F := 256) (A := 24) (d := st.data) (rest := [(stackArg m 2, 760)])
      (vars := fun _ ↦ 0) (ret := 0) harg
    simpa only [UInt64.toBitVec_ofBitVec] using h
  have hcnt : (envNL m st.data [(stackArg m 2, 760)]).load 1 752 8 =
      BitVec.ofNat 64 w.glued.size :=
    load_ofMachine (o := 752) (r := 1) rfl (c.work_kept hb.same).glued_len
  have hm : Match (envNL m st.data [(stackArg m 2, 760)]) t2 st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨Frame.rsp_evalA hb.fr, trivial⟩ trivial trivial
      ⟨by
        change (envNL m st.data [(stackArg m 2, 760)]).load 0 280 8 = stackArg m 2 + 0#64
        rw [hload, BitVec.add_zero], trivial⟩
  refine exec_at (infix_of b2_in_code (by native_decide) hp) run_b2 hwf nofun hpc hm fun e he hpc2 ↦ ?_
  have he' : Match (envNL m st.data [(stackArg m 2, 760)]) (after b2 t2) e.data := after_eq run_b2 ▸ he
  have hb2 := Frame.of_blockA hb.fr hwf he' (o' := 8) (by native_decide) nlSlots
  have hd2 : e.data.dmem = st.data.dmem := he'.dmem_eq hwf (by native_decide)
  have hk2 : ∀ r, calleeSaved r = true → reg e.data r = reg st.data r := by
    intro r hk
    exact he.regs _ (.reg r) (by cases r <;> first | contradiction | rfl)
  have hrcx : reg e.data .rcx = stackArg m 2 := (he'.regs _ (.load 0 280 8) (by native_decide)).trans hload
  have hrax : reg e.data .rax = BitVec.ofNat 64 w.glued.size :=
    (he'.regs _ (.load 1 752 8) (by native_decide)).trans hcnt
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hcnt] at hpc2
  rw [guard_le (x := BitVec.ofNat 64 w.glued.size) (y := 4#64) (by
    have := c.room
    simp only [BitVec.toNat_ofNat, gluedCap] at *
    omega)] at hpc2
  have hpc3 : e.pc = Host.addrOf (k + b3Offset) := by
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b2_next] at hpc2
    exact hpc2
  have hr2 := hr.keep hk2
  refine nlQuiet c hp b3_in_code (by native_decide) run_b3 (by intro l hh; cases hh)
    (by native_decide) (by native_decide) hpc3
    ⟨hb2, fun p hp ↦ by rw [hd2]; exact hb.same p hp⟩ fun f hf hp3 hb3 hd3 ↦ ?_
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hp3
  change f.pc = (if (! (reg e.data .rbp).ult 30#64 && !(reg e.data .rbp == 30#64))
    then Labels.label label_12 else Host.addrOf (k + b3Offset + b3.length)) at hp3
  rw [hr2.mu, guard_le c.mu] at hp3
  have hpc4 : f.pc = Host.addrOf (k + b4Offset) := by
    simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b3_next] using hp3
  have hk3 : ∀ r, calleeSaved r = true → reg f.data r = reg e.data r := by
    intro r hk
    exact hf.regs _ (.reg r) (by cases r <;> first | contradiction | rfl)
  have hr3 := hr2.keep hk3
  have hfc : reg f.data .rcx = stackArg m 2 := (hf.regs _ (.reg .rcx) (by native_decide)).trans hrcx
  have hfa : reg f.data .rax = BitVec.ofNat 64 w.glued.size := (hf.regs _ (.reg .rax) (by native_decide)).trans hrax
  exact samplePoint hp c hsc hpc4 hb3 hr3 hfc hfa (by rw [hd3, hd2]; exact ht) ho cont

end
end
end NativeRustcVmX64.Whir.Levels.NL
