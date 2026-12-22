module

public import NativeRustcVmX64.Bus.BytecodeShare.Frame
public import Bridge.Elf.X64.Spec.Mem

namespace NativeRustcVmX64.Bus.BytecodeShare

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.BytecodeShare NativeRustcVmX64.Transcript
open NativeRustcVmX64.Sumcheck NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVm (EWAt EWsAt WordAt)

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

public section

abbrev ReadSpec [Host] (a : NativeRustcVm.Region) := ∀ s,
  Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateReadScalar.entryLabel) (ReadScalarPre a s) (ReadScalarPost a s)
abbrev ScSpec [Host] (a : NativeRustcVm.Region) := ∀ s x,
  Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.entryLabel) (SumcheckPlainPre a s x) (SumcheckPlainPost a s x)
abbrev EqSpec [Host] := Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost
abbrev DotSpec [Host] := Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Dot.entryLabel) DotPre DotPost
abbrev MulSpec [Host] := Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost
abbrev SetSpec [Host] := Spec (Kraken.Labels.label! "memset") MemsetPre MemsetPost

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {m0 d d' : MachineData} {k : Nat}

abbrev Keep (m0 d d' : MachineData) (lo hi : Nat) : Prop :=
  ∀ {o : Nat} {bs : List UInt8}, lo ≤ o → o + bs.length ≤ hi →
    NativeRustcVm.BytesAt d.dmem (off (fa m0) o) bs → NativeRustcVm.BytesAt d'.dmem (off (fa m0) o) bs

theorem keep_block {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState} {off' lo hi : Nat}
    (hwf : (frameEnv m0 d 656 rest (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d 656 rest (fun _ ↦ 0) ret) S d') (hmid : MidOk 656 off' slots S = true)
    (hws : WritesF S lo hi) {l r : Nat} (hl : 8 ≤ l) (hr : r ≤ 656) (hsep : r ≤ lo ∨ hi ≤ l) :
    Keep m0 d d' l r := fun h1 h2 hb ↦
  keep_frame hwf hm (writesIn_of_mid hmid) (by omega)
    (miss_of_writesF hws (by omega) (by omega)) hb

theorem keep_ew {l r o : Nat} (h : Keep m0 d d' l r) (ho : l ≤ o) (hr : o + 24 ≤ r) {x : EW}
    (hx : EWAt d.dmem (off (fa m0) o) x) : EWAt d'.dmem (off (fa m0) o) x :=
  h ho (by rwa [NativeRustcVm.length_ewBytes]) hx

theorem keep_point {l r : Nat} (h : Keep m0 d d' l r) (ho : l ≤ 104) (hr : 200 ≤ r) {xs : Array EW}
    (hs : xs.size = 4) (hx : EWsAt d.dmem (off (fa m0) 104) xs.toList) : EWsAt d'.dmem (off (fa m0) 104) xs.toList :=
  h ho (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hs]; exact hr) hx

theorem opt_value {r : Option EW} (h : OptEWAt d.dmem (off (fa m0) 224) r) {x : EW} (e : r = some x) :
    EWAt d.dmem (off (fa m0) 232) x := by
  subst r
  simpa only [off_off] using h.2

theorem tag_true {x : Option EW} (h : OptEWAt d.dmem (off (fa m0) 224) x) {ret : BitVec 64} :
    c1.eval (envB m0 d ret) = !x.isSome ∧ c3.eval (envB m0 d ret) = !x.isSome := by
  cases x with
  | none =>
    have h4 := load4_of_tag (env := envB m0 d ret) (r := 0) (o := 224) (Or.inl rfl) h
    have h1 := load1_of_tag (env := envB m0 d ret) (r := 0) (o := 224) (Or.inl rfl) h
    constructor
    · change !(CmpOp.apply .eq .W32 ((envB m0 d ret).load 0 224 4) 1#64) = true
      rw [h4]; rfl
    · change CmpOp.apply .eq .W8 ((envB m0 d ret).load 0 224 1) 0#64 = true
      rw [h1]; rfl
  | some x =>
    have h4 := load4_of_tag (env := envB m0 d ret) (r := 0) (o := 224) (Or.inr rfl) h.1
    have h1 := load1_of_tag (env := envB m0 d ret) (r := 0) (o := 224) (Or.inr rfl) h.1
    constructor
    · change (!(CmpOp.apply .eq .W32 ((envB m0 d ret).load 0 224 4) 1#64)) = false
      rw [h4]; rfl
    · change CmpOp.apply .eq .W8 ((envB m0 d ret).load 0 224 1) 0#64 = false
      rw [h1]; rfl

theorem t_not_local (h : BytecodeSharePre a s0 m0) {j : Nat} (hj : j < 664) :
    ¬ OT m0 (off (fa m0) j) := fun hq ↦ not_frame h (OT_OA _ hq) (inRange_off_self hj (by decide))

theorem rs_call (h : BytecodeSharePre a s0 m0) (hrs : ReadSpec a) {s : TState}
    {st : MachineState} {ev : Env} {next : Int64} {R : MachineState → Prop}
    (hf : BF m0 (OT m0) 0 st.data)
    (hpc : PcOk ev (.call NativeRustcVmX64.Vm.TStateReadScalar.entryLabel) next st)
    (hdi : reg st.data .rdi = off (fa m0) 224) (hsi : reg st.data .rsi = tAt m0)
    (ht : TStateAt st.data.dmem (tAt m0) a s)
    (cont : ∀ st', st'.pc = next → BF m0 (OT m0) 8 st'.data →
      OptEWAt st'.data.dmem (off (fa m0) 224) ((readScalar.run s).map (·.1)) →
      NextAt st'.data.dmem (tAt m0) a (readScalar.run s) → Keep m0 st.data st'.data 8 224 →
      reg st'.data .rbp = reg st.data .rbp → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have c := ctx_of h
  have hat := hf.at h OT_OA
  have hpre : ReadScalarPre a s st.data := by
    unfold ReadScalarPre
    rw [hdi,hsi]
    refine ⟨c.stackOk hat le_rs, c.rcAt hat le_rs, ht, c.tstateOk hat le_rs,
      c.outOk_frame hat le_rs (by decide) (by decide), ?_⟩
    have hg := hf.got_callee h OT_OA le_rs (areas := [(tAt m0,tstateBytes),(a.addr,a.size),
      (off (fa m0) 224,32),(rcAddr,192)]) (by
        intro l hl p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
        · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
        · exact got_apart_frame (pre_got h) h.1 hl N_ge (ob := 224) (len := 32) (by decide)
        · exact ((pre_got h).1 l hl).2.2.2 _ (by simp))
    exact hg.symbols (by decide)
  refine call_then hpc (hrs s) hpre fun st' hp hr ⟨ho, hn, hc, hsv⟩ ↦ ?_
  rw [hdi] at ho
  rw [hsi] at hn
  rw [hdi,hsi] at hc
  have hc' : NativeRustcVm.SameOutside st.data.dmem st'.data.dmem (fun q ↦
      (NativeRustcVm.InRange (off (fa m0) 224) 32 q ∨ OT m0 q) ∨
        NativeRustcVm.InRange (stackBelow st.data readScalarStack) readScalarStack q) :=
    NativeRustcVm.SameOutside.mono hc fun _ hq ↦ by tauto
  refine cont st' hp (hf.call h OT_OA le_rs hsv hr ?_ hc') ho hn ?_ (hsv.1 .rbp rfl)
  · intro q hq
    rcases hq with hq | hq
    · exact ⟨.inr (stk_local h (by decide) hq), notHigh_local h (by decide) hq⟩
    · exact ⟨.inl hq, notHigh_of_not_frame h (not_frame h (OT_OA q hq))⟩
  · intro o bs hlo hhi hb
    exact keep_call h hat le_rs hc' hlo (by omega) (fun i hi hq ↦ by
      rcases hq with hq | hq
      · exact not_local h (by omega) (by decide) (by omega) hq
      · exact t_not_local h (by omega) hq) hb

/-- The success path through one of the tag tests changes neither the transcript nor the frame. -/
theorem tag_test {test : List Directive} {j next : Nat} {cond : SBool}
    {x : Option EW} {R : MachineState → Prop}
    (hp : Placed code k) (h : BytecodeSharePre a s0 m0) (hf : BF m0 (OT m0) 8 d)
    (hi : test.IsInfixAt code j) (hne : test ≠ []) (hnext : j + test.length = next)
    (hex : exec test bodyS = some (after test bodyS, .cond cond label_15))
    (hs : MidOk 656 8 slots (after test bodyS) = true ∧ (after test bodyS).mem = [] ∧
      KeepsB (after test bodyS) six = true)
    (hc : cond.eval (envB m0 d 0) = !x.isSome)
    (none : x = Option.none → ∀ d', BF m0 (OT m0) 8 d' →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b17Offset)⟩)
    (some : ∀ z, x = Option.some z → ∀ d', BF m0 (OT m0) 8 d' → d'.dmem = d.dmem →
      reg d' .rbp = reg d .rbp → Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + next)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + j)⟩ := by
  have wf := wf_envB h hf.frame.kept 0
  refine exec_then (infix_of hi hne hp) hex wf nofun (match_bodyS hf 0) fun st hm hpc ↦ ?_
  obtain ⟨hf', -⟩ := hf.block h hm hs.1 (KeepsB.mono hs.2.2 (by simp [six]))
  have hd := hm.dmem_eq wf hs.2.1
  have hb : reg st.data .rbp = reg d .rbp := hm.regs _ _ (KeepsB.reg hs.2.2 (by simp [six]))
  obtain ⟨d', pc⟩ := st
  simp only [PcOk, hc] at hpc
  cases x with
  | none =>
    simp only [Option.isSome_none, Bool.not_false, ↓reduceIte] at hpc
    rw [hp.label NativeRustcVmX64.Vm.BytecodeShare.label_15_at] at hpc
    subst pc
    exact none rfl d' hf'
  | some v =>
    simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
    rw [Nat.add_assoc, hnext] at hpc
    subst pc
    exact some v rfl d' hf' hd hb

end
end NativeRustcVmX64.Bus.BytecodeShare
