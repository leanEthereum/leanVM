module

public import NativeRustcVmX64.Bus.GkrStep.Pr
public import Bridge.NativeRustcVmX64.Code.Vm.MultilinearEvalByOfMultilinearEval.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateSampleChallenges.Names
import NativeRustcVmX64.Tables.ColumnClaims.Exec

/-! # The new coordinates and child evaluations of `gkr_step` on x86-64 -/

namespace NativeRustcVmX64.Bus.GkrStep

open NativeRustcX64 hiding InRange SameOutside
open NativeRustcX64.Sym NativeRustcVmX64.Vm.GkrStep
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVm (EWAt EWsAt SameOutside InRange BytesAt)
open NativeRustcVmX64.Tables.ColumnClaims (RegsAre)

set_option linter.concreteInstances false

@[expose] public section

/-- At `b23`: all three values are in the result and the new point is ready to copy. -/
structure AtCp [Labels] (a : NativeRustcVm.Region) (s0 : TState) (g0 : GkrStateW) (m0 : MachineData)
    (xs y vs : Array EW) (s : TState) (d : MachineData) : Prop where
  fr : FR m0 24 d
  rbx : reg d .rbx = reg m0 .rdx
  r12 : (reg d .r12).toNat = xs.size
  r14 : reg d .r14 = reg m0 .rsi
  rax : (reg d .rax).toNat = xs.size + (reg m0 .rsi).toNat
  hxs : EWsAt d.dmem (off (fb m0) 200) xs.toList
  hy : EWsAt d.dmem (off (fb m0) 32) y.toList
  size : xs.size + (reg m0 .rsi).toNat ≤ busPointCap
  ysz : y.size = (reg m0 .rsi).toNat
  vsz : vs.size = 3
  vals : EWsAt d.dmem (reg m0 .rdx) vs.toList
  ts : TStateAt d.dmem (reg m0 .rdi) a s
  run : run0 s0 g0 m0 = some (⟨vs, y ++ xs⟩, s)

end

private abbrev mleLabel := NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel
private abbrev sampleLabel := NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel

private def bodyRegs : List (Reg64 × Sym) :=
  [(.rbx, .ptr 1 0), (.r12, .reg .r12), (.r13, .reg .r13), (.r14, .reg .r14),
    (.r15, .reg .r15), (.rbp, .reg .rbp)]

private def mleRegs (src : Sym) : List (Reg64 × Sym) :=
  [(.rdi, .ptr 0 80), (.rdx, src), (.rsi, .reg .rbp), (.rcx, .reg .rbp),
    (.r8, .reg .r15), (.r9, .reg .r14)] ++ bodyRegs

private def lengthSym : Sym := .bin .add .W64 (.reg .r12) (.reg .r14)
private def tooLong : SBool := (.cmp .ult .W64 lengthSym (.lit 64) : SBool).not

private def copyEW (S : SState) (o : Nat) : Prop :=
  StoresWord S 1 o (.load 0 80 8) ∧ StoresWord S 1 (o+8) (.load 0 88 8) ∧
    StoresWord S 1 (o+16) (.load 0 96 8)
private instance (S : SState) (o : Nat) : Decidable (copyEW S o) := by unfold copyEW; infer_instance

set_option Elab.async false

sym_block tl_b18 := exec b18 headS
sym_block tl_b19 := exec b19 sS
sym_block tl_b20 := exec b20 sS
sym_block tl_b21 := exec b21 sS
sym_block tl_b22 := exec b22 sS

private theorem exit18 : exec b18 headS = some (after b18 headS, .call sampleLabel) := tl_b18
private theorem exit19 : exec b19 sS = some (after b19 sS, .call mleLabel) := tl_b19
private theorem exit20 : exec b20 sS = some (after b20 sS, .call mleLabel) := tl_b20
private theorem exit21 : exec b21 sS = some (after b21 sS, .call mleLabel) := tl_b21
private theorem exit22 : exec b22 sS = some (after b22 sS, .cond tooLong label_14) := by native_decide

private theorem ok18 : MidOk 2096 16 slots (after b18 headS) = true ∧
    W0 (after b18 headS) [(16,24), (32,80)] = true ∧
    RegsAre (after b18 headS) [(.rsi, .ptr 0 32), (.rdi, .reg .r15), (.r15, .ptr 0 32),
      (.rdx, .reg .r14), (.rbx, .reg .rbx), (.rbp, .reg .rbp), (.r12, .reg .r12),
      (.r13, .reg .r13), (.r14, .reg .r14)] := by native_decide

private theorem ok19 : MidOk 2096 16 slots (after b19 sS) = true ∧
    W01 (after b19 sS) [(16,24)] 0 0 = true ∧ RegsAre (after b19 sS) (mleRegs (.ptr 0 1736)) := by
  native_decide

private theorem ok20 : MidOk 2096 16 slots (after b20 sS) = true ∧
    W01 (after b20 sS) [(16,24)] 0 24 = true ∧ RegsAre (after b20 sS) (mleRegs (.ptr 0 1832)) ∧
    copyEW (after b20 sS) 0 := by native_decide

private theorem ok21 : MidOk 2096 16 slots (after b21 sS) = true ∧
    W01 (after b21 sS) [(16,24)] 24 48 = true ∧ RegsAre (after b21 sS) (mleRegs (.reg .r13)) ∧
    copyEW (after b21 sS) 24 := by native_decide

private theorem ok22 : MidOk 2096 24 slots (after b22 sS) = true ∧
    W01 (after b22 sS) [(16,24)] 48 72 = true ∧ RegsAre (after b22 sS) ((.rax,lengthSym) :: bodyRegs) ∧
    copyEW (after b22 sS) 48 := by native_decide

private structure ChildArrays (m0 d : MachineData) (xs h0 h1 h2 : Array EW) : Prop where
  hxs : EWsAt d.dmem (off (fb m0) 200) xs.toList
  h0 : EWsAt d.dmem (off (fb m0) 1736) h0.toList
  h1 : EWsAt d.dmem (off (fb m0) 1832) h1.toList
  h2 : EWsAt d.dmem (off (fb m0) 1928) h2.toList

private structure Geometry (m0 : MachineData) (xs h0 h1 h2 : Array EW) : Prop where
  step : (reg m0 .rsi).toNat = 1 ∨ (reg m0 .rsi).toNat = 2
  size : xs.size + (reg m0 .rsi).toNat ≤ busPointCap
  z0 : h0.size = 2 ^ (reg m0 .rsi).toNat
  z1 : h1.size = 2 ^ (reg m0 .rsi).toNat
  z2 : h2.size = 2 ^ (reg m0 .rsi).toNat

private theorem Geometry.transfer {m0 d d' : MachineData} {xs h0 h1 h2 : Array EW}
    (hg : Geometry m0 xs h0 h1 h2) (ha : ChildArrays m0 d xs h0 h1 h2)
    (hk : ∀ {o : Nat} {ws : List EW}, 104 ≤ o → o + 24 * ws.length ≤ 2096 →
      EWsAt d.dmem (off (fb m0) o) ws → EWsAt d'.dmem (off (fb m0) o) ws) :
    ChildArrays m0 d' xs h0 h1 h2 := by
  have hs : xs.size ≤ 63 := Nat.le_trans (Nat.le_add_right ..) hg.size
  have h0 : h0.size ≤ 4 := by rcases hg.step with h | h <;> rw [hg.z0, h] <;> native_decide
  have h1 : h1.size ≤ 4 := by rcases hg.step with h | h <;> rw [hg.z1, h] <;> native_decide
  have h2 : h2.size ≤ 4 := by rcases hg.step with h | h <;> rw [hg.z2, h] <;> native_decide
  exact ⟨hk (by native_decide) (by rw [Array.length_toList]; omega) ha.hxs,
    hk (by native_decide) (by rw [Array.length_toList]; omega) ha.h0,
    hk (by native_decide) (by rw [Array.length_toList]; omega) ha.h1,
    hk (by native_decide) (by rw [Array.length_toList]; omega) ha.h2⟩

private structure TailRegs (m0 d : MachineData) (xs : Array EW) : Prop where
  rbx : reg d .rbx = reg m0 .rdx
  r12 : (reg d .r12).toNat = xs.size
  r13 : reg d .r13 = off (fb m0) 1928
  r14 : reg d .r14 = reg m0 .rsi
  r15 : reg d .r15 = off (fb m0) 32
  rbp : (reg d .rbp).toNat = 2 ^ (reg m0 .rsi).toNat

private theorem TailRegs.call {m0 d d' : MachineData} {xs : Array EW} (h : TailRegs m0 d xs)
    (hs : ∀ r, calleeSaved r = true → reg d' r = reg d r) : TailRegs m0 d' xs :=
  ⟨(hs .rbx rfl).trans h.rbx, (congrArg BitVec.toNat (hs .r12 rfl)).trans h.r12,
    (hs .r13 rfl).trans h.r13, (hs .r14 rfl).trans h.r14, (hs .r15 rfl).trans h.r15,
    (congrArg BitVec.toNat (hs .rbp rfl)).trans h.rbp⟩

private abbrev envTL [Labels] (m0 d : MachineData) (ret : BitVec 64) :=
  frameEnv m0 d 2096 [(reg m0 .rdx, 1592)] (fun _ ↦ 0) ret

private theorem TailRegs.block [Labels] {m0 d d' : MachineData} {xs : Array EW} (h : TailRegs m0 d xs)
    {ret : BitVec 64} {S : SState} (hm : Match (envTL m0 d ret) S d')
    (hs : RegsAre S bodyRegs) : TailRegs m0 d' xs := by
  have ebx : (.ptr 1 0 : Sym).eval (envTL m0 d ret) = reg m0 .rdx :=
    (known_ptr rfl h.rbx).symm.trans h.rbx
  exact ⟨(hm.regs _ _ (hs (.rbx, .ptr 1 0) (by simp [bodyRegs]))).trans ebx,
    (congrArg BitVec.toNat (show reg d' .r12 = reg d .r12 from
      hm.regs _ _ (hs (.r12, .reg .r12) (by simp [bodyRegs])))).trans h.r12,
    (hm.regs _ _ (hs (.r13, .reg .r13) (by simp [bodyRegs]))).trans h.r13,
    (hm.regs _ _ (hs (.r14, .reg .r14) (by simp [bodyRegs]))).trans h.r14,
    (hm.regs _ _ (hs (.r15, .reg .r15) (by simp [bodyRegs]))).trans h.r15,
    (congrArg BitVec.toNat (show reg d' .rbp = reg d .rbp from
      hm.regs _ _ (hs (.rbp, .reg .rbp) (by simp [bodyRegs])))).trans h.rbp⟩

private structure TailData [Labels] (a : NativeRustcVm.Region) (m0 d : MachineData)
    (xs h0 h1 h2 y : Array EW) (s : TState) : Prop where
  regs : TailRegs m0 d xs
  arrays : ChildArrays m0 d xs h0 h1 h2
  hy : EWsAt d.dmem (off (fb m0) 32) y.toList
  ts : TStateAt d.dmem (reg m0 .rdi) a s

private theorem TailData.transfer [Labels] {a : NativeRustcVm.Region} {m0 d d' : MachineData}
    {xs h0 h1 h2 y : Array EW} {s : TState} (h : TailData a m0 d xs h0 h1 h2 y s)
    (hg : Geometry m0 xs h0 h1 h2) (hy : y.size = (reg m0 .rsi).toNat)
    (ht : TStateAt d'.dmem (reg m0 .rdi) a s) (hr : TailRegs m0 d' xs)
    (hk : ∀ {o : Nat} {ws : List EW}, 32 ≤ o → o + 24 * ws.length ≤ 2096 →
      (o + 24 * ws.length ≤ 80 ∨ 104 ≤ o) → EWsAt d.dmem (off (fb m0) o) ws →
      EWsAt d'.dmem (off (fb m0) o) ws) :
    TailData a m0 d' xs h0 h1 h2 y s := by
  have hY : y.size ≤ 2 := by rw [hy]; rcases hg.step with h | h <;> omega
  exact ⟨hr, hg.transfer h.arrays (fun ho hn ↦ hk (by omega) hn (.inr ho)),
    hk (by native_decide) (by rw [Array.length_toList]; omega)
      (.inl (by rw [Array.length_toList]; omega)) h.hy, ht⟩

section
variable [Host] {a : NativeRustcVm.Region} {s0 s : TState} {g0 : GkrStateW} {m0 : MachineData}
  {k : Nat} {xs h0 h1 h2 y : Array EW}

private theorem gkrSub (h : GkrStepPre a s0 g0 m0) {lo n : Nat} (hle : lo + n ≤ 1592)
    {q : BitVec 64} (hq : InRange (off (reg m0 .rdx) lo) n q) : InRange (reg m0 .rdx) gkrStateBytes q :=
  inRange_of_off (pre_gk h).2.1 hle hq

/-- Every MLE setup (and the final copy) preserves the two input areas above its return slot. -/
private theorem execTail (hp : Placed code k) (h : GkrStepPre a s0 g0 m0)
    (hg : Geometry m0 xs h0 h1 h2) (hy : y.size = (reg m0 .rsi).toNat)
    {st : MachineState} (hf : FR m0 24 st.data) (hd : TailData a m0 st.data xs h0 h1 h2 y s)
    {b : List Directive} {bo : Nat} (hin : b.IsInfixAt code bo) (hne : b ≠ [])
    (hpc : st.pc = Host.addrOf (k + bo)) {S : SState} {e : Exit} (hr : exec b sS = some (S,e))
    {ap lo hi : Nat} (hm : MidOk 2096 ap slots S = true) (hlo : lo ≤ hi) (hh : hi ≤ 1592)
    (hw : W01 S [(16,24)] lo hi = true) (hrg : RegsAre S bodyRegs)
    {Q : MachineState → Prop}
    (cont : ∀ st' : MachineState, FR m0 ap st'.data → TailData a m0 st'.data xs h0 h1 h2 y s →
      Match (envTL m0 st.data (Host.addrOf (k+bo+b.length)).toBitVec) S st'.data →
      SameOutside st.data.dmem st'.data.dmem (fun q ↦
        InRange (fb m0) 2048 q ∨ InRange (off (reg m0 .rdx) lo) (hi - lo) q) →
      PcOk (envTL m0 st.data (Host.addrOf (k+bo+b.length)).toBitVec) e (Host.addrOf (k+bo+b.length)) st' →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hwf := wfS h hf.frame.kept (Host.addrOf (k+bo+b.length)).toBitVec
  refine exec_at (hin.trans hp.1 hne) hr hwf (fun _ _ ↦ rfl) hpc (match_sS hf hd.regs.rbx _)
    fun st' hh' hpc' ↦ ?_
  obtain ⟨hf', hs⟩ := hf.block h hwf hh' hm (.inr rfl) hw (by native_decide) hh
  have ht := tsKeep h (hh'.kept hwf) hs (fun _ hq ↦ hq.elim
    (fun hq ↦ .inl (fb_stack h (inRange_mono hq (by native_decide))))
    (fun hq ↦ .inr (gkrSub h (by omega) hq))) hd.ts
  refine cont st' hf' (hd.transfer hg hy ht (hd.regs.block hh' hrg) ?_) hh' hs hpc'
  intro o ws ho hn _ hb
  refine keepB hwf hh' hm (by rw [NativeRustcVm.length_ewsBytes]; exact hn) ?_ hb
  intro w hmem hreg
  rcases W01_spec hw w hmem with ⟨_, p, hp, _, hhi⟩ | ⟨hr, _, _⟩
  · have he := List.mem_singleton.mp hp
    rw [he] at hhi
    exact .inl (by omega)
  · rw [hreg] at hr; cases hr

/-- Copy the previous MLE result into its GKR slot, preserving the already written prefix. -/
private theorem copyGkr (h : GkrStepPre a s0 g0 m0) {d d' : MachineData} {ret : BitVec 64}
    {S : SState} {prev : List EW} {v : EW} {o : Nat}
    (hidx : o = 24 * prev.length) (ho : o + 24 ≤ 1592)
    (hm : Match (envTL m0 d ret) S d') (hw : copyEW S o)
    (hs : SameOutside d.dmem d'.dmem (fun q ↦
      InRange (fb m0) 2048 q ∨ InRange (off (reg m0 .rdx) o) 24 q))
    (hprev : EWsAt d.dmem (reg m0 .rdx) prev) (hv : EWAt d.dmem (off (fb m0) 80) v) :
    EWsAt d'.dmem (reg m0 .rdx) (prev ++ [v]) := by
  rw [NativeRustcVm.ewsAt_append, ← hidx, NativeRustcVm.ewsAt_singleton]
  refine ⟨NativeRustcVmX64.Arrays.ewsAt_congr hprev fun j hj ↦ hs _ fun hq ↦ ?_,
    ewCopy hm (r := 1) rfl ho hv hw.1 hw.2.1 hw.2.2⟩
  have hnj : j < o := by rwa [hidx]
  have hn : (reg m0 .rdx).toNat + 1592 ≤ 2 ^ 64 := (pre_gk h).2.1
  rcases hq with hq | hq
  · exact (ctxF h 2096 N_ge).out_not_stack (pre_gk h)
      (inRange_off_self (N := 1592) (by omega) (by native_decide)) (fb_stack h (inRange_mono hq (by native_decide)))
  · have heo : (off (reg m0 .rdx) o).toNat = (reg m0 .rdx).toNat + o := toNat_off (by omega)
    have hej : (off (reg m0 .rdx) j).toNat = (reg m0 .rdx).toNat + j := toNat_off (by omega)
    change InRange (off (reg m0 .rdx) o) 24 (off (reg m0 .rdx) j) at hq
    rw [inRange_toNat (by rw [heo]; omega), heo, hej] at hq
    omega

private theorem mleCall (h : GkrStepPre a s0 g0 m0) (hmle : Spec (Labels.label mleLabel)
    MleOfMultilinearEvalPre MleOfMultilinearEvalPost)
    (hg : Geometry m0 xs h0 h1 h2) (hy : y.size = (reg m0 .rsi).toNat)
    {st : MachineState} (hf : FR m0 16 st.data) (hd : TailData a m0 st.data xs h0 h1 h2 y s)
    {d : MachineData} {ret : BitVec 64} {S : SState} {src : Sym}
    (hm : Match (envTL m0 d ret) S st.data) (hr : RegsAre S (mleRegs src))
    {p : Nat} (hp : src.eval (envTL m0 d ret) = off (fb m0) p)
    {zl : Array EW} (hz : EWsAt st.data.dmem (off (fb m0) p) zl.toList)
    (hzs : zl.size = 2 ^ (reg m0 .rsi).toNat) (hp0 : 104 ≤ p) (hp1 : p + 24 * zl.size ≤ 2096)
    {next : Int64} (hpc : st.pc = Labels.label mleLabel ∧ retOf st.data = next)
    {Q : MachineState → Prop}
    (cont : ∀ d', FR m0 24 d' → TailData a m0 d' xs h0 h1 h2 y s →
      EWAt d'.dmem (off (fb m0) 80) (multilinearEval zl y) →
      (∀ prev, 24 * prev.length ≤ 1592 → EWsAt st.data.dmem (reg m0 .rdx) prev → EWsAt d'.dmem (reg m0 .rdx) prev) →
      Eventually (step1 Host.exe) Q ⟨d', next⟩) :
    Eventually (step1 Host.exe) Q st := by
  have e1 : reg st.data .rdi = off (fb m0) 80 :=
    (hm.regs _ _ (hr (.rdi, .ptr 0 80) (by simp [mleRegs]))).trans (eval_ptr0 80)
  have e2 : reg st.data .rdx = off (fb m0) p :=
    (hm.regs _ _ (hr (.rdx, src) (by simp [mleRegs]))).trans hp
  have ec : reg st.data .rcx = reg d .rbp := hm.regs _ _ (hr (.rcx, .reg .rbp) (by simp [mleRegs]))
  have en : (reg st.data .rcx).toNat = zl.size := by
    rw [ec, hzs, ← hd.regs.rbp]
    exact (congrArg BitVec.toNat (show reg st.data .rbp = reg d .rbp from
      hm.regs _ _ (hr (.rbp, .reg .rbp) (by simp [mleRegs, bodyRegs])))).symm
  have es : reg st.data .rsi = reg st.data .rcx :=
    (show reg st.data .rsi = reg d .rbp from hm.regs _ _ (hr (.rsi, .reg .rbp) (by simp [mleRegs]))).trans ec.symm
  have e8 : reg st.data .r8 = off (fb m0) 32 := by
    have e15 : reg st.data .r15 = reg d .r15 := hm.regs _ _ (hr (.r15, .reg .r15) (by simp [mleRegs,bodyRegs]))
    exact (hm.regs _ _ (hr (.r8, .reg .r15) (by simp [mleRegs]))).trans (e15.symm.trans hd.regs.r15)
  have e9 : (reg st.data .r9).toNat = y.size := by
    have e14 : reg st.data .r14 = reg d .r14 := hm.regs _ _ (hr (.r14, .reg .r14) (by simp [mleRegs,bodyRegs]))
    exact (congrArg BitVec.toNat (show reg st.data .r9 = reg d .r14 from
      hm.regs _ _ (hr (.r9, .reg .r14) (by simp [mleRegs])))).trans
      ((congrArg BitVec.toNat (e14.symm.trans hd.regs.r14)).trans hy.symm)
  have hY : y.size ≤ 2 := by rw [hy]; rcases hg.step with h | h <;> omega
  have hle : 2080 + mleStack ≤ gkrStepStack := le16 (by simp)
  have hat := atC h (by decide : 16 ≤ 2096) hf
  have cx := ctxF h 2080 (Nat.le_trans (by native_decide) N_ge)
  have c := ctxF h 2096 N_ge
  have hpre : MleOfMultilinearEvalPre st.data := by
    have ho := outFb h hf hle (o := 80) (n := 24) (by native_decide) (by native_decide)
    have hi := outFb h hf hle (o := p) (n := 24 * zl.size) (by omega) hp1
    have hy' := outFb h hf hle (o := 32) (n := 24 * y.size) (by native_decide) (by omega)
    refine ⟨cx.stackOk hat hle, es, by rw [e9]; omega, ?_, ?_, ?_, ?_, ?_⟩
    · unfold SliceOk; rw [e2, en]; exact ⟨⟨hi.1,hi.2.1⟩,hi.2.2.2.2.1⟩
    · unfold SliceOk; rw [e8, e9]; exact ⟨⟨hy'.1,hy'.2.1⟩,hy'.2.2.2.2.1⟩
    · unfold EWResultOk; rw [e1]; exact ⟨⟨ho.1,ho.2.1⟩,ho.2.2.2.2.1⟩
    · unfold EWResultApart; rw [e1, e2, en]
      exact c.apart_local (by native_decide) hp1 (.inl hp0)
    · unfold EWResultApart; rw [e1, e8, e9]
      exact c.apart_local (by native_decide) (by omega) (.inr (by omega))
  refine arrayCall h hle (dst := 80) (by native_decide) (by native_decide) hmle hf hpc hpre e1
    (fun _ hq ↦ hq.2) hd.ts fun d' hf' hq hcs hk ht hs ↦ ?_
  have hval := hq.1
  rw [e1, e2, e8, slice_fb hz en, slice_fb hd.hy e9] at hval
  refine cont d' hf' (hd.transfer hg hy ht (hd.regs.call hcs) ?_) hval ?_
  · intro o ws ho hn hmiss hb
    exact hk (by omega) (by rw [NativeRustcVm.length_ewsBytes]; exact hn)
      (by rw [NativeRustcVm.length_ewsBytes]; exact hmiss) hb
  · intro prev hlen hprev
    refine NativeRustcVmX64.Arrays.ewsAt_congr hprev fun i hi ↦ hs _ fun hq ↦ ?_
    exact c.out_not_stack (pre_gk h) (inRange_off_self (N := 1592) (by omega) (by native_decide)) hq

private theorem runMles (hp : Placed code k) (h : GkrStepPre a s0 g0 m0)
    (hmle : Spec (Labels.label mleLabel) MleOfMultilinearEvalPre MleOfMultilinearEvalPost)
    (hg : Geometry m0 xs h0 h1 h2) (hy : y.size = (reg m0 .rsi).toNat)
    {d : MachineData} (hf : FR m0 24 d) (hd : TailData a m0 d xs h0 h1 h2 y s)
    (hrun : run0 s0 g0 m0 = some
      (⟨#[multilinearEval h0 y, multilinearEval h1 y, multilinearEval h2 y], y ++ xs⟩, s))
    (cont : ∀ xs y vs s d, AtCp a s0 g0 m0 xs y vs s d →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d, Host.addrOf (k + b23Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d, Host.addrOf (k + b19Offset)⟩ := by
  have hsz {zl : Array EW} (hz : zl.size = 2 ^ (reg m0 .rsi).toNat) : zl.size ≤ 4 := by
    rcases hg.step with h | h <;> rw [hz, h] <;> native_decide
  let v0 := multilinearEval h0 y
  let v1 := multilinearEval h1 y
  let v2 := multilinearEval h2 y
  obtain ⟨hm0, hw0, hr0⟩ := ok19
  refine execTail hp h hg hy hf hd b19_in_code (by native_decide) rfl exit19 hm0 (by native_decide) (by native_decide) hw0
    (fun p hp ↦ hr0 p (List.mem_append_right _ hp)) fun st0 hf0 hd0 hm0 hs0 hpc0 ↦ ?_
  refine mleCall h hmle hg hy hf0 hd0 hm0 hr0 (eval_ptr0 1736) hd0.arrays.h0 hg.z0 (by native_decide)
    (by have := hsz hg.z0; omega) hpc0 fun d1 hf1 hd1 hv0 _ ↦ ?_
  obtain ⟨hm1, hw1, hr1, hc1⟩ := ok20
  refine execTail hp h hg hy (st := ⟨d1, _⟩) hf1 hd1 b20_in_code (by native_decide) rfl exit20 hm1 (by native_decide) (by native_decide) hw1
    (fun p hp ↦ hr1 p (List.mem_append_right _ hp)) fun st1 hf1' hd1' hm1 hs1 hpc1 ↦ ?_
  have hwv0 : EWsAt st1.data.dmem (reg m0 .rdx) [v0] :=
    copyGkr h (prev := []) rfl (by native_decide) hm1 hc1 hs1 (by intro i hi; cases hi) hv0
  refine mleCall h hmle hg hy hf1' hd1' hm1 hr1 (eval_ptr0 1832) hd1'.arrays.h1 hg.z1 (by native_decide)
    (by have := hsz hg.z1; omega) hpc1 fun d2 hf2 hd2 hv1 hk2 ↦ ?_
  have hvs1 := hk2 [v0] (show 24 ≤ 1592 by native_decide) hwv0
  obtain ⟨hm2, hw2, hr2, hc2⟩ := ok21
  refine execTail hp h hg hy (st := ⟨d2, _⟩) hf2 hd2 b21_in_code (by native_decide) rfl exit21 hm2 (by native_decide) (by native_decide) hw2
    (fun p hp ↦ hr2 p (List.mem_append_right _ hp)) fun st2 hf2' hd2' hm2 hs2 hpc2 ↦ ?_
  have hwv1 : EWsAt st2.data.dmem (reg m0 .rdx) [v0, v1] :=
    copyGkr h (prev := [v0]) rfl (show 48 ≤ 1592 by native_decide) hm2 hc2 hs2 hvs1 hv1
  refine mleCall h hmle hg hy hf2' hd2' hm2 hr2 hd2.regs.r13 hd2'.arrays.h2 hg.z2 (by native_decide)
    (by have := hsz hg.z2; omega) hpc2 fun d3 hf3 hd3 hv2 hk3 ↦ ?_
  have hvs2 := hk3 [v0, v1] (show 48 ≤ 1592 by native_decide) hwv1
  obtain ⟨hm3, hw3, hr3, hc3⟩ := ok22
  refine execTail hp h hg hy (st := ⟨d3, _⟩) hf3 hd3 b22_in_code (by native_decide) rfl exit22 hm3 (by native_decide) (by native_decide) hw3
    (fun p hp ↦ hr3 p (List.mem_cons_of_mem _ hp)) fun st3 hf3' hd3' hm3 hs3 hpc3 ↦ ?_
  have hwv2 : EWsAt st3.data.dmem (reg m0 .rdx) [v0, v1, v2] :=
    copyGkr h (prev := [v0,v1]) rfl (show 72 ≤ 1592 by native_decide) hm3 hc3 hs3 hvs2 hv2
  let E := envTL m0 d3 (Host.addrOf (k+b22Offset+b22.length)).toBitVec
  have hn : xs.size + (reg m0 .rsi).toNat ≤ 63 := hg.size
  have hlen : (lengthSym.eval E).toNat = xs.size + (reg m0 .rsi).toNat := by
    rw [lengthSym, NativeRustcVmX64.Arrays.eval_add]
    change (reg d3 .r12 + reg d3 .r14).toNat = _
    rw [BitVec.toNat_add, hd3.regs.r12, hd3.regs.r14, Nat.mod_eq_of_lt (by omega)]
  have hfalse : tooLong.eval E = false := by
    change Bool.not ((CmpOp.apply .ult .W64) (lengthSym.eval E) 64#64) = false
    change Bool.not (decide ((lengthSym.eval E).toNat < (64#64 : BitVec 64).toNat)) = false
    rw [hlen, show (64#64 : BitVec 64).toNat = 64 from rfl, decide_eq_true (by omega)]
    rfl
  have hp3 : st3.pc = Host.addrOf (k + b23Offset) := by
    change st3.pc = (if tooLong.eval E then _ else _) at hpc3
    rw [hfalse] at hpc3
    exact hpc3
  have hrax : (reg st3.data .rax).toNat = xs.size + (reg m0 .rsi).toNat :=
    (congrArg BitVec.toNat (show reg st3.data .rax = lengthSym.eval E from
      hm3.regs _ _ (hr3 (.rax,lengthSym) (by simp)))).trans hlen
  have hst : st3 = ⟨st3.data, Host.addrOf (k + b23Offset)⟩ := by
    rw [← hp3]
  rw [hst]
  exact cont xs y #[v0,v1,v2] s st3.data
    ⟨hf3', hd3'.regs.rbx, hd3'.regs.r12, hd3'.regs.r14, hrax, hd3'.arrays.hxs, hd3'.hy,
      hg.size, hy, rfl, hwv2, hd3'.ts, hrun⟩

public section

/-- Sample the new coordinates and evaluate the three children; continue at the point stores. -/
theorem tl_spec (hp : Placed code k) (h : GkrStepPre a s0 g0 m0)
    (hsm : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel)
      (SampleChallengesPre a s) (SampleChallengesPost a s))
    (hmle : Spec (Labels.label NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      MleOfMultilinearEvalPre MleOfMultilinearEvalPost)
    (cont : ∀ xs y vs s d, AtCp a s0 g0 m0 xs y vs s d →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d, Host.addrOf (k + b23Offset)⟩)
    {d : MachineData} (htl : AtTl a s0 g0 m0 xs h0 h1 h2 s d) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d, Host.addrOf (k + b18Offset)⟩ := by
  have hg : Geometry m0 xs h0 h1 h2 := ⟨pre_step h, htl.size, htl.z0, htl.z1, htl.z2⟩
  have ha : ChildArrays m0 d xs h0 h1 h2 := ⟨htl.hxs, htl.k0, htl.k1, htl.k2⟩
  have hstep : (reg m0 .rsi).toNat ≤ 2 := by rcases hg.step with h | h <;> omega
  have hn : 24 * (reg m0 .rsi).toNat ≤ 48 := by omega
  have hle : 2080 + sampleChallengesStack ≤ gkrStepStack := le16 (by simp)
  let r := (Host.addrOf (k+b18Offset+b18.length)).toBitVec
  have hwf := wf0 h htl.fr.frame.kept r
  obtain ⟨hm, hw, hr⟩ := ok18
  refine exec_at (b18_in_code.trans hp.1 (by simp [b18])) exit18 hwf (fun _ _ ↦ rfl) rfl
    (match_head htl.fr r) fun st1 hm1 hp1 ↦ ?_
  obtain ⟨hf1, hs⟩ := Fr.block0 htl.fr (pre_stack h) N_ge hwf hm1 hm slots_le
    (fun w hmem ↦ (W0_spec hw w hmem).1)
  have e1di : reg st1.data .rdi = reg m0 .rdi :=
    (hm1.regs _ _ (hr (.rdi, .reg .r15) (by simp))).trans htl.regs.r15
  have e1si : reg st1.data .rsi = off (fb m0) 32 :=
    (hm1.regs _ _ (hr (.rsi, .ptr 0 32) (by simp))).trans (eval_ptr0 32)
  have e1dx : reg st1.data .rdx = reg m0 .rsi :=
    (hm1.regs _ _ (hr (.rdx, .reg .r14) (by simp))).trans htl.regs.r14
  have hr1 : TailRegs m0 st1.data xs :=
    ⟨(hm1.regs _ _ (hr (.rbx, .reg .rbx) (by simp))).trans htl.regs.rbx,
      (congrArg BitVec.toNat (show reg st1.data .r12 = reg d .r12 from
        hm1.regs _ _ (hr (.r12, .reg .r12) (by simp)))).trans htl.regs.r12,
      (hm1.regs _ _ (hr (.r13, .reg .r13) (by simp))).trans htl.r13,
      (hm1.regs _ _ (hr (.r14, .reg .r14) (by simp))).trans htl.regs.r14,
      (hm1.regs _ _ (hr (.r15, .ptr 0 32) (by simp))).trans (eval_ptr0 32),
      (congrArg BitVec.toNat (show reg st1.data .rbp = reg d .rbp from
        hm1.regs _ _ (hr (.rbp, .reg .rbp) (by simp)))).trans htl.regs.rbp⟩
  have ha1 := hg.transfer ha fun ho hlim hb ↦ keepIntervals hwf hm1 hm hw
    (by rw [NativeRustcVm.length_ewsBytes]; exact hlim) (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact .inl (by omega)) hb
  have ht1 := tsKeep h (hm1.kept hwf) hs (fun _ hq ↦ .inl (fb_stack h hq)) htl.ts
  have hat := atC h (by decide : 16 ≤ 2096) hf1
  have cx := ctxF h 2080 (Nat.le_trans (by native_decide) N_ge)
  have hpre : SampleChallengesPre a s st1.data := by
    unfold SampleChallengesPre
    rw [e1di,e1si,e1dx]
    refine ⟨cx.stackOk hat hle, cx.rcAt hat hle, ht1, cx.tstateOk hat hle,
      outFb h hf1 hle (by native_decide) (by omega), got_atC h (by native_decide) hf1 hle ?_⟩
    intro l hl b hb
    have hl' : l ∈ (["memcpy", "memset"] : List Label) := List.mem_cons.mpr (.inl (List.mem_singleton.mp hl))
    have ha := ((pre_got h).1 l hl').2.2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact ha _ (by simp)
    · exact ha _ (by simp)
    · exact got_apart_frame (pre_got h) (pre_stack h) hl' (ob := 32) (len := 24*(reg m0 .rsi).toNat)
        N_ge (by omega)
    · exact ha _ (by simp)
  refine Fr.call (c := 16) (Nc := sampleChallengesStack) (lo := 32) (len := 48)
    (X := fun q ↦ InRange (off (fb m0) 32) (24*(reg m0 .rsi).toNat) q ∨
      InRange (reg m0 .rdi) tstateBytes q)
    (pre_stack h) N_ge (by native_decide) hle (slots_call (by native_decide) (by native_decide)) (by native_decide)
    (outs_not_frame h) (fun _ hq ↦ hq.elim (fun hq ↦ .inr (inRange_mono hq hn)) (fun hq ↦ .inl (.inl hq)))
    (hsm a s) hf1 hp1 hpre ?_ ?_
  · intro d' hq
    exact ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun _ hq' ↦ by
      rw [e1si,e1dx,e1di] at hq'
      exact hq'.elim (fun hq' ↦ .inr (.inl hq')) fun hq' ↦ hq'.elim (fun hq' ↦ .inr (.inr hq')) .inl,
      hq.2.2⟩
  · intro d2 hf2 hq hs2 hc2
    obtain ⟨y, s', runY, hy, ht⟩ := hq.1
    rw [e1dx] at runY
    rw [e1si] at hy
    rw [e1di] at ht
    have hysz := sampleChallenges_size runY
    have ha2 := hg.transfer ha1 fun oLim hlim hb ↦ keepCallE h hf1 hle hs2 (by omega) hlim
      (fun i hi hq ↦ hq.elim (fun q ↦ fbo_apart h hlim (o' := 32)
        (n' := 24*(reg m0 .rsi).toNat) (by omega) (.inr (by omega)) (fb_byte hi hlim) q)
        (fun q ↦ (fb_not_outs h (by omega)) (.inl q))) hb
    refine runMles hp h hmle hg hysz hf2 ⟨hr1.call hc2, ha2, hy, ht⟩ ?_ cont
    rw [htl.run, runY]; rfl

end

end

end NativeRustcVmX64.Bus.GkrStep
