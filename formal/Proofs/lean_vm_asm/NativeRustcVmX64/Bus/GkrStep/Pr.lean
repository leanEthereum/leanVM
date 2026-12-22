module

public import NativeRustcVmX64.Bus.GkrStep.Head
public import Bridge.NativeRustcVmX64.Code.Vm.ProdE.Names
public meta import NativeRustcVmX64.Bus.GkrStep.Exec
public meta import Bridge.NativeRustcVmX64.Code.Vm.GkrStep
public meta import NativeRustcVmX64.Sumcheck.Common

/-! The three child products and their cubic-field claim check. -/

namespace NativeRustcVmX64.Bus.GkrStep

open NativeRustcX64 hiding BytesAt InRange SameOutside
open NativeRustcX64.Sym NativeRustcVmX64.Vm.GkrStep
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVm (EWAt EWsAt WordAt BytesAt SameOutside InRange)

set_option linter.concreteInstances false

@[expose] public section

structure AtTl (a : NativeRustcVm.Region) (s0 : TState) (g0 : GkrStateW) (m0 : MachineData)
    (xs h0 h1 h2 : Array EW) (s3 : TState) (d : MachineData) : Prop where
  fr : FR m0 24 d
  regs : Regs m0 xs d
  hxs : EWsAt d.dmem (off (fb m0) 200) xs.toList
  r13 : reg d .r13 = off (fb m0) 1928
  size : xs.size + (reg m0 .rsi).toNat ≤ busPointCap
  k0 : EWsAt d.dmem (off (fb m0) 1736) h0.toList
  k1 : EWsAt d.dmem (off (fb m0) 1832) h1.toList
  k2 : EWsAt d.dmem (off (fb m0) 1928) h2.toList
  z0 : h0.size = 2 ^ (reg m0 .rsi).toNat
  z1 : h1.size = 2 ^ (reg m0 .rsi).toNat
  z2 : h2.size = 2 ^ (reg m0 .rsi).toNat
  ts : TStateAt d.dmem (reg m0 .rdi) a s3
  gs : GkrStateWAt d.dmem (reg m0 .rdx) g0
  run : run0 s0 g0 m0 = ((sampleChallenges (reg m0 .rsi).toNat).run s3).bind fun y ↦
    some (⟨#[multilinearEval h0 y.1, multilinearEval h1 y.1, multilinearEval h2 y.1],
      y.1 ++ xs⟩, y.2)

end

public section
set_option Elab.async false

sym_block run_b11 := exec b11 headS
sym_block run_b12 := exec b12 headS
sym_block run_b13 := exec b13 headS
sym_block run_b14 := exec b14 headS
sym_block run_b15 := exec b15 headS
sym_block run_b16 := exec b16 headS
sym_block run_b17 := exec b17 headS

private theorem exit_b11 : exec b11 headS = some (after b11 headS,
    .call NativeRustcVmX64.Vm.ProdE.entryLabel) :=
  run_b11.trans (by rw [after_eq run_b11])
private theorem exit_b12 : exec b12 headS = some (after b12 headS,
    .call NativeRustcVmX64.Vm.ProdE.entryLabel) :=
  run_b12.trans (by rw [after_eq run_b12])
private theorem exit_b13 : exec b13 headS = some (after b13 headS,
    .call NativeRustcVmX64.Vm.ProdE.entryLabel) :=
  run_b13.trans (by rw [after_eq run_b13])
private theorem exit_b14 : exec b14 headS = some (after b14 headS,
    .call NativeRustcVmX64.Vm.PolyEval.entryLabel) :=
  run_b14.trans (by rw [after_eq run_b14])

def StoresWord (S : SState) (r o : Nat) (v : Sym) : Prop :=
  ∀ i : Fin 8, findWrite r (o + i) S.mem = some (v, i.val)

instance (S : SState) (r o : Nat) (v : Sym) : Decidable (StoresWord S r o v) :=
  inferInstanceAs (Decidable (∀ i : Fin 8, findWrite r (o + i) S.mem = some (v, i.val)))

private theorem ok_b11 :
    let S := after b11 headS
    MidOk 2096 16 slots S = true ∧ W0 S [(16, 24)] = true ∧
      Keeps S [.rbx, .rbp, .r12, .r14, .r15] = true ∧
      S.reg .r13 = some (.ptr 0 32) ∧ S.reg .rdi = some (.ptr 0 32) ∧
      S.reg .rsi = some (.ptr 0 1736) ∧ S.reg .rdx = some (.reg .rbp) := by native_decide

private theorem ok_b12 :
    let S := after b12 headS
    MidOk 2096 16 slots S = true ∧ W0 S [(16, 24), (128, 152)] = true ∧
      Keeps S cs6 = true ∧
      S.reg .rdi = some (.reg .r13) ∧ S.reg .rsi = some (.ptr 0 1832) ∧
      S.reg .rdx = some (.reg .rbp) ∧
      StoresWord S 0 128 (.load 0 32 8) ∧ StoresWord S 0 136 (.load 0 40 8) ∧
      StoresWord S 0 144 (.load 0 48 8) := by native_decide

private theorem ok_b13 :
    let S := after b13 headS
    MidOk 2096 16 slots S = true ∧ W0 S [(16, 24), (152, 176)] = true ∧
      Keeps S [.rbx, .rbp, .r12, .r14, .r15] = true ∧
      S.reg .r13 = some (.ptr 0 1928) ∧ S.reg .rdi = some (.reg .r13) ∧
      S.reg .rsi = some (.ptr 0 1928) ∧ S.reg .rdx = some (.reg .rbp) ∧
      StoresWord S 0 152 (.load 0 32 8) ∧ StoresWord S 0 160 (.load 0 40 8) ∧
      StoresWord S 0 168 (.load 0 48 8) := by native_decide

private theorem ok_b14 :
    let S := after b14 headS
    MidOk 2096 16 slots S = true ∧ W0 S [(16, 24), (176, 200)] = true ∧
      Keeps S cs6 = true ∧ S.reg .rdi = some (.ptr 0 32) ∧ S.reg .rsi = some (.ptr 0 128) ∧
      S.reg .rdx = some (.lit 3) ∧ S.reg .rcx = some (.ptr 0 1712) ∧
      StoresWord S 0 176 (.load 0 32 8) ∧ StoresWord S 0 184 (.load 0 40 8) ∧
      StoresWord S 0 192 (.load 0 48 8) := by native_decide

def eqLimbs (claim result : Nat) : SBool := .cmp .eq .W64 (.load 0 claim 8) (.load 0 result 8)

private theorem exit_b15 : exec b15 headS = some (after b15 headS,
    .cond (.not (eqLimbs 120 32)) label_14) :=
  run_b15.trans (by rw [after_eq run_b15]; rfl)
private theorem exit_b16 : exec b16 headS = some (after b16 headS,
    .cond (.not (eqLimbs 112 40)) label_14) :=
  run_b16.trans (by rw [after_eq run_b16]; rfl)
private theorem exit_b17 : exec b17 headS = some (after b17 headS,
    .cond (.not (eqLimbs 104 48)) label_14) :=
  run_b17.trans (by rw [after_eq run_b17]; rfl)

private theorem ok_b15 :
    (after b15 headS).mem = [] ∧ Keeps (after b15 headS) cs6 = true ∧
      MidOk 2096 24 slots (after b15 headS) = true := by native_decide
private theorem ok_b16 :
    (after b16 headS).mem = [] ∧ Keeps (after b16 headS) cs6 = true ∧
      MidOk 2096 24 slots (after b16 headS) = true := by native_decide
private theorem ok_b17 :
    (after b17 headS).mem = [] ∧ Keeps (after b17 headS) cs6 = true ∧
      MidOk 2096 24 slots (after b17 headS) = true := by native_decide


variable {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {m0 : MachineData}

theorem slice_fb {d : MachineData} {o : Nat} {xs : Array EW}
    (hx : EWsAt d.dmem (off (fb m0) o) xs.toList) {n : BitVec 64}
    (hn : n.toNat = xs.size) : slice d (off (fb m0) o) n = xs := by
  unfold slice
  rw [hn, ← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt hx, Array.toArray_toList]

theorem ew_beq (x y : EW) : (x == y) = (x.c0 == y.c0 && x.c1 == y.c1 && x.c2 == y.c2) := by
  cases x; cases y; simp [BEq.beq, instBEqEW.beq, Bool.and_assoc]

theorem cmp_w64 (x y : UInt64) : CmpOp.apply .eq .W64 x.toBitVec y.toBitVec = (x == y) := by
  simp only [CmpOp.apply, low_W64]
  by_cases h : x = y
  · simp [h]
  · simp [h, UInt64.toBitVec_inj]

theorem keepLocal [Labels] (h : GkrStepPre a s0 g0 m0) {d d' : MachineData} {c Nc o dst n : Nat}
    (fr : FR m0 c d) (hle : 2096 - c + Nc ≤ gkrStepStack)
    (hs : SameOutside d.dmem d'.dmem (fun q ↦
      InRange (stackBelow d Nc) Nc q ∨ InRange (off (fb m0) dst) n q))
    {bs : List UInt8} (ho : c ≤ o) (h1 : o + bs.length ≤ 2096) (h2 : dst + n ≤ 2096)
    (hd : o + bs.length ≤ dst ∨ dst + n ≤ o) (hw : BytesAt d.dmem (off (fb m0) o) bs) :
    BytesAt d'.dmem (off (fb m0) o) bs :=
  keepCall h fr hle hs ho h1 (fun _ hi ↦ fbo_apart h h1 h2 hd (fb_byte hi h1)) hw

theorem stores_word [Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {r o n : Nat} {b : BitVec 64} (hr : env.regions[r]? = some (b, n)) (hn : o + 8 ≤ n)
    {v : Sym} (hw : StoresWord S r o v) {w : UInt64} (he : v.eval env = w.toBitVec) :
    WordAt d.dmem (off b o) w := by
  have hw' := wordAt_write hm hr hn (fun i hi ↦ hw ⟨i, hi⟩)
  rwa [he, UInt64.ofBitVec_toBitVec] at hw'

theorem ewCopy [Labels] {d d' : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S : SState} (hm : Match (frameEnv m0 d 2096 rest (fun _ ↦ 0) ret) S d')
    {r o n src : Nat} {b : BitVec 64}
    (hr : (frameEnv m0 d 2096 rest (fun _ ↦ 0) ret).regions[r]? = some (b, n))
    (hn : o + 24 ≤ n) {x : EW} (hx : EWAt d.dmem (off (fb m0) src) x)
    (h0 : StoresWord S r o (.load 0 src 8))
    (h1 : StoresWord S r (o + 8) (.load 0 (src + 8) 8))
    (h2 : StoresWord S r (o + 16) (.load 0 (src + 16) 8)) :
    EWAt d'.dmem (off b o) x := by
  obtain ⟨x0, x1, x2⟩ := ewAt_iff.mp hx
  rw [off_off] at x1 x2
  refine ewAt_iff.mpr ⟨stores_word hm hr (by omega) h0 (loadFb x0), ?_, ?_⟩
  · rw [off_off]
    exact stores_word hm hr (by omega) h1 (loadFb x1)
  · rw [off_off]
    exact stores_word hm hr (by omega) h2 (loadFb x2)

theorem keepIntervals [Labels] {d d' : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S : SState} {r : Nat} (wf : (frameEnv m0 d 2096 rest (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d 2096 rest (fun _ ↦ 0) ret) S d')
    (hmid : MidOk 2096 r slots S = true) {ivs : List (Nat × Nat)} (hw : W0 S ivs = true)
    {o : Nat} {bs : List UInt8} (hn : o + bs.length ≤ 2096)
    (ha : ∀ p ∈ ivs, p.2 ≤ o ∨ o + bs.length ≤ p.1)
    (hb : BytesAt d.dmem (off (fb m0) o) bs) :
    BytesAt d'.dmem (off (fb m0) o) bs :=
  keepB wf hm hmid hn (fun w hmem _ ↦ by
    obtain ⟨_, p, hp, hlo, hhi⟩ := W0_spec hw w hmem
    exact (ha p hp).elim (fun h ↦ .inl (by omega)) (fun h ↦ .inr (by omega))) hb

private theorem productPre [Labels] (h : GkrStepPre a s0 g0 m0) {d : MachineData}
    (fr : FR m0 16 d) {o : Nat} (ho : 56 ≤ o) (hon : o + 96 ≤ 2096)
    (hdi : reg d .rdi = off (fb m0) 32) (hsi : reg d .rsi = off (fb m0) o)
    (hdx : (reg d .rdx).toNat = 2 ^ (reg m0 .rsi).toNat) : ProdEPre d := by
  have hl := le16 (X := prodEStack) (by simp)
  have hpow : 2 ≤ 2 ^ (reg m0 .rsi).toNat ∧ 2 ^ (reg m0 .rsi).toNat ≤ 4 := by
    rcases pre_step h with h | h <;> rw [h] <;> native_decide
  have h24 : 24 * 2 ^ (reg m0 .rsi).toNat ≤ 96 := by omega
  unfold ProdEPre SliceOk EWResultOk EWResultApart
  rw [hdi, hsi, hdx]
  exact ⟨(ctxF h 2080 (by omega)).stackOk (atC h (by omega) fr) hl, hpow.1, hpow.2,
    readFb h fr hl (by omega) (by omega), readFb h fr hl (by native_decide) (by native_decide),
    apartFb h (by native_decide) (by omega) (.inl (by omega))⟩

private theorem polyPre [Labels] (h : GkrStepPre a s0 g0 m0) {d : MachineData}
    (fr : FR m0 16 d) (hdi : reg d .rdi = off (fb m0) 32)
    (hsi : reg d .rsi = off (fb m0) 128) (hdx : reg d .rdx = 3#64)
    (hcx : reg d .rcx = off (fb m0) 1712) : PolyEvalPre d := by
  have hl := le16 (X := polyEvalStack) (by simp)
  unfold PolyEvalPre SliceOk EWResultOk EWResultApart
  rw [hdi, hsi, hdx, hcx]
  exact ⟨(ctxF h 2080 (by omega)).stackOk (atC h (by omega) fr) hl, by native_decide,
    readFb h fr hl (by native_decide) (by native_decide), (readFb h fr hl (by native_decide) (by native_decide)).1,
    (readFb h fr hl (by native_decide) (by native_decide)).2, readFb h fr hl (by native_decide) (by native_decide),
    apartFb h (by native_decide) (by native_decide) (.inl (by native_decide)),
    apartFb h (by native_decide) (by native_decide) (.inl (by native_decide))⟩

private def CoreKept (m0 d d' : MachineData) : Prop :=
  ∀ {o : Nat} {bs : List UInt8}, 104 ≤ o → o + bs.length ≤ 2096 →
    (o + bs.length ≤ 128 ∨ 200 ≤ o) → BytesAt d.dmem (off (fb m0) o) bs →
    BytesAt d'.dmem (off (fb m0) o) bs

private theorem AtPr.transfer [Labels] (h : GkrStepPre a s0 g0 m0)
    {d d' : MachineData} {c cl : EW} {xs h0 h1 h2 : Array EW} {s : TState}
    (p : AtPr a s0 g0 m0 c cl xs h0 h1 h2 s d)
    (fr : FR m0 24 d') (regs : Regs m0 xs d') (ts : TStateAt d'.dmem (reg m0 .rdi) a s)
    (gs : GkrStateWAt d'.dmem (reg m0 .rdx) g0) (hk : CoreKept m0 d d') :
    AtPr a s0 g0 m0 c cl xs h0 h1 h2 s d' := by
  have hl : xs.size ≤ 63 := by
    have := p.size
    unfold busPointCap at this
    omega
  have hpow : 2 ^ (reg m0 .rsi).toNat ≤ 4 := by
    rcases pre_step h with h | h <;> rw [h] <;> native_decide
  have kw {o : Nat} {w : UInt64} (ho : 104 ≤ o) (hh : o + 8 ≤ 128)
      (hw : WordAt d.dmem (off (fb m0) o) w) : WordAt d'.dmem (off (fb m0) o) w :=
    hk (bs := NativeRustcVm.wordBytes w) ho (by rw [NativeRustcVm.length_wordBytes]; omega)
      (.inl (by rwa [NativeRustcVm.length_wordBytes])) hw
  have ke {o : Nat} {ls : List EW} (ho : 200 ≤ o) (hh : o + 24 * ls.length ≤ 2096)
      (hw : EWsAt d.dmem (off (fb m0) o) ls) : EWsAt d'.dmem (off (fb m0) o) ls :=
    hk (bs := ls.flatMap NativeRustcVm.ewBytes) (by omega)
      (by rwa [NativeRustcVm.length_ewsBytes]) (.inr ho) hw
  have hc : EWAt d'.dmem (off (fb m0) 1712) c :=
    hk (bs := NativeRustcVm.ewBytes c) (by native_decide)
      (by simp [NativeRustcVm.length_ewBytes]) (.inr (by native_decide)) p.combiner
  exact ⟨fr, regs, hc, kw (by native_decide) (by native_decide) p.cl120, kw (by native_decide) (by native_decide) p.cl112,
    kw (by native_decide) (by native_decide) p.cl104,
    ke (by native_decide) (by rw [Array.length_toList]; omega) p.hxs, p.size,
    ke (by native_decide) (by rw [Array.length_toList, p.z0]; omega) p.k0,
    ke (by native_decide) (by rw [Array.length_toList, p.z1]; omega) p.k1,
    ke (by native_decide) (by rw [Array.length_toList, p.z2]; omega) p.k2,
    p.z0, p.z1, p.z2, ts, gs, p.run⟩

variable [Host] {k : Nat}

theorem arrayCall (h : GkrStepPre a s0 g0 m0) {N dst : Nat}
    (hN : 2080 + N ≤ gkrStepStack) (hdst : 24 ≤ dst) (hdst' : dst + 24 ≤ 2048)
    {l : Label} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : Spec (Labels.label l) P Q)
    {st : MachineState} {next : Int64} {R : MachineState → Prop} (fr : FR m0 16 st.data)
    (hpc : st.pc = Labels.label l ∧ retOf st.data = next) (hP : P st.data)
    (hout : reg st.data .rdi = off (fb m0) dst)
    (hQ : ∀ d', Q st.data d' → Changes st.data d' N (reg st.data .rdi) 24 ∧ Saved st.data d')
    {s : TState} (hts : TStateAt st.data.dmem (reg m0 .rdi) a s)
    (cont : ∀ d', FR m0 24 d' → Q st.data d' →
      (∀ r, calleeSaved r = true → reg d' r = reg st.data r) →
      (∀ {o : Nat} {bs : List UInt8}, 16 ≤ o → o + bs.length ≤ 2096 →
        (o + bs.length ≤ dst ∨ dst + 24 ≤ o) → BytesAt st.data.dmem (off (fb m0) o) bs →
        BytesAt d'.dmem (off (fb m0) o) bs) →
      TStateAt d'.dmem (reg m0 .rdi) a s →
      SameOutside st.data.dmem d'.dmem (fun q ↦ InRange (stackBelow m0 gkrStepStack) gkrStepStack q) →
      Eventually (step1 Host.exe) R ⟨d', next⟩) :
    Eventually (step1 Host.exe) R st := by
  refine Fr.call (c := 16) (Nc := N) (lo := dst) (len := 24)
    (X := InRange (off (fb m0) dst) 24)
    (pre_stack h) N_ge (by omega) hN (slots_call (by omega) (by omega)) (by omega)
    (outs_not_frame h) (fun _ hx ↦ .inr hx) hspec fr hpc hP ?_ ?_
  · intro d' hq
    have ⟨hc, hsv⟩ := hQ d' hq
    rw [hout] at hc
    exact ⟨NativeRustcVm.SameOutside.mono hc fun _ hq ↦ hq.elim Or.inr Or.inl, hsv⟩
  · intro d' fr' hq hs hcs
    have hconf : ∀ q, (InRange (stackBelow st.data N) N q ∨
        InRange (off (fb m0) dst) 24 q) → InRange (stackBelow m0 gkrStepStack) gkrStepStack q :=
      fun _ hq ↦ hq.elim (calleeStack h (by omega) fr hN) (fbo_stack h (o := dst) (n := 24) (by omega))
    exact cont d' fr' hq hcs (fun ho he hd hb ↦ keepLocal h fr hN hs ho he (by omega) hd hb)
      (tsKeep h (hQ _ hq).2.2 hs (fun q hq ↦ .inl (hconf q hq)) hts) (hs.mono hconf)


private theorem prodCall (h : GkrStepPre a s0 g0 m0)
    (spec : Spec (Labels.label NativeRustcVmX64.Vm.ProdE.entryLabel) ProdEPre ProdEPost)
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    (fr : FR m0 16 st.data) (pc : st.pc = Labels.label NativeRustcVmX64.Vm.ProdE.entryLabel ∧
      retOf st.data = next)
    {s : TState} (ts : TStateAt st.data.dmem (reg m0 .rdi) a s)
    {o : Nat} (ho : 56 ≤ o) (hon : o + 96 ≤ 2096)
    (di : reg st.data .rdi = off (fb m0) 32) (si : reg st.data .rsi = off (fb m0) o)
    (dx : (reg st.data .rdx).toNat = 2 ^ (reg m0 .rsi).toNat)
    {hchild : Array EW} (sz : hchild.size = 2 ^ (reg m0 .rsi).toNat)
    (child : EWsAt st.data.dmem (off (fb m0) o) hchild.toList)
    (cont : ∀ d', FR m0 24 d' → EWAt d'.dmem (off (fb m0) 32) (prodE hchild) →
      (∀ r, calleeSaved r = true → reg d' r = reg st.data r) →
      (∀ {o : Nat} {bs : List UInt8}, 56 ≤ o → o + bs.length ≤ 2096 →
        BytesAt st.data.dmem (off (fb m0) o) bs → BytesAt d'.dmem (off (fb m0) o) bs) →
      TStateAt d'.dmem (reg m0 .rdi) a s →
      SameOutside st.data.dmem d'.dmem (InRange (stackBelow m0 gkrStepStack) gkrStepStack) →
      Eventually (step1 Host.exe) R ⟨d', next⟩) :
    Eventually (step1 Host.exe) R st := by
  refine arrayCall h (le16 (by simp)) (by native_decide) (by native_decide) spec fr pc
    (productPre h fr ho hon di si dx) di (fun _ q ↦ q.2) ts fun d' fr' q cs kp ts' hs ↦ ?_
  have val := q.1
  rw [di, si, slice_fb child (dx.trans sz.symm)] at val
  exact cont d' fr' val cs (fun ho hn hb ↦ kp (by omega) hn (.inr ho) hb) ts' hs

private theorem cmpBlock (hp : Placed code k) (h : GkrStepPre a s0 g0 m0)
    {d : MachineData} {off0 co ro nextOff : Nat} {ds : List Directive} {S : SState}
    (hi : ds.IsInfixAt code off0) (hne : ds ≠ [])
    (he : exec ds headS = some (S, .cond (.not (eqLimbs co ro)) label_14))
    (hn : off0 + ds.length = nextOff) (hm0 : S.mem = []) (hmid : MidOk 2096 24 slots S = true)
    (hk : Keeps S cs6 = true) (fr : FR m0 24 d)
    {u v : UInt64} (hu : WordAt d.dmem (off (fb m0) co) u)
    (hv : WordAt d.dmem (off (fb m0) ro) v)
    (hfail : (u == v) = false → run0 s0 g0 m0 = none)
    (cont : ∀ d', FR m0 24 d' → d'.dmem = d.dmem →
      (∀ r ∈ cs6, reg d' r = reg d r) → (u == v) = true →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d', Host.addrOf (k + nextOff)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d, Host.addrOf (k + off0)⟩ := by
  let ret := (Host.addrOf (k + off0 + ds.length)).toBitVec
  have wf := wf0 h fr.frame.kept ret
  refine exec_then (infix_of hi hne hp) he wf (fun _ hx ↦ by cases hx)
    (match_head fr ret) fun st hm pc ↦ ?_
  obtain ⟨fr', hm'⟩ := FR.block_nil h fr wf hm hmid hm0
  have q : (eqLimbs co ro).eval (frameEnv m0 d 2096 [] (fun _ ↦ 0) ret) = (u == v) := by
    change CmpOp.apply .eq .W64 ((Sym.load 0 co 8).eval _) ((Sym.load 0 ro 8).eval _) = _
    rw [loadFb hu, loadFb hv, cmp_w64]
  change st.pc = (if !((eqLimbs co ro).eval _) then _ else _) at pc
  rw [q] at pc
  cases e : u == v
  · simp only [e, Bool.not_false, ↓reduceIte] at pc
    exact at_pc (pc.trans (hp.label label_14_at)) (fail_spec hp h fr' (hfail e))
  · simp only [e, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at pc
    exact at_pc (pc.trans (next_pc hn)) (cont _ fr' hm' (fun _ hr ↦ kr hm hk hr) e)


omit [Host] in
private theorem regs_kept {d d' : MachineData} {xs : Array EW} (regs : Regs m0 xs d)
    (k : ∀ r ∈ cs6, reg d' r = reg d r) : Regs m0 xs d' :=
  ⟨(k .rbx (by simp [cs6])).trans regs.rbx, (k .r14 (by simp [cs6])).trans regs.r14,
    (k .r15 (by simp [cs6])).trans regs.r15,
    (congrArg BitVec.toNat (k .rbp (by simp [cs6]))).trans regs.rbp,
    (congrArg BitVec.toNat (k .r12 (by simp [cs6]))).trans regs.r12⟩

private theorem keepCore {d d' : MachineData} {ret : BitVec 64} {S : SState} {ivs : List (Nat × Nat)}
    (wf : (frameEnv m0 d 2096 [] (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d 2096 [] (fun _ ↦ 0) ret) S d')
    (hmid : MidOk 2096 16 slots S = true) (hw : W0 S ivs = true)
    (ivs' : ∀ p ∈ ivs, p.2 ≤ 24 ∨ (128 ≤ p.1 ∧ p.2 ≤ 200)) :
    CoreKept m0 d d' :=
  fun ho hn hd hb ↦ keepIntervals wf hm hmid hw hn (fun p hp ↦ by
    rcases ivs' p hp with hh | ⟨ha, he⟩
    · exact .inl (by omega)
    · exact hd.elim (fun h ↦ .inr (by omega)) (fun h ↦ .inl (by omega))) hb

private theorem checkClaim (hp : Placed code k) (h : GkrStepPre a s0 g0 m0)
    {d : MachineData} {c cl : EW} {xs h0 h1 h2 : Array EW} {s : TState}
    (p : AtPr a s0 g0 m0 c cl xs h0 h1 h2 s d)
    (r13 : reg d .r13 = off (fb m0) 1928)
    (val : EWAt d.dmem (off (fb m0) 32) (polyEval #[prodE h0, prodE h1, prodE h2] c))
    (cont : ∀ d', AtTl a s0 g0 m0 xs h0 h1 h2 s d' →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d', Host.addrOf (k + b18Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d, Host.addrOf (k + b15Offset)⟩ := by
  let v := polyEval #[prodE h0, prodE h1, prodE h2] c
  have hr : run0 s0 g0 m0 = if (cl.c0 == v.c0 && cl.c1 == v.c1 && cl.c2 == v.c2) then
      ((sampleChallenges (reg m0 .rsi).toNat).run s).bind fun y ↦
        some (⟨#[multilinearEval h0 y.1, multilinearEval h1 y.1, multilinearEval h2 y.1],
          y.1 ++ xs⟩, y.2)
    else none := by
    rw [p.run, gkrFinish, ew_beq]
  obtain ⟨v0, v1, v2⟩ := ewAt_iff.mp val
  rw [off_off] at v1 v2
  obtain ⟨m15, k15, f15⟩ := ok_b15
  refine cmpBlock hp h b15_in_code (by simp [b15]) exit_b15 b15_next m15 f15 k15 p.fr
    p.cl120 v0 (fun hf ↦ by rw [hr, hf]; rfl) fun d1 fr1 dm1 rg1 e0 ↦ ?_
  obtain ⟨m16, k16, f16⟩ := ok_b16
  refine cmpBlock hp h b16_in_code (by simp [b16]) exit_b16 b16_next m16 f16 k16 fr1
    (by rw [dm1]; exact p.cl112) (by rw [dm1]; exact v1)
    (fun hf ↦ by rw [hr, e0, hf]; rfl) fun d2 fr2 dm2 rg2 e1 ↦ ?_
  obtain ⟨m17, k17, f17⟩ := ok_b17
  refine cmpBlock hp h b17_in_code (by simp [b17]) exit_b17 b17_next m17 f17 k17 fr2
    (by rw [dm2, dm1]; exact p.cl104) (by rw [dm2, dm1]; exact v2)
    (fun hf ↦ by rw [hr, e0, e1, hf]; rfl) fun d3 fr3 dm3 rg3 e2 ↦ ?_
  have dm : d3.dmem = d.dmem := dm3.trans (dm2.trans dm1)
  have rg : ∀ r ∈ cs6, reg d3 r = reg d r := fun r h ↦ (rg3 r h).trans ((rg2 r h).trans (rg1 r h))
  exact cont d3 ⟨fr3, regs_kept p.regs rg, by rw [dm]; exact p.hxs,
    (rg .r13 (by simp [cs6])).trans r13, p.size, by rw [dm]; exact p.k0, by rw [dm]; exact p.k1,
    by rw [dm]; exact p.k2, p.z0, p.z1, p.z2, by rw [dm]; exact p.ts, by rw [dm]; exact p.gs,
    by rw [hr, e0, e1, e2]; rfl⟩

private theorem productBlockFrame (h : GkrStepPre a s0 g0 m0)
    {d d' : MachineData} {ret : BitVec 64} {S : SState} {ivs : List (Nat × Nat)}
    (wf : (frameEnv m0 d 2096 [] (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d 2096 [] (fun _ ↦ 0) ret) S d')
    (mid : MidOk 2096 16 slots S = true) (hw : W0 S ivs = true)
    (ivs' : ∀ p ∈ ivs, p.2 ≤ 24 ∨ (128 ≤ p.1 ∧ p.2 ≤ 200))
    (fr : FR m0 24 d) {s : TState} (ts : TStateAt d.dmem (reg m0 .rdi) a s)
    (gs : GkrStateWAt d.dmem (reg m0 .rdx) g0) :
    FR m0 16 d' ∧ CoreKept m0 d d' ∧ TStateAt d'.dmem (reg m0 .rdi) a s ∧
      GkrStateWAt d'.dmem (reg m0 .rdx) g0 := by
  obtain ⟨fr', hs⟩ := fr.block0 (pre_stack h) N_ge wf hm mid slots_le
    (fun w hw' ↦ (W0_spec hw w hw').1)
  exact ⟨fr', keepCore wf hm mid hw ivs', tsKeep h (hm.kept wf) hs (fun _ hq ↦ .inl (fb_stack h hq)) ts,
    gsKeep h hs (fun _ hq ↦ .inl (fb_stack h hq)) gs⟩

omit [Host] in
private theorem keepChild {d d' : MachineData} (hk : CoreKept m0 d d') {o : Nat}
    {ls : List EW} (ho : 200 ≤ o) (hn : o + 24 * ls.length ≤ 2096)
    (hw : EWsAt d.dmem (off (fb m0) o) ls) : EWsAt d'.dmem (off (fb m0) o) ls :=
  hk (bs := ls.flatMap NativeRustcVm.ewBytes) (by omega)
    (by rwa [NativeRustcVm.length_ewsBytes]) (.inr ho) hw

omit [Host] in
private theorem ews3 {d : Mem 64} {o : Nat} {x y z : EW}
    (hx : EWAt d (off (fb m0) o) x) (hy : EWAt d (off (fb m0) (o + 24)) y)
    (hz : EWAt d (off (fb m0) (o + 48)) z) :
    EWsAt d (off (fb m0) o) [x, y, z] := by
  refine ewsAt_cons.mpr ⟨hx, ?_⟩
  rw [off_off]
  refine ewsAt_cons.mpr ⟨hy, ?_⟩
  rw [off_off]
  exact NativeRustcVm.ewsAt_singleton.mpr hz

/-- Compute the three products, evaluate at the combiner, and compare the entire cubic claim. -/
theorem pr_spec (hp : Placed code k) (h : GkrStepPre a s0 g0 m0)
    (hpr : Spec (Labels.label NativeRustcVmX64.Vm.ProdE.entryLabel) ProdEPre ProdEPost)
    (hpe : Spec (Labels.label NativeRustcVmX64.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (htl : ∀ xs h0 h1 h2 s d, AtTl a s0 g0 m0 xs h0 h1 h2 s d →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d, Host.addrOf (k + b18Offset)⟩)
    {d : MachineData} {c cl : EW} {xs h0 h1 h2 : Array EW} {s : TState}
    (p : AtPr a s0 g0 m0 c cl xs h0 h1 h2 s d) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d, Host.addrOf (k + b11Offset)⟩ := by
  have hl : 2 ^ (reg m0 .rsi).toNat ≤ 4 := by
    rcases pre_step h with h | h <;> rw [h] <;> native_decide
  have h0b : 1736 + 24 * h0.toList.length ≤ 2096 := by rw [Array.length_toList, p.z0]; omega
  have h1b : 1832 + 24 * h1.toList.length ≤ 2096 := by rw [Array.length_toList, p.z1]; omega
  have h2b : 1928 + 24 * h2.toList.length ≤ 2096 := by rw [Array.length_toList, p.z2]; omega
  have wf0' := wf0 h p.fr.frame.kept (Host.addrOf (k + b11Offset + b11.length)).toBitVec
  refine exec_then (infix_of b11_in_code (by simp [b11]) hp) exit_b11 wf0' (fun _ _ ↦ rfl)
    (match_head p.fr _) fun st0 hm0 pc0 ↦ ?_
  obtain ⟨mid0, w0, k0, r130, di0, si0, dx0⟩ := ok_b11
  obtain ⟨fr0, kp0, ts0, gs0⟩ := productBlockFrame h wf0' hm0 mid0 w0 (by simp) p.fr p.ts p.gs
  refine prodCall h hpr fr0 pc0 ts0 (by native_decide) (by native_decide)
    ((rv hm0 di0).trans (eval_ptr0 32)) ((rv hm0 si0).trans (eval_ptr0 1736))
    ((congrArg BitVec.toNat (rv hm0 dx0)).trans p.regs.rbp) p.z0
    (keepChild kp0 (by native_decide) h0b p.k0) fun d1 fr1 v0 cs1 kp1 ts1 hs1 ↦ ?_
  have p1 := AtPr.transfer h p fr1 ((p.regs.block hm0 k0).call cs1) ts1
    (gsKeep h hs1 (fun _ hq ↦ .inl hq) gs0) (fun ho hn hd hb ↦ kp1 (by omega) hn (kp0 ho hn hd hb))
  have r131 := (cs1 .r13 rfl).trans ((rv hm0 r130).trans (eval_ptr0 32))
  have wf1 := wf0 h fr1.frame.kept (Host.addrOf (k + b12Offset + b12.length)).toBitVec
  refine exec_at (infix_of b12_in_code (by simp [b12]) hp) exit_b12 wf1 (fun _ _ ↦ rfl)
    (next_pc b11_next) (match_head fr1 _) fun st1 hm1 pc1 ↦ ?_
  obtain ⟨mid1, w1, k1, di1, si1, dx1, w10, w11, w12⟩ := ok_b12
  obtain ⟨fr1', kp1', ts1', gs1'⟩ := productBlockFrame h wf1 hm1 mid1 w1 (by simp) fr1 p1.ts p1.gs
  have v0' := ewCopy hm1 (r := 0) (o := 128) rfl (by native_decide) v0 w10 w11 w12
  refine prodCall h hpr fr1' pc1 ts1' (by native_decide) (by native_decide)
    ((rv hm1 di1).trans r131) ((rv hm1 si1).trans (eval_ptr0 1832))
    ((congrArg BitVec.toNat (rv hm1 dx1)).trans p1.regs.rbp) p.z1
    (keepChild kp1' (by native_decide) h1b p1.k1) fun d2 fr2 v1 cs2 kp2 ts2 hs2 ↦ ?_
  have p2 := AtPr.transfer h p1 fr2 ((regs_kept p1.regs (fun _ hr ↦ kr hm1 k1 hr)).call cs2) ts2
    (gsKeep h hs2 (fun _ hq ↦ .inl hq) gs1') (fun ho hn hd hb ↦ kp2 (by omega) hn (kp1' ho hn hd hb))
  have r132 := (cs2 .r13 rfl).trans ((kr hm1 k1 (by simp [cs6] : .r13 ∈ _)).trans r131)
  have v02 : EWAt d2.dmem (off (fb m0) 128) (prodE h0) :=
    kp2 (bs := NativeRustcVm.ewBytes _) (by native_decide) (by simp [NativeRustcVm.length_ewBytes]) v0'
  have wf2 := wf0 h fr2.frame.kept (Host.addrOf (k + b13Offset + b13.length)).toBitVec
  refine exec_at (infix_of b13_in_code (by simp [b13]) hp) exit_b13 wf2 (fun _ _ ↦ rfl)
    (next_pc b12_next) (match_head fr2 _) fun st2 hm2 pc2 ↦ ?_
  obtain ⟨mid2, w2, k2, r133, di2, si2, dx2, w20, w21, w22⟩ := ok_b13
  obtain ⟨fr2', kp2', ts2', gs2'⟩ := productBlockFrame h wf2 hm2 mid2 w2 (by simp) fr2 p2.ts p2.gs
  have v1' := ewCopy hm2 (r := 0) (o := 152) rfl (by native_decide) v1 w20 w21 w22
  have v02' : EWAt st2.data.dmem (off (fb m0) 128) (prodE h0) :=
    keepIntervals wf2 hm2 mid2 w2 (bs := NativeRustcVm.ewBytes _) (by simp [NativeRustcVm.length_ewBytes])
      (by simp [NativeRustcVm.length_ewBytes]) v02
  refine prodCall h hpr fr2' pc2 ts2' (by native_decide) (by native_decide)
    ((rv hm2 di2).trans r132) ((rv hm2 si2).trans (eval_ptr0 1928))
    ((congrArg BitVec.toNat (rv hm2 dx2)).trans p2.regs.rbp) p.z2
    (keepChild kp2' (by native_decide) h2b p2.k2) fun d3 fr3 v2 cs3 kp3 ts3 hs3 ↦ ?_
  have p3 := AtPr.transfer h p2 fr3 ((p2.regs.block hm2 k2).call cs3) ts3
    (gsKeep h hs3 (fun _ hq ↦ .inl hq) gs2') (fun ho hn hd hb ↦ kp3 (by omega) hn (kp2' ho hn hd hb))
  have r13' := (cs3 .r13 rfl).trans ((rv hm2 r133).trans (eval_ptr0 1928))
  have v03 : EWAt d3.dmem (off (fb m0) 128) (prodE h0) :=
    kp3 (bs := NativeRustcVm.ewBytes _) (by native_decide) (by simp [NativeRustcVm.length_ewBytes]) v02'
  have v13 : EWAt d3.dmem (off (fb m0) 152) (prodE h1) :=
    kp3 (bs := NativeRustcVm.ewBytes _) (by native_decide) (by simp [NativeRustcVm.length_ewBytes]) v1'
  have wf3 := wf0 h fr3.frame.kept (Host.addrOf (k + b14Offset + b14.length)).toBitVec
  refine exec_at (infix_of b14_in_code (by simp [b14]) hp) exit_b14 wf3 (fun _ _ ↦ rfl)
    (next_pc b13_next) (match_head fr3 _) fun st3 hm3 pc3 ↦ ?_
  obtain ⟨mid3, w3, k3, di3, si3, dx3, cx3, w30, w31, w32⟩ := ok_b14
  obtain ⟨fr3', kp3', ts3', gs3'⟩ := productBlockFrame h wf3 hm3 mid3 w3 (by simp) fr3 p3.ts p3.gs
  have v2' := ewCopy hm3 (r := 0) (o := 176) rfl (by native_decide) v2 w30 w31 w32
  have v04 : EWAt st3.data.dmem (off (fb m0) 128) (prodE h0) :=
    keepIntervals wf3 hm3 mid3 w3 (bs := NativeRustcVm.ewBytes _) (by simp [NativeRustcVm.length_ewBytes])
      (by simp [NativeRustcVm.length_ewBytes]) v03
  have v14 : EWAt st3.data.dmem (off (fb m0) 152) (prodE h1) :=
    keepIntervals wf3 hm3 mid3 w3 (bs := NativeRustcVm.ewBytes _) (by simp [NativeRustcVm.length_ewBytes])
      (by simp [NativeRustcVm.length_ewBytes]) v13
  have coeff : EWsAt st3.data.dmem (off (fb m0) 128) (#[prodE h0, prodE h1, prodE h2].toList) :=
    ews3 v04 v14 v2'
  have cb : EWAt st3.data.dmem (off (fb m0) 1712) c :=
    kp3' (bs := NativeRustcVm.ewBytes _) (by native_decide) (by simp [NativeRustcVm.length_ewBytes])
      (.inr (by native_decide)) p3.combiner
  have di := (rv hm3 di3).trans (eval_ptr0 32)
  have si := (rv hm3 si3).trans (eval_ptr0 128)
  have dx : reg st3.data .rdx = 3#64 := rv hm3 dx3
  have cx := (rv hm3 cx3).trans (eval_ptr0 1712)
  refine arrayCall h (le16 (by simp)) (by native_decide) (by native_decide) hpe fr3' pc3
    (polyPre h fr3' di si dx cx) di (fun _ q ↦ q.2) ts3' fun d4 fr4 q4 cs4 kp4 ts4 hs4 ↦ ?_
  have p4 := AtPr.transfer h p3 fr4 ((regs_kept p3.regs (fun _ hr ↦ kr hm3 k3 hr)).call cs4) ts4
    (gsKeep h hs4 (fun _ hq ↦ .inl hq) gs3')
    (fun ho hn hd hb ↦ kp4 (by omega) hn (.inr (by omega)) (kp3' ho hn hd hb))
  have r134 := (cs4 .r13 rfl).trans ((kr hm3 k3 (by simp [cs6] : .r13 ∈ _)).trans r13')
  have val := q4.1
  rw [di, si, slice_fb coeff (by rw [dx]; rfl), cx, NativeRustcVm.ewOf_of_ewAt cb] at val
  exact at_pc (next_pc b14_next) (checkClaim hp h p4 r134 val (htl xs h0 h1 h2 s))

end

end NativeRustcVmX64.Bus.GkrStep
