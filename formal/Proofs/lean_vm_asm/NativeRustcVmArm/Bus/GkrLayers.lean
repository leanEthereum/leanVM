module

public import Bridge.NativeRustcVmArm.Code.Vm.GkrLayers.Names
public import Bridge.NativeRustcVmArm.Code.Vm.GkrStep.Names
public import NativeRustcVmArm.Bus.GkrLayers.Exec
public import NativeRustcVmArm.Bus.GkrCommon
public import NativeRustcVmArm.Bus.GkrModel

/-!
# `gkr_layers`

`b0` returns immediately for depth zero. The framed loop keeps the state in X19, the depth
in X20 and the transcript in X21. An odd depth calls `gkr_step` with one level; an even depth
calls it with two. A successful call subtracts the step at `b2`; a failed call returns zero.
-/

namespace NativeRustcVmArm.Bus.GkrLayers

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.GkrLayers
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVmArm.Bus.Gkr
open NativeRustcVmArm.Sumcheck (Ctx At)

public section

/-- The frame's saved registers. -/
abbrev slots : List (Nat × XReg) := [(0, .X30), (8, .X21), (16, .X20), (24, .X19)]

/-- The callee-saved registers it does not save. -/
abbrev keep : List XReg := [.X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29]

theorem keep_callee : ∀ r ∈ keep, calleeSaved r = true := by native_decide

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 32 := by native_decide

/-- The outputs: the `TState` (X0) and the `GkrStateW` (X2). -/
@[expose] def outs (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange m0.regs.X0.toBitVec tstateBytes q ∨ InRange m0.regs.X2.toBitVec gkrStateBytes q

/-- The state of the walk with `n` levels left, before or after updating X20. -/
structure Walk [Labels] (a : NativeRustcVm.Region) (s0 : TState) (g0 : GkrStateW) (m0 : MachineData)
    (n : Nat) (m : MachineData) : Prop where
  fr : Fr m0 32 gkrLayersStack slots keep (outs m0) m
  x19 : m.regs.getXReg .X19 = m0.regs.X2
  x21 : m.regs.getXReg .X21 = m0.regs.X0
  st : ∃ g s, (gkrLayers m0.regs.X1.toNat g0).run s0 = (gkrLayers n g).run s ∧
    TStateAt m.dmem m0.regs.X0.toBitVec a s ∧ GkrStateWAt m.dmem m0.regs.X2.toBitVec g ∧
    g.point.size + n ≤ busPointCap

/-- `cmp x, #v` equal: the word is `v`. -/
theorem cmp_eq_lit (x : UInt64) (v : Nat) (hv : v < 2 ^ 64) :
    CmpOp.eq.apply .W64 x.toBitVec (BitVec.ofNat 64 v) = decide (x.toNat = v) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hv]
  rfl

theorem N_eq [Labels] : gkrLayersStack = 32 + gkrStepStack := rfl

theorem N_ge [Labels] : 32 ≤ gkrLayersStack := by rw [N_eq]; omega

end

public section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {m0 : MachineData} {k : Nat}

/-- What `gkr_layers` reaches. -/
abbrev Goal (a : NativeRustcVm.Region) (s0 : TState) (g0 : GkrStateW) (m0 : MachineData) (st : MachineState) :
    Prop :=
  st.pc = retOf m0 ∧ GkrLayersPost a s0 g0 m0 st.data

/-- The entry's context. -/
theorem ctx (h : GkrLayersPre a s0 g0 m0) : Ctx m0 m0.regs.X0.toBitVec a gkrLayersStack 32 :=
  ctx_of h.1 h.2.1 h.2.2.1 h.2.2.2.1 N_ge rfl

theorem outs_not_rc (h : GkrLayersPre a s0 g0 m0) :
    ∀ q, outs m0 q → ¬InRange rcAddr 192 q := fun _ hq ↦
  hq.elim (fun hq ↦ (ctx h).not_rc_tstate hq) fun hq ↦ out_not_rc (ctx h) h.2.2.2.2.2.1 hq

theorem outs_not_frame (h : GkrLayersPre a s0 g0 m0) :
    ∀ q, outs m0 q → ¬InRange (base m0 32) 32 q := fun _ hq ↦
  hq.elim (fun hq ↦ tstate_not_frame (ctx h) hq) fun hq ↦ out_not_frame (ctx h) h.2.2.2.2.2.1 hq

/-- A framed return: the epilogue keeps both results and restores the caller's registers. -/
private theorem exit_gen (h : GkrLayersPre a s0 g0 m0) {m : MachineData}
    (hfr : Fr m0 32 gkrLayersStack slots keep (outs m0) m) {ds : List Directive} {j : Nat}
    {S' : SState} (hk : ds.IsInfixAt Host.prog j) (hx : exec ds headS = some (S', .ret))
    (hmem : S'.mem = []) (hok : exitOk S' 32 slots keep = true) {flag : Sym}
    (h0 : S'.reg .X0 = some flag)
    (hflag : flag.eval (Env.ofMachine m [(base m0 32, 32)]) =
      (okWord ((gkrLayers m0.regs.X1.toNat g0).run s0).isSome).toBitVec)
    (hresult : ∀ g' s', (gkrLayers m0.regs.X1.toNat g0).run s0 = some (g', s') →
        TStateAt m.dmem m0.regs.X0.toBitVec a s' ∧ GkrStateWAt m.dmem m0.regs.X2.toBitVec g') :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m, Host.addrOf j⟩ := by
  have hwf := Bus.wf_frame h.1 N_ge hfr.kept
  have hm := Bus.match_frame h.1 N_ge rfl hfr.sp
  refine exec_then hk hx hwf hm fun st hm' hpc ↦ ?_
  obtain ⟨hret, hsv⟩ := hfr.exit hm' hwf hok
  have hd : st.data.dmem = m.dmem := hm'.dmem_eq hwf hmem
  refine .done _ ⟨by simp only [PcOk] at hpc; rw [hpc, hret],
    UInt64.toBitVec_inj.mp ((hm'.regs .X0 _ h0).trans hflag),
    fun g' s' hr ↦ hd.symm ▸ hresult g' s' hr, ?_, hsv⟩
  rw [hd]
  exact NativeRustcVm.SameOutside.mono hfr.same fun _ hq ↦ hq.elim (fun hs ↦ .inr (.inr hs))
    (fun ho ↦ ho.elim Or.inl (fun hp ↦ .inr (.inl hp)))

private theorem return_fail (hp : Placed code k) (h : GkrLayersPre a s0 g0 m0) {m : MachineData}
    (hf : Fr m0 32 gkrLayersStack slots keep (outs m0) m)
    (hr : (gkrLayers m0.regs.X1.toNat g0).run s0 = none) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0)
      ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.GkrLayers.b13Offset)⟩ :=
  exit_gen h hf (b13_in_code.trans hp.1 (by simp [b13])) run_b13 rfl (by native_decide) rfl
    (by rw [hr]; rfl) (by intro g' s' h'; rw [hr] at h'; cases h')

private theorem return_flag (hp : Placed code k) (h : GkrLayersPre a s0 g0 m0) {m : MachineData}
    (hf : Fr m0 32 gkrLayersStack slots keep (outs m0) m)
    (hr : m.regs.X0 = okWord ((gkrLayers m0.regs.X1.toNat g0).run s0).isSome)
    (hresult : ∀ g' s', (gkrLayers m0.regs.X1.toNat g0).run s0 = some (g', s') →
      TStateAt m.dmem m0.regs.X0.toBitVec a s' ∧ GkrStateWAt m.dmem m0.regs.X2.toBitVec g') :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0)
      ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.GkrLayers.b12Offset)⟩ :=
  exit_gen h hf (b12_in_code.trans hp.1 (by simp [b12])) run_b12 rfl (by native_decide) rfl
    (congrArg UInt64.toBitVec hr) hresult

private theorem return_some (hp : Placed code k) (h : GkrLayersPre a s0 g0 m0) {m : MachineData}
    (hw : Walk a s0 g0 m0 0 m) : Eventually (step1 Host.exe) (Goal a s0 g0 m0)
      ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.GkrLayers.b11Offset)⟩ := by
  obtain ⟨g, s, hr, hts, hgs, -⟩ := hw.st
  rw [gkrLayers_zero] at hr
  refine Fr.runBlock h.1 N_ge rfl hw.fr (b11_in_code.trans hp.1 (by simp [b11])) run_b11 rfl rfl
    (by native_decide) (by native_decide) fun st hf hd hm hpc ↦ ?_
  simp only [PcOk] at hpc
  refine at_pc (hpc.trans rfl) (return_flag hp h hf ?_ ?_)
  · rw [hr]; exact UInt64.toBitVec_inj.mp (hm.regs .X0 _ rfl)
  · intro g' s' he
    rw [hr] at he
    cases he
    rw [hd]
    exact ⟨hts, hgs⟩


/-- **A call to `gkr_step`** from the frame. -/
theorem step_call (h : GkrLayersPre a s0 g0 m0)
    (hstep : ∀ s g, Spec (Labels.label NativeRustcVmArm.Vm.GkrStep.entryLabel) (GkrStepPre a s g) (GkrStepPost a s g))
    {st : MachineState} {next : Int64} {R : MachineState → Prop} {g : GkrStateW} {s : TState}
    (hfr : Fr m0 32 gkrLayersStack slots keep (outs m0) st.data)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.GkrStep.entryLabel ∧ retOf st.data = next)
    (h0 : st.data.regs.X0 = m0.regs.X0) (h2 : st.data.regs.X2 = m0.regs.X2)
    (h1 : st.data.regs.X1.toNat = 1 ∨ st.data.regs.X1.toNat = 2)
    (hsz : g.point.size + st.data.regs.X1.toNat ≤ busPointCap)
    (hts : TStateAt st.data.dmem m0.regs.X0.toBitVec a s)
    (hgs : GkrStateWAt st.data.dmem m0.regs.X2.toBitVec g)
    (cont : ∀ m2, Fr m0 32 gkrLayersStack slots keep (outs m0) m2 →
      GkrStepPost a s g st.data m2 →
      (∀ r, calleeSaved r = true → m2.regs.getXReg r = st.data.regs.getXReg r) →
      Eventually (step1 Host.exe) R ⟨m2, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have c := ctx h
  have hat := Fr.at_ c hfr (outs_not_rc h)
  have hle : 32 + gkrStepStack ≤ gkrLayersStack := le_of_eq N_eq.symm
  refine Fr.callSpec hfr c.spN hle keep_callee slots_le (outs_not_frame h) (hstep s g) hpc ?_
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun q hq' ↦ ?_, hq.2.2.2⟩) cont
  · refine ⟨hfr.stackOk h.1 rfl hle, c.rcAt hat hle, ?_, ?_, h1, hsz, ?_, ?_⟩
    · rw [h0]; exact hts
    · rw [h0]; exact c.tstateOk hat hle
    · rw [h0, h2]; exact c.outOk_sub hat hle h.2.2.2.2.2.1
    · rw [h2]; exact hgs
  · rw [h0, h2] at hq'
    rcases hq' with hq' | hq' | hq'
    · exact .inr (.inl hq')
    · exact .inr (.inr hq')
    · exact .inl hq'

private theorem Walk.keep {n : Nat} {m m' : MachineData} (hw : Walk a s0 g0 m0 n m)
    (hf : Fr m0 32 gkrLayersStack slots keep (outs m0) m') (hd : m'.dmem = m.dmem)
    (e19 : m'.regs.getXReg .X19 = m.regs.getXReg .X19)
    (e21 : m'.regs.getXReg .X21 = m.regs.getXReg .X21) : Walk a s0 g0 m0 n m' :=
  ⟨hf, e19.trans hw.x19, e21.trans hw.x21, hd.symm ▸ hw.st⟩

omit [Host] in
/-- Bit `0` of a word's low half: the word is odd. -/
theorem odd_bit (q : UInt64) :
    (low .W32 q.toBitVec).getLsbD 0 = decide (q.toNat % 2 = 1) := by
  rw [NativeRustcVmArm.Sumcheck.getLsbD_low_zero]
  have e : q % 2 = 0 ↔ q.toNat % 2 = 0 := by
    constructor
    · intro h; have := congrArg UInt64.toNat h; simpa [UInt64.toNat_mod] using this
    · intro h; apply UInt64.toNat_inj.mp; simpa [UInt64.toNat_mod] using h
  by_cases h1 : q.toNat % 2 = 1
  · have : q % 2 ≠ 0 := fun e' ↦ by have := e.mp e'; omega
    simp [this, h1]
  · have : q % 2 = 0 := e.mpr (by omega)
    simp [this, h1]

omit [Host] in
private theorem layers_next {n : Nat} (hn : 0 < n) (g : GkrStateW) (s : TState) :
    let d := if n % 2 = 1 then 1 else 2
    (gkrLayers n g).run s = ((gkrStep d g).run s).bind fun p ↦ (gkrLayers (n - d) p.1).run p.2 := by
  match n with
  | 0 => omega
  | 1 =>
    simp only [gkrLayers_one, show 1 % 2 = 1 by native_decide, ↓reduceIte, Nat.sub_self, gkrLayers_zero]
    cases (gkrStep 1 g).run s <;> rfl
  | n + 2 =>
    by_cases h : n % 2 = 1
    · simp only [show (n + 2) % 2 = 1 by omega, ↓reduceIte,
        show n + 2 - 1 = n + 1 by omega, gkrLayers_odd h]
    · simp only [show ¬ (n + 2) % 2 = 1 by omega, ↓reduceIte,
        Nat.add_sub_cancel, gkrLayers_even (by omega : n % 2 = 0)]

private theorem advance (hp : Placed code k) (h : GkrLayersPre a s0 g0 m0) {n : Nat} {m : MachineData}
    (hw : Walk a s0 g0 m0 n m)
    (hsum : ((m.regs.getXReg .X8).toBitVec + (m.regs.getXReg .X20).toBitVec).toNat = n)
    (next : ∀ (m' : MachineData), 0 < n → (m'.regs.getXReg .X20).toNat = n → Walk a s0 g0 m0 n m' →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0)
        ⟨m', Host.addrOf (k + NativeRustcVmArm.Vm.GkrLayers.b3Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0)
      ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.GkrLayers.b2Offset)⟩ := by
  refine Fr.runBlock h.1 N_ge rfl hw.fr (b2_in_code.trans hp.1 (by simp [b2])) run_b2 rfl rfl
    (by native_decide) (by native_decide) fun st hf hd hm hpc ↦ ?_
  have hw' := hw.keep hf hd (reg_of hm rfl) (reg_of hm rfl)
  have hc : SBool.eval (Env.ofMachine m [(base m0 32, 32)])
      (.cmp .eq .W64 (.bin .add .W64 (.reg .X8) (.reg .X20)) (.lit 0)) = decide (n = 0) := by
    sym_simp
    change (((m.regs.getXReg .X8).toBitVec + (m.regs.getXReg .X20).toBitVec) == 0#64) = _
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, hsum]
    rfl
  simp only [PcOk, hc] at hpc
  by_cases hn : n = 0
  · simp only [hn, decide_true, ↓reduceIte] at hpc
    exact at_pc (hpc.trans (hp.label (j := b11Offset) label_9_at)) (return_some hp h (hn ▸ hw'))
  · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc
    refine at_pc (hpc.trans rfl) (next _ (by omega) ?_ hw')
    rw [← UInt64.toNat_toBitVec, hm.regs .X20 _ rfl]
    sym_simp
    exact hsum

private theorem dec_one (hp : Placed code k) (h : GkrLayersPre a s0 g0 m0) {n : Nat} {m : MachineData}
    (hw : Walk a s0 g0 m0 (n - 1) m) (hn : 0 < n) (h20 : (m.regs.getXReg .X20).toNat = n)
    (next : ∀ (m' : MachineData), 0 < n - 1 → (m'.regs.getXReg .X20).toNat = n - 1 →
      Walk a s0 g0 m0 (n - 1) m' → Eventually (step1 Host.exe) (Goal a s0 g0 m0)
        ⟨m', Host.addrOf (k + NativeRustcVmArm.Vm.GkrLayers.b3Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0)
      ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.GkrLayers.b9Offset)⟩ := by
  refine Fr.runBlock h.1 N_ge rfl hw.fr (b9_in_code.trans hp.1 (by simp [b9])) run_b9 rfl rfl
    (by native_decide) (by native_decide) fun st hf hd hm hpc ↦ ?_
  simp only [PcOk] at hpc
  refine at_pc (hpc.trans (hp.label (j := b2Offset) label_2_at))
    (advance hp h (hw.keep hf hd (reg_of hm rfl) (reg_of hm rfl)) ?_ next)
  rw [hm.regs .X8 _ rfl, reg_of hm (r := .X20) rfl, BitVec.toNat_add]
  change ((2 ^ 64 - 1) + (m.regs.getXReg .X20).toNat) % 2 ^ 64 = n - 1
  have hlt := (m.regs.getXReg .X20).toNat_lt
  omega

private theorem dec_two (hp : Placed code k) (h : GkrLayersPre a s0 g0 m0) {n : Nat} {m : MachineData}
    (hw : Walk a s0 g0 m0 (n - 2) m) (hn : 2 ≤ n) (h20 : (m.regs.getXReg .X20).toNat = n)
    (next : ∀ (m' : MachineData), 0 < n - 2 → (m'.regs.getXReg .X20).toNat = n - 2 →
      Walk a s0 g0 m0 (n - 2) m' → Eventually (step1 Host.exe) (Goal a s0 g0 m0)
        ⟨m', Host.addrOf (k + NativeRustcVmArm.Vm.GkrLayers.b3Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0)
      ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.GkrLayers.b6Offset)⟩ := by
  refine Fr.runBlock h.1 N_ge rfl hw.fr (b6_in_code.trans hp.1 (by simp [b6])) run_b6 rfl rfl
    (by native_decide) (by native_decide) fun st hf hd hm hpc ↦ ?_
  simp only [PcOk] at hpc
  refine at_pc (hpc.trans (hp.label (j := b2Offset) label_2_at))
    (advance hp h (hw.keep hf hd (reg_of hm rfl) (reg_of hm rfl)) ?_ next)
  rw [hm.regs .X8 _ rfl, reg_of hm (r := .X20) rfl, BitVec.toNat_add]
  change ((2 ^ 64 - 2) + (m.regs.getXReg .X20).toNat) % 2 ^ 64 = n - 2
  have hlt := (m.regs.getXReg .X20).toNat_lt
  omega

private theorem step_result (hp : Placed code k) (h : GkrLayersPre a s0 g0 m0)
    {n d : Nat} {m : MachineData} {g : GkrStateW} {s : TState}
    (hd : d = 1 ∨ d = 2) (hle : d ≤ n) (hn : g.point.size + n ≤ busPointCap)
    (hr : (gkrLayers m0.regs.X1.toNat g0).run s0 = ((gkrStep d g).run s).bind
      fun p ↦ (gkrLayers (n - d) p.1).run p.2)
    (hf : Fr m0 32 gkrLayersStack slots keep (outs m0) m)
    (h19 : m.regs.getXReg .X19 = m0.regs.X2)
    (h20 : (m.regs.getXReg .X20).toNat = n) (h21 : m.regs.getXReg .X21 = m0.regs.X0)
    (hflag : m.regs.X0 = okWord ((gkrStep d g).run s).isSome)
    (hok : ∀ g' s', (gkrStep d g).run s = some (g', s') →
      TStateAt m.dmem m0.regs.X0.toBitVec a s' ∧ GkrStateWAt m.dmem m0.regs.X2.toBitVec g')
    (next : ∀ (m' : MachineData), 0 < n - d → (m'.regs.getXReg .X20).toNat = n - d →
      Walk a s0 g0 m0 (n - d) m' → Eventually (step1 Host.exe) (Goal a s0 g0 m0)
        ⟨m', Host.addrOf (k + NativeRustcVmArm.Vm.GkrLayers.b3Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0)
      ⟨m, Host.addrOf (k + if d = 1 then b8Offset else b5Offset)⟩ := by
  have onSuccess : ∀ g' s', (gkrStep d g).run s = some (g', s') → Walk a s0 g0 m0 (n - d) m := by
    intro g' s' h'
    obtain ⟨hts, hgs⟩ := hok _ _ h'
    have hp := (gkrStep_size h').1
    exact ⟨hf, h19, h21, g', s', by simpa only [h', Option.bind_some] using hr, hts, hgs, by omega⟩
  rcases hd with rfl | rfl
  · simp only [↓reduceIte]
    refine Fr.runBlock h.1 N_ge rfl hf (b8_in_code.trans hp.1 (by simp [b8])) run_b8 rfl rfl
      (by native_decide) (by native_decide) fun st hf' hd' hm hpc ↦ ?_
    have hc : SBool.eval (Env.ofMachine m [(base m0 32, 32)]) (.cmp .eq .W32 (.reg .X0) (.lit 0)) =
        !((gkrStep 1 g).run s).isSome := by
      change CmpOp.eq.apply .W32 m.regs.X0.toBitVec 0#64 = _
      rw [hflag]; cases ((gkrStep 1 g).run s).isSome <;> rfl
    simp only [PcOk, hc] at hpc
    cases hs : (gkrStep 1 g).run s with
    | none =>
      simp only [hs, Option.isSome_none, Bool.not_false, ↓reduceIte] at hpc
      have hr' : (gkrLayers m0.regs.X1.toNat g0).run s0 = none := by rw [hr, hs]; rfl
      refine at_pc (hpc.trans (hp.label (j := b12Offset) label_10_at)) (return_flag hp h hf' ?_ ?_)
      · change st.data.regs.getXReg .X0 = _
        rw [reg_of hm (r := .X0) rfl]
        change m.regs.X0 = _
        rw [hflag, hs, hr']
      · intro _ _ he; rw [hr'] at he; cases he
    | some p =>
      simp only [hs, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
      exact at_pc (hpc.trans rfl) (dec_one hp h
        ((onSuccess p.1 p.2 hs).keep hf' hd' (reg_of hm rfl) (reg_of hm rfl)) (by omega)
        ((reg_of hm (r := .X20) rfl) ▸ h20) next)
  · simp only [show ¬ 2 = 1 by native_decide, ↓reduceIte]
    refine Fr.runBlock h.1 N_ge rfl hf (b5_in_code.trans hp.1 (by simp [b5])) run_b5 rfl rfl
      (by native_decide) (by native_decide) fun st hf' hd' hm hpc ↦ ?_
    have hc : SBool.eval (Env.ofMachine m [(base m0 32, 32)]) (.not (.bit .W32 (.reg .X0) 0)) =
        !((gkrStep 2 g).run s).isSome := by
      change (!(low .W32 (m.regs.getXReg .X0).toBitVec).getLsbD 0) = _
      rw [show m.regs.getXReg .X0 = m.regs.X0 from rfl, hflag, okWord_bit]
    simp only [PcOk, hc] at hpc
    cases hs : (gkrStep 2 g).run s with
    | none =>
      simp only [hs, Option.isSome_none, Bool.not_false, ↓reduceIte] at hpc
      exact at_pc (hpc.trans (hp.label (j := b13Offset) label_11_at))
        (return_fail hp h hf' (by rw [hr, hs]; rfl))
    | some p =>
      simp only [hs, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
      exact at_pc (hpc.trans rfl) (dec_two hp h
        ((onSuccess p.1 p.2 hs).keep hf' hd' (reg_of hm rfl) (reg_of hm rfl)) hle
        ((reg_of hm (r := .X20) rfl) ▸ h20) next)

private theorem loop (hp : Placed code k) (h : GkrLayersPre a s0 g0 m0)
    (hstep : ∀ s g, Spec (Labels.label NativeRustcVmArm.Vm.GkrStep.entryLabel)
      (GkrStepPre a s g) (GkrStepPost a s g))
    (n : Nat) (m : MachineData) (hn : 0 < n) (h20 : (m.regs.getXReg .X20).toNat = n)
    (hw : Walk a s0 g0 m0 n m) : Eventually (step1 Host.exe) (Goal a s0 g0 m0)
      ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.GkrLayers.b3Offset)⟩ := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    obtain ⟨g, s, hrun, hts, hgs, hsz⟩ := hw.st
    refine Fr.runBlock h.1 N_ge rfl hw.fr (b3_in_code.trans hp.1 (by simp [b3])) run_b3 rfl rfl
      (by native_decide) (by native_decide) fun st hf hd hm hpc ↦ ?_
    have hx0 : st.data.regs.X0 = m0.regs.X0 := (reg_of hm (r := .X0) (r' := .X21) rfl).trans hw.x21
    have hw' := hw.keep hf hd (reg_of hm rfl) (reg_of hm rfl)
    have hx20 := (reg_of hm (r := .X20) rfl) ▸ h20
    have hc : SBool.eval (Env.ofMachine m [(base m0 32, 32)]) (.bit .W32 (.reg .X20) 0) =
        decide (n % 2 = 1) := by
      change (low .W32 (m.regs.getXReg .X20).toBitVec).getLsbD 0 = _
      rw [odd_bit, h20]
    simp only [PcOk, hc] at hpc
    have invoke {d : Nat} (m' : MachineState) (hf' : Fr m0 32 gkrLayersStack slots keep (outs m0) m'.data)
        (hm' : m'.data.dmem = m.dmem) (hpc' : m'.pc = Labels.label NativeRustcVmArm.Vm.GkrStep.entryLabel ∧
          retOf m'.data = Host.addrOf (k + if d = 1 then b8Offset else b5Offset))
        (hd : d = 1 ∨ d = 2) (hdn : d = if n % 2 = 1 then 1 else 2)
        (h0 : m'.data.regs.X0 = m0.regs.X0) (h1 : m'.data.regs.X1.toNat = d)
        (h2 : m'.data.regs.X2 = m0.regs.X2) (h19' : m'.data.regs.getXReg .X19 = m0.regs.X2)
        (h20' : (m'.data.regs.getXReg .X20).toNat = n)
        (h21' : m'.data.regs.getXReg .X21 = m0.regs.X0) :
        Eventually (step1 Host.exe) (Goal a s0 g0 m0) m' := by
      have hle : d ≤ n := by rw [hdn]; split <;> omega
      have hrun' := (hrun.trans (layers_next hn g s))
      rw [← hdn] at hrun'
      refine step_call h hstep hf' hpc' h0 h2 (h1.symm ▸ hd) (by rw [h1]; omega)
        (hm'.symm ▸ hts) (hm'.symm ▸ hgs) fun m2 hf2 ⟨hx0', hok, _, _⟩ hcs ↦ ?_
      rw [h1] at hx0' hok
      exact step_result hp h hd hle hsz hrun' hf2 ((hcs .X19 rfl).trans h19')
        (by rw [hcs .X20 rfl]; exact h20') ((hcs .X21 rfl).trans h21') hx0'
        (fun g' s' hs ↦ by simpa only [h0, h2] using hok g' s' hs)
        (fun m' hpos hdepth hw'' ↦ ih (n-d) (by rcases hd with h' | h' <;> omega) m' hpos hdepth hw'')
    by_cases ho : n % 2 = 1
    · simp only [ho, decide_true, ↓reduceIte] at hpc
      refine at_pc (hpc.trans (hp.label (j := b7Offset) label_6_at))
        (Fr.runBlock h.1 N_ge rfl hf (b7_in_code.trans hp.1 (by simp [b7])) run_b7 rfl rfl
          (by native_decide) (by native_decide) fun st' hf' hd' hm' hc' ↦ ?_)
      refine invoke (d := 1) st' hf' (hd'.trans hd) hc' (.inl rfl) (by simp [ho])
        ((reg_of hm' (r := .X0) rfl).trans hx0) ?_
        (show st'.data.regs.getXReg .X2 = _
          from (reg_of hm' (r := .X2) (r' := .X19) rfl).trans hw'.x19)
        ((reg_of hm' (r := .X19) rfl).trans hw'.x19) ?_ ((reg_of hm' (r := .X21) rfl).trans hw'.x21)
      · change (st'.data.regs.getXReg .X1).toBitVec.toNat = _
        rw [hm'.regs .X1 _ rfl]; rfl
      · rw [reg_of hm' (r := .X20) rfl]; exact hx20
    · simp only [ho, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc
      refine at_pc (hpc.trans rfl)
        (Fr.runBlock h.1 N_ge rfl hf (b4_in_code.trans hp.1 (by simp [b4])) run_b4 rfl rfl
          (by native_decide) (by native_decide) fun st' hf' hd' hm' hc' ↦ ?_)
      refine invoke (d := 2) st' hf' (hd'.trans hd) hc' (.inr rfl) (by simp [ho])
        ((reg_of hm' (r := .X0) rfl).trans hx0) ?_
        (show st'.data.regs.getXReg .X2 = _
          from (reg_of hm' (r := .X2) (r' := .X19) rfl).trans hw'.x19)
        ((reg_of hm' (r := .X19) rfl).trans hw'.x19) ?_ ((reg_of hm' (r := .X21) rfl).trans hw'.x21)
      · change (st'.data.regs.getXReg .X1).toBitVec.toNat = _
        rw [hm'.regs .X1 _ rfl]; rfl
      · rw [reg_of hm' (r := .X20) rfl]; exact hx20

/-- `gkr_layers` meets its contract at every placement of its actual instructions. -/
theorem gkrLayers_spec (hp : Placed code k)
    (hstep : ∀ s g, Spec (Labels.label NativeRustcVmArm.Vm.GkrStep.entryLabel)
      (GkrStepPre a s g) (GkrStepPost a s g)) :
    Spec (Labels.label NativeRustcVmArm.Vm.GkrLayers.entryLabel) (GkrLayersPre a s0 g0) (GkrLayersPost a s0 g0) := by
  intro m0 h
  have hS := h.1
  have hN := hS.2.1
  have hwf := Bus.wf_env0 hS (F := 32) N_ge
  have hm : Match (Bus.env0 m0 32) entryS m0 := Bus.match_entry hS N_ge rfl
  rw [show Labels.label NativeRustcVmArm.Vm.GkrLayers.entryLabel = Host.addrOf (k + b0Offset)
    from hp.label (j := entryOffset) entry_at]
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) run_b0 hwf hm fun st hm0 hpc ↦ ?_
  have hc : SBool.eval (Bus.env0 m0 32) (.cmp .eq .W64 (.reg .X1) (.lit 0)) =
      decide (m0.regs.X1.toNat = 0) := cmp_eq_lit m0.regs.X1 0 (by native_decide)
  simp only [PcOk, hc] at hpc
  by_cases hn : m0.regs.X1.toNat = 0
  · simp only [hn, decide_true, ↓reduceIte] at hpc
    refine exec_at (b10_in_code.trans hp.1 (by simp [b10])) run_b10 hwf
      (hpc.trans (hp.label (j := b10Offset) label_8_at)) hm0 fun st' hm' hpc' ↦ ?_
    have hd := hm'.dmem_eq hwf rfl
    have hr : (gkrLayers m0.regs.X1.toNat g0).run s0 = some (g0, s0) := by rw [hn, gkrLayers_zero]
    refine .done _ ⟨?_, ?_, ?_, NativeRustcVm.SameOutside.of_eq hd _, Match.saved hm hm' hwf rfl (by native_decide)⟩
    · simp only [PcOk] at hpc'
      exact hpc'.trans (Layout.retOf_of_x30 hm' rfl rfl)
    · rw [hr]; exact UInt64.toBitVec_inj.mp (hm'.regs .X0 _ rfl)
    · intro g' s' he
      rw [hr] at he
      cases he
      rw [hd]
      exact ⟨h.2.2.1, h.2.2.2.2.2.2⟩
  · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc
    refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) run_b1 hwf (hpc.trans rfl) hm0
      fun st' hm' hpc' ↦ ?_
    have hf : Fr m0 32 gkrLayersStack slots keep (outs m0) st'.data :=
      Fr.ofPrologue hN N_ge hm' hwf rfl (by native_decide) slots_le (by native_decide) (by native_decide)
    have c := ctx h
    have hs : NativeRustcVm.SameOutside m0.dmem st'.data.dmem (InRange (base m0 32) 32) :=
      NativeRustcVm.SameOutside.mono (hm'.sameOutside hwf) fun _ hq ↦
        Written.inRange (r := 0) rfl (Bus.frame_mapped hS N_ge).2 (by native_decide) hq
    have hts := h.2.2.1.frame (fun q hq ↦ hm'.kept hwf q hq) (fun _ hq ↦ frame_not_tstate c hq) hs
    have hgs := gkrStateWAt_keep h.2.2.2.2.2.2 hs fun _ hq ↦ frame_not_out c h.2.2.2.2.2.1 hq
    have hw : Walk a s0 g0 m0 m0.regs.X1.toNat st'.data :=
      ⟨hf, reg_of hm' (r' := .X2) rfl, reg_of hm' (r' := .X0) rfl,
        g0, s0, rfl, hts, hgs, h.2.2.2.2.1⟩
    simp only [PcOk] at hpc'
    exact at_pc (hpc'.trans (hp.label (j := b3Offset) label_3_at))
      (loop hp h hstep _ _ (by omega) (by rw [reg_of hm' (r := .X20) (r' := .X1) rfl]; rfl) hw)

end

end NativeRustcVmArm.Bus.GkrLayers
