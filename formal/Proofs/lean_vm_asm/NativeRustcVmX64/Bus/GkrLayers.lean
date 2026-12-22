module

public import NativeRustcVmX64.Bus.GkrLayers.Exec
public import NativeRustcVmX64.Bus.GkrCommon
public import NativeRustcVmX64.Bus.GkrModel
public import Bridge.NativeRustcVmX64.Code.Vm.GkrLayers.Names
public import Bridge.NativeRustcVmX64.Code.Vm.GkrStep.Names
public import Elf.X64.Got
public meta import NativeRustcVmX64.Bus.GkrLayers.Exec

/-!
# `gkr_layers` on x86-64

`b0` saves the registers and returns success immediately at depth zero. For positive depth,
`b1` keeps the transcript in R12, the state in R14, and the remaining depth in R15. The parity
test dispatches to the one- or two-level call. The two paths test AL and place the decrement
in RCX; `b9` subtracts it from the remaining depth, then repeats or exits. A failed call
clears EBX before the common return.
-/

namespace NativeRustcVmX64.Bus.GkrLayers

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.GkrLayers
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus

@[expose] public section

/-- The outputs: the `TState` (RDI) and the `GkrStateW` (RDX). -/
def outs (m0 : MachineData) (q : BitVec 64) : Prop :=
  NativeRustcVm.InRange (reg m0 .rdi) tstateBytes q ∨
    NativeRustcVm.InRange (reg m0 .rdx) gkrStateBytes q

/-- The loop head with `n` levels left, and the model state for those levels. -/
structure Mid [Labels] (a : NativeRustcVm.Region) (s0 : TState) (g0 : GkrStateW) (m0 : MachineData) (n : Nat)
    (d : MachineData) : Prop where
  fr : Fr m0 48 gkrLayersStack slots (outs m0) 8 d
  r12 : reg d .r12 = reg m0 .rdi
  r14 : reg d .r14 = reg m0 .rdx
  r15 : (reg d .r15).toNat = n
  rbx : (reg d .rbx).toNat % 256 = 1
  st : ∃ g s, (gkrLayers (reg m0 .rsi).toNat g0).run s0 = (gkrLayers n g).run s ∧
    TStateAt d.dmem (reg m0 .rdi) a s ∧ GkrStateWAt d.dmem (reg m0 .rdx) g ∧
    g.point.size + n ≤ busPointCap

end

public section

theorem N_eq : gkrLayersStack = 48 + gkrStepStack := rfl
theorem N_ge : 48 ≤ gkrLayersStack := Nat.le_add_right _ _
theorem le_step : 48 - 0 + gkrStepStack ≤ gkrLayersStack := Nat.le_refl _
theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 48 := by native_decide
theorem slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by native_decide
theorem slots_call : ∀ p ∈ slots, 0 ≤ p.1 ∧ 8 + 0 ≤ p.1 ∧ p.1 + 8 ≤ 48 := by native_decide

/-! ## Arithmetic -/

theorem eq64_lit (x : BitVec 64) (v : Nat) (hv : v < 2 ^ 64) :
    CmpOp.apply .eq .W64 x (BitVec.ofNat 64 v) = decide (x.toNat = v) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hv]

theorem test64 (x : BitVec 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = decide (x.toNat = 0) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  exact eq64_lit x 0 (by native_decide)

theorem and1 (x : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) =
      decide (x.toNat % 2 = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod]
  rw [Nat.and_one_is_mod]
  omega


/-- A register a block set to a register's value. -/
theorem reg_of [Labels] {d d' : MachineData} {rs : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {r r' : Reg64} (hm : Match (Env.ofMachine d rs vars ret) S d')
    (h : S.reg r = some (.reg r')) : reg d' r = reg d r' :=
  hm.regs _ _ h

/-- A register a block set to a value. -/
theorem reg_val [Labels] {d d' : MachineData} {rs : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {r : Reg64} {v : Sym} (hm : Match (Env.ofMachine d rs vars ret) S d')
    (h : S.reg r = some v) : reg d' r = v.eval (Env.ofMachine d rs vars ret) :=
  hm.regs _ _ h

section
variable [Labels] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {m0 : MachineData}

theorem pre_gk (h : GkrLayersPre a s0 g0 m0) :
    OutOk m0 (reg m0 .rdi) a (reg m0 .rdx) gkrStateBytes gkrLayersStack := h.2.2.2.2.2.1

theorem pre_got (h : GkrLayersPre a s0 g0 m0) :
    GotAt m0 gkrLayersStack [(reg m0 .rdi, tstateBytes), (a.addr, a.size),
      (reg m0 .rdx, gkrStateBytes), (rcAddr, 192)] ["memcpy", "memset"] := h.2.2.2.2.2.2.2

theorem got_pass (h : GkrLayersPre a s0 g0 m0) {d : MachineData} {F : Nat}
    (hs : NativeRustcVm.SameOutside m0.dmem d.dmem
      (fun q => NativeRustcVm.InRange (stackBelow m0 gkrLayersStack) gkrLayersStack q ∨ outs m0 q))
    (hsp : rspOf d = stackBelow m0 F) (hn : F + gkrStepStack ≤ gkrLayersStack) :
    GotAt d gkrStepStack [(reg m0 .rdi, tstateBytes), (a.addr, a.size),
      (reg m0 .rdx, gkrStateBytes), (rcAddr, 192)] ["memcpy", "memset"] := by
  refine got_callee (pre_got h) ?_ hsp h.1.1 hn (fun l hl => ((pre_got h).1 l hl).2.2.2)
  refine got_keep (pre_got h) h.1
    (writes := [(reg m0 .rdi, tstateBytes), (reg m0 .rdx, gkrStateBytes)])
    (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> simp)
    (by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact h.2.2.1.footprint.1.2
      · exact (pre_gk h).2.1)
    (NativeRustcVm.SameOutside.mono hs ?_)
  intro q hq
  rcases hq with hq | hq | hq
  · exact .inr hq
  · exact .inl ⟨(reg m0 .rdi, tstateBytes), by simp, hq⟩
  · exact .inl ⟨(reg m0 .rdx, gkrStateBytes), by simp, hq⟩

/-- The entry's context. -/
theorem ctx (h : GkrLayersPre a s0 g0 m0) : Ctx m0 (reg m0 .rdi) a gkrLayersStack 48 :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1.footprint, N_ge⟩

theorem outs_not_rc (h : GkrLayersPre a s0 g0 m0) :
    ∀ q, outs m0 q → ¬ NativeRustcVm.InRange rcAddr 192 q := by
  intro q hq
  have c := ctx h
  rcases hq with hq | hq
  · exact c.not_rc_tstate hq
  · exact c.out_not_rc (pre_gk h) hq

theorem outs_not_frame (h : GkrLayersPre a s0 g0 m0) :
    ∀ q, outs m0 q → ¬ NativeRustcVm.InRange (stackBelow m0 48) (48 + 8) q := by
  intro q hq
  have c := ctx h
  rcases hq with hq | hq
  · exact not_inRange_of_apart (apart_frame c.tok.1 c.spN N_ge) c.fp.1.2 c.noWrap_frame hq
  · exact not_inRange_of_apart (apart_frame (pre_gk h).2.2.2.2.1 c.spN N_ge) (pre_gk h).2.1
      c.noWrap_frame hq

theorem wf0 (h : GkrLayersPre a s0 g0 m0) {d : MachineData} (hk : Kept m0.dmem d.dmem)
    (ret : BitVec 64) : (frameEnv m0 d 48 [] (fun _ ↦ 0) ret).WF := by
  have c := ctx h
  exact frame_wf ⟨c.mapped_frame hk, c.noWrap_frame⟩ (by simp) (List.pairwise_singleton _ _)

omit [Labels] in
theorem match_head [Labels] {d : MachineData} (fr : Fr m0 48 gkrLayersStack slots (outs m0) 8 d)
    (ret : BitVec 64) : Match (frameEnv m0 d 48 [] (fun _ ↦ 0) ret) headS d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨fr.frame.rsp_eval, trivial⟩ trivial trivial trivial

/-- The `TState` and the `GkrStateW` kept where the memory changed in the frame only. -/
theorem keep_ts_gs (h : GkrLayersPre a s0 g0 m0) {d d' : Mem 64} (hk : Kept d d')
    (hs : NativeRustcVm.SameOutside d d' (NativeRustcVm.InRange (stackBelow m0 48) 48))
    {s : TState} {g : GkrStateW} (hts : TStateAt d (reg m0 .rdi) a s)
    (hgs : GkrStateWAt d (reg m0 .rdx) g) :
    TStateAt d' (reg m0 .rdi) a s ∧ GkrStateWAt d' (reg m0 .rdx) g := by
  have c := ctx h
  exact ⟨hts.frame hk (fun q hq ↦ c.stack_not_t (c.inRange_frame hq)) hs,
    gkrStateWAt_keep hgs hs fun q hq hp ↦ c.out_not_stack (pre_gk h) hp (c.inRange_frame hq)⟩

/-- `Mid` after a block of the body without writes keeping R12, R14, R15, RBX. -/
theorem Mid.block (h : GkrLayersPre a s0 g0 m0) {n : Nat} {d d' : MachineData} {ret : BitVec 64}
    {S : SState} (mid : Mid a s0 g0 m0 n d)
    (hm : Match (frameEnv m0 d 48 [] (fun _ ↦ 0) ret) S d') (hok : BodyOk 8 S = true)
    (hmem : S.mem = []) (hk : Keeps S preserved = true) : Mid a s0 g0 m0 n d' := by
  have hwf := wf0 h mid.fr.frame.kept ret
  simp only [BodyOk, Bool.and_eq_true] at hok
  have fr' := (mid.fr.block0 h.1 N_ge hwf hm hok.1 slots_le (by simp [hmem])).1
  have hd : d'.dmem = d.dmem := hm.dmem_eq hwf hmem
  simp only [Keeps, preserved, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at hk
  obtain ⟨g, s, hrun, hts, hgs, hsz⟩ := mid.st
  refine ⟨fr', (hm.regs _ _ hk.2.1).trans mid.r12, (hm.regs _ _ hk.2.2.1).trans mid.r14,
    ?_, ?_, g, s, hrun, by rw [hd]; exact hts, by rw [hd]; exact hgs, hsz⟩
  · rw [show reg d' .r15 = reg d .r15 from hm.regs _ _ hk.2.2.2]; exact mid.r15
  · rw [show reg d' .rbx = reg d .rbx from hm.regs _ _ hk.1]; exact mid.rbx

end

section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {m0 : MachineData} {k : Nat}

/-- What `gkr_layers` reaches. -/
abbrev Goal (a : NativeRustcVm.Region) (s0 : TState) (g0 : GkrStateW) (m0 : MachineData) (st : MachineState) :
    Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ GkrLayersPost a s0 g0 m0 st.data

/-- The common epilogue (`b12`): AL = BL. -/
theorem exit_spec (hp : Placed code k) (h : GkrLayersPre a s0 g0 m0) {d : MachineData}
    (fr : Fr m0 48 gkrLayersStack slots (outs m0) 8 d)
    (hbx : (reg d .rbx).toNat % 256 =
      (okWord ((gkrLayers (reg m0 .rsi).toNat g0).run s0).isSome).toNat)
    (hok : ∀ g' s', (gkrLayers (reg m0 .rsi).toNat g0).run s0 = some (g', s') →
      TStateAt d.dmem (reg m0 .rdi) a s' ∧ GkrStateWAt d.dmem (reg m0 .rdx) g') :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d, Host.addrOf (k + b12Offset)⟩ := by
  have hwf := wf0 h fr.frame.kept 0
  obtain ⟨hepi, hmem, hrax⟩ := ok_b12
  refine fr.exit h.1 N_ge (infix_of b12_in_code (by simp [b12]) hp) exit_b12 hwf rfl
    (match_head fr 0) hepi (fun q hw ↦ ?_)
    fun st hm hpc hrsp hsame _ hsv ↦ .done _ ⟨hpc, hrsp, ?_, ?_, ?_, hsv⟩
  · obtain ⟨w, hw, -⟩ := hw
    rw [hmem] at hw
    cases hw
  · show (reg st.data .rax).toNat % 256 = _
    rw [reg_val hm hrax]
    show (UnOp.apply .trunc .W32 (reg d .rbx)).toNat % 256 = _
    rw [trunc32_mod, hbx]
  · intro g' s' he
    rw [hm.dmem_eq hwf hmem]
    exact hok g' s' he
  · exact NativeRustcVm.SameOutside.mono hsame fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact .inr (.inr hq)
      · exact .inl hq
      · exact .inr (.inl hq)

/-- A failed step clears EBX (`b11`). -/
theorem fail_spec (hp : Placed code k) (h : GkrLayersPre a s0 g0 m0) {d : MachineData}
    (fr : Fr m0 48 gkrLayersStack slots (outs m0) 8 d)
    (hr : (gkrLayers (reg m0 .rsi).toNat g0).run s0 = none) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d, Host.addrOf (k + b11Offset)⟩ := by
  have hwf := wf0 h fr.frame.kept 0
  obtain ⟨hok, hmem, hbx⟩ := ok_b11
  simp only [BodyOk, Bool.and_eq_true] at hok
  refine exec_then (infix_of b11_in_code (by simp [b11]) hp) exit_b11 hwf nofun
    (match_head fr 0) fun st hm hpc ↦ ?_
  have fr' := (fr.block0 h.1 N_ge hwf hm hok.1 slots_le (by simp [hmem])).1
  simp only [PcOk] at hpc
  refine at_pc (hpc.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b11_next])))
    (exit_spec hp h fr' ?_ fun g' s' he ↦ by rw [hr] at he; cases he)
  rw [hr, show reg st.data .rbx = BitVec.ofNat 64 0 from hm.regs _ _ hbx]
  rfl

/-- A call of `gkr_step(t, j, s)` from the frame. -/
theorem step_call (h : GkrLayersPre a s0 g0 m0)
    (hstep : ∀ s g, Spec (Labels.label NativeRustcVmX64.Vm.GkrStep.entryLabel) (GkrStepPre a s g) (GkrStepPost a s g))
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    (fr : Fr m0 48 gkrLayersStack slots (outs m0) 0 st.data)
    (hpc : st.pc = Labels.label NativeRustcVmX64.Vm.GkrStep.entryLabel ∧ retOf st.data = next)
    (hdi : reg st.data .rdi = reg m0 .rdi) (hdx : reg st.data .rdx = reg m0 .rdx) {j : Nat}
    (hsi : (reg st.data .rsi).toNat = j) (hj : j = 1 ∨ j = 2) {g : GkrStateW} {s : TState}
    (hsz : g.point.size + j ≤ busPointCap) (hts : TStateAt st.data.dmem (reg m0 .rdi) a s)
    (hgs : GkrStateWAt st.data.dmem (reg m0 .rdx) g)
    (cont : ∀ m2 : MachineData, Fr m0 48 gkrLayersStack slots (outs m0) 8 m2 →
      OkAl m2 ((gkrStep j g).run s).isSome →
      (∀ g' s', (gkrStep j g).run s = some (g', s') →
        TStateAt m2.dmem (reg m0 .rdi) a s' ∧ GkrStateWAt m2.dmem (reg m0 .rdx) g') →
      (∀ r, calleeSaved r = true → m2.regs.get64 r = st.data.regs.get64 r) →
      Eventually (step1 Host.exe) R ⟨m2, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have c := ctx h
  have hat : At m0 48 st.data := fr.at_ c (by omega) (outs_not_rc h)
  refine fr.call (c := 0) (Nc := gkrStepStack) (lo := 8) (len := 0) (X := outs m0)
    h.1 N_ge (by omega) le_step slots_call (by omega) (outs_not_frame h) (fun q hq ↦ .inl hq)
    (hstep s g) hpc ?_ (fun m' hq ↦ ⟨?_, hq.2.2.2⟩) fun m2 fr2 hq _ hcs ↦ ?_
  · unfold GkrStepPre GkrOk
    rw [hdi, hdx, hsi]
    exact ⟨c.stackOk hat le_step, c.rcAt hat le_step, hts, c.tstateOk hat le_step, hj,
      hsz, c.outOk hat le_step (pre_gk h), hgs,
      got_pass h fr.same hat.sp le_step⟩
  · have := hq.2.2.1
    rw [hdi, hdx] at this
    exact NativeRustcVm.SameOutside.mono this fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact .inr (.inl hq)
      · exact .inr (.inr hq)
      · exact .inl hq
  · obtain ⟨hal, hok, -, -⟩ := hq
    rw [hsi] at hal hok
    rw [hdi, hdx] at hok
    exact cont m2 fr2 hal hok hcs

/-- The walk's state after a step: `n'` levels left of the state the step reached. -/
def After (a : NativeRustcVm.Region) (s0 : TState) (g0 : GkrStateW) (m0 : MachineData) (n' : Nat)
    (d : MachineData) : Prop :=
  ∃ g s, (gkrLayers (reg m0 .rsi).toNat g0).run s0 = (gkrLayers n' g).run s ∧
    TStateAt d.dmem (reg m0 .rdi) a s ∧ GkrStateWAt d.dmem (reg m0 .rdx) g ∧
    g.point.size + n' ≤ busPointCap

/-- A call block (`b3`, `b9`) from `Mid n`: the frame at offset `0`, the `TState` and the
`GkrStateW` kept. -/
theorem call_block (h : GkrLayersPre a s0 g0 m0) {n : Nat} {d : MachineData}
    (mid : Mid a s0 g0 m0 n d) {S' : SState} {ret : BitVec 64} {d' : MachineData}
    (hm : Match (frameEnv m0 d 48 [] (fun _ ↦ 0) ret) S' d') (hok : BodyOk 0 S' = true) :
    Fr m0 48 gkrLayersStack slots (outs m0) 0 d' ∧
      ∃ g s, (gkrLayers (reg m0 .rsi).toNat g0).run s0 = (gkrLayers n g).run s ∧
        TStateAt d'.dmem (reg m0 .rdi) a s ∧ GkrStateWAt d'.dmem (reg m0 .rdx) g ∧
        g.point.size + n ≤ busPointCap := by
  have hwf := wf0 h mid.fr.frame.kept ret
  simp only [BodyOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok
  obtain ⟨fr', hs⟩ := mid.fr.block0 h.1 N_ge hwf hm hok.1 slots_le fun w hw ↦ (hok.2 w hw).1
  obtain ⟨g, s, hrun, hts, hgs, hsz⟩ := mid.st
  obtain ⟨hts', hgs'⟩ := keep_ts_gs h (hm.kept hwf) hs hts hgs
  exact ⟨fr', g, s, hrun, hts', hgs', hsz⟩

/-- The loop can either return, or reach its head at a strictly smaller positive depth. -/
abbrev Turn (a : NativeRustcVm.Region) (s0 : TState) (g0 : GkrStateW) (m0 : MachineData)
    (k n : Nat) (st : MachineState) : Prop :=
  Goal a s0 g0 m0 st ∨ ∃ n', 0 < n' ∧ n' < n ∧ st.pc = Host.addrOf (k + b2Offset) ∧
    Mid a s0 g0 m0 n' st.data

theorem decrement_turn (hp : Placed code k) (h : GkrLayersPre a s0 g0 m0)
    {n j : Nat} (hj : 0 < j) (hjn : j ≤ n) {d : MachineData}
    (fr : Fr m0 48 gkrLayersStack slots (outs m0) 8 d)
    (hcx : reg d .rcx = BitVec.ofNat 64 (2 ^ 64 - j))
    (h12 : reg d .r12 = reg m0 .rdi) (h14 : reg d .r14 = reg m0 .rdx)
    (h15 : (reg d .r15).toNat = n) (hbx : (reg d .rbx).toNat % 256 = 1)
    (ha : After a s0 g0 m0 (n - j) d) :
    Eventually (step1 Host.exe) (Turn a s0 g0 m0 k n) ⟨d, Host.addrOf (k + b9Offset)⟩ := by
  have hwf := wf0 h fr.frame.kept 0
  obtain ⟨hok, hmem, hr, hk⟩ := ok_b9
  simp only [BodyOk, Bool.and_eq_true] at hok
  refine exec_then (infix_of b9_in_code (by simp [b9]) hp) exit_b9 hwf nofun
    (match_head fr 0) fun st hm hpc ↦ ?_
  have fr' := (fr.block0 h.1 N_ge hwf hm hok.1 slots_le (by simp [hmem])).1
  have hd := hm.dmem_eq hwf hmem
  have hn : n < 2 ^ 64 := h15 ▸ (reg d .r15).isLt
  have hdec : (decrement.eval (frameEnv m0 d 48 [] (fun _ ↦ 0) 0)).toNat = n - j := by
    simp only [decrement, Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show d.regs.get64 .rcx = _ from hcx, BitVec.toNat_add, BitVec.toNat_ofNat, h15,
      Nat.mod_eq_of_lt (by omega : 2 ^ 64 - j < 2 ^ 64)]
    rw [show 2 ^ 64 - j + n = (n - j) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have hc : more.eval (frameEnv m0 d 48 [] (fun _ ↦ 0) 0) = decide (n - j ≠ 0) := by
    simp only [more, SBool.eval, Sym.eval]
    rw [eq64_lit _ 0 (by native_decide), hdec, decide_not]
  simp only [PcOk, hc] at hpc
  simp only [Keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨g, s, hrun, hts, hgs, hsz⟩ := ha
  by_cases hn' : n - j = 0
  · rw [hn', gkrLayers_zero] at hrun
    simp only [hn', ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc
    have hwf' := wf0 h fr'.frame.kept 0
    obtain ⟨hok', hmem', hk'⟩ := ok_b10
    simp only [BodyOk, Bool.and_eq_true] at hok'
    refine exec_at (infix_of b10_in_code (by simp [b10]) hp) exit_b10 hwf' nofun
      (hpc.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b9_next]))) (match_head fr' 0)
      fun st9 hm9 hpc9 ↦ ?_
    have fr9 := (fr'.block0 h.1 N_ge hwf' hm9 hok'.1 slots_le (by simp [hmem'])).1
    have hd9 := (hm9.dmem_eq hwf' hmem').trans hd
    simp only [PcOk] at hpc9
    simp only [Keeps, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq] at hk'
    refine at_pc (hpc9.trans (hp.label label_6_at)) (Eventually.mono
      (exit_spec hp h fr9 ?_ fun g' s' he ↦ ?_) fun _ hdone ↦ .inl hdone)
    · rw [hrun, reg_of hm9 hk', reg_of hm hk.1]; exact hbx
    · rw [hrun] at he
      cases he
      rw [hd9]
      exact ⟨hts, hgs⟩
  · simp only [hn', ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hpc
    refine .done _ (.inr ⟨n - j, by omega, by omega, hpc.trans (hp.label label_2_at),
      fr', (reg_of hm hk.2.1).trans h12, (reg_of hm hk.2.2).trans h14,
      ?_, ?_, g, s, hrun, ?_, ?_, hsz⟩)
    · rw [reg_val hm hr]; exact hdec
    · rw [reg_of hm hk.1]; exact hbx
    · rw [hd]; exact hts
    · rw [hd]; exact hgs

/-- Dispatch after either step. The even path falls through to a jump on failure; the odd
path branches directly on failure. -/
theorem testStep (hp : Placed code k) (h : GkrLayersPre a s0 g0 m0)
    {n j : Nat} (hj : j = 1 ∨ j = 2) (hjn : j ≤ n) {d : MachineData}
    (fr : Fr m0 48 gkrLayersStack slots (outs m0) 8 d)
    (h12 : reg d .r12 = reg m0 .rdi) (h14 : reg d .r14 = reg m0 .rdx)
    (h15 : (reg d .r15).toNat = n) (hbx : (reg d .rbx).toNat % 256 = 1)
    {g : GkrStateW} {s : TState} (hsz : g.point.size + n ≤ busPointCap)
    (hal : OkAl d ((gkrStep j g).run s).isSome)
    (hres : ∀ g' s', (gkrStep j g).run s = some (g', s') →
      TStateAt d.dmem (reg m0 .rdi) a s' ∧ GkrStateWAt d.dmem (reg m0 .rdx) g')
    (hrun : (gkrLayers (reg m0 .rsi).toNat g0).run s0 =
      ((gkrStep j g).run s).bind fun p ↦ (gkrLayers (n - j) p.1).run p.2) :
    Eventually (step1 Host.exe) (Turn a s0 g0 m0 k n)
      ⟨d, Host.addrOf (k + if j = 1 then b8Offset else b4Offset)⟩ := by
  have hwf := wf0 h fr.frame.kept 0
  have htest (r : Bool) (hc : r = ((gkrStep j g).run s).isSome) :
      cAl.eval (frameEnv m0 d 48 [] (fun _ ↦ 0) 0) = !r := by rw [hc]; exact testAl_okAl hal
  have fail {d' : MachineData} (hf : Fr m0 48 gkrLayersStack slots (outs m0) 8 d')
      (he : (gkrStep j g).run s = none) :
      Eventually (step1 Host.exe) (Turn a s0 g0 m0 k n) ⟨d', Host.addrOf (k + b11Offset)⟩ :=
    Eventually.mono (fail_spec hp h hf (by rw [hrun, he]; rfl)) (fun _ hh ↦ Or.inl hh)
  have success {d' : MachineData} {S : SState} (hm : Match (frameEnv m0 d 48 [] (fun _ ↦ 0) 0) S d')
      (hok : testOk S j) {g' : GkrStateW} {s' : TState}
      (he : (gkrStep j g).run s = some (g', s')) :
      Eventually (step1 Host.exe) (Turn a s0 g0 m0 k n) ⟨d', Host.addrOf (k + b9Offset)⟩ := by
    obtain ⟨hmid, hmem, hcx, hkeep⟩ := hok
    simp only [BodyOk, Bool.and_eq_true] at hmid
    have fr' := (fr.block0 h.1 N_ge hwf hm hmid.1 slots_le (by simp [hmem])).1
    have hd := hm.dmem_eq hwf hmem
    simp only [Keeps, preserved, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      beq_iff_eq] at hkeep
    obtain ⟨hts', hgs'⟩ := hres g' s' he
    apply decrement_turn hp h (j := j) (hj.elim (fun h ↦ by omega) (fun h ↦ by omega)) hjn fr'
      (hm.regs _ _ hcx) ((reg_of hm hkeep.2.1).trans h12) ((reg_of hm hkeep.2.2.1).trans h14)
      (by rw [reg_of hm hkeep.2.2.2]; exact h15) (by rw [reg_of hm hkeep.1]; exact hbx)
    exact ⟨g', s', by rw [hrun, he]; rfl, by rw [hd]; exact hts',
      by rw [hd]; exact hgs', by have := (gkrStep_size he).1; omega⟩
  rcases hj with rfl | rfl
  · simp only [↓reduceIte]
    refine exec_then (infix_of b8_in_code (by simp [b8]) hp) exit_b8 hwf nofun
      (match_head fr 0) fun st hm hpc ↦ ?_
    have hc := htest _ rfl
    simp only [PcOk, hc] at hpc
    cases he : (gkrStep 1 g).run s with
    | none =>
      simp only [he, Option.isSome_none, Bool.not_false, ↓reduceIte] at hpc
      obtain ⟨hok, hmem, -⟩ := ok_b8
      simp only [BodyOk, Bool.and_eq_true] at hok
      have fr' := (fr.block0 h.1 N_ge hwf hm hok.1 slots_le (by simp [hmem])).1
      exact at_pc (hpc.trans (hp.label label_5_at)) (fail fr' he)
    | some p =>
      simp only [he, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
      exact at_pc (hpc.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b8_next])))
        (success hm ok_b8 he)
  · simp only [show ¬ (2 : Nat) = 1 by native_decide, ↓reduceIte]
    refine exec_then (infix_of b4_in_code (by simp [b4]) hp) exit_b4 hwf nofun
      (match_head fr 0) fun st hm hpc ↦ ?_
    have hc := htest _ rfl
    simp only [PcOk, SBool.eval, hc] at hpc
    cases he : (gkrStep 2 g).run s with
    | none =>
      simp only [he, Option.isSome_none, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
      obtain ⟨hok, hmem, -⟩ := ok_b4
      simp only [BodyOk, Bool.and_eq_true] at hok
      have fr' := (fr.block0 h.1 N_ge hwf hm hok.1 slots_le (by simp [hmem])).1
      have hwf' := wf0 h fr'.frame.kept 0
      obtain ⟨hok', hmem'⟩ := ok_b5
      simp only [BodyOk, Bool.and_eq_true] at hok'
      refine exec_at (infix_of b5_in_code (by simp [b5]) hp) exit_b5 hwf' nofun
        (hpc.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b4_next]))) (match_head fr' 0)
        fun st5 hm5 hpc5 ↦ ?_
      have fr5 := (fr'.block0 h.1 N_ge hwf' hm5 hok'.1 slots_le (by simp [hmem'])).1
      simp only [PcOk] at hpc5
      exact at_pc (hpc5.trans (hp.label label_5_at)) (fail fr5 he)
    | some p =>
      simp only [he, Option.isSome_some, Bool.not_true, Bool.not_false, ↓reduceIte] at hpc
      exact at_pc (hpc.trans (hp.label label_8_at)) (success hm ok_b4 he)

theorem callTurn (hp : Placed code k) (h : GkrLayersPre a s0 g0 m0)
    (hstep : ∀ s g, Spec (Labels.label NativeRustcVmX64.Vm.GkrStep.entryLabel) (GkrStepPre a s g) (GkrStepPost a s g))
    {n j : Nat} (hj : j = 1 ∨ j = 2) (hjn : j ≤ n) {d : MachineData} (mid : Mid a s0 g0 m0 n d)
    (eq : ∀ g s, (gkrLayers n g).run s =
      ((gkrStep j g).run s).bind fun p ↦ (gkrLayers (n - j) p.1).run p.2) :
    Eventually (step1 Host.exe) (Turn a s0 g0 m0 k n)
      ⟨d, Host.addrOf (k + if j = 1 then b7Offset else b3Offset)⟩ := by
  let ds := if j = 1 then b7 else b3
  let off := if j = 1 then b7Offset else b3Offset
  have hi : ds.IsInfixAt Host.prog (k + off) := by
    rcases hj with rfl | rfl
    · exact infix_of b7_in_code (by simp [ds, b7]) hp
    · exact infix_of b3_in_code (by simp [ds, b3]) hp
  have hx : exec ds headS = some (after ds headS, .call NativeRustcVmX64.Vm.GkrStep.entryLabel) := by
    rcases hj with rfl | rfl
    · exact exit_b7
    · exact exit_b3
  have hok : callOk (after ds headS) j := by
    rcases hj with rfl | rfl
    · exact ok_b7
    · exact ok_b3
  have hnext : k + off + ds.length = k + (if j = 1 then b8Offset else b4Offset) := by
    rcases hj with rfl | rfl
    · rw [Nat.add_assoc]; exact congrArg (k + ·) b7_next
    · rw [Nat.add_assoc]; exact congrArg (k + ·) b3_next
  have hwf := wf0 h mid.fr.frame.kept (Host.addrOf (k + off + ds.length)).toBitVec
  refine exec_then hi hx hwf (fun _ _ ↦ rfl) (match_head mid.fr _) fun st hm hpc ↦ ?_
  obtain ⟨hmid, hdi, hsi, hdx, hk⟩ := hok
  obtain ⟨fr, g, s, hrun, hts, hgs, hsz⟩ := call_block h mid hm hmid
  simp only [Keeps, preserved, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at hk
  refine step_call h hstep fr hpc ((reg_of hm hdi).trans mid.r12) ((reg_of hm hdx).trans mid.r14)
    (by rw [reg_val hm hsi]; rcases hj with rfl | rfl <;> rfl) hj (by omega) hts hgs
    fun m2 fr2 hal hres hcs ↦ ?_
  rw [hnext]
  exact testStep hp h hj hjn fr2 ((hcs .r12 rfl).trans ((reg_of hm hk.2.1).trans mid.r12))
    ((hcs .r14 rfl).trans ((reg_of hm hk.2.2.1).trans mid.r14))
    (by have hc : reg m2 .r15 = reg d .r15 := (hcs .r15 rfl).trans (reg_of hm hk.2.2.2)
        rw [hc]; exact mid.r15)
    (by have hc : reg m2 .rbx = reg d .rbx := (hcs .rbx rfl).trans (reg_of hm hk.1)
        rw [hc]; exact mid.rbx)
    hsz hal hres (hrun.trans (eq g s))

theorem iter_spec (hp : Placed code k) (h : GkrLayersPre a s0 g0 m0)
    (hstep : ∀ s g, Spec (Labels.label NativeRustcVmX64.Vm.GkrStep.entryLabel) (GkrStepPre a s g) (GkrStepPost a s g))
    {n : Nat} (hn : 0 < n) {d : MachineData} (mid : Mid a s0 g0 m0 n d) :
    Eventually (step1 Host.exe) (Turn a s0 g0 m0 k n) ⟨d, Host.addrOf (k + b2Offset)⟩ := by
  have hwf := wf0 h mid.fr.frame.kept 0
  refine exec_then (infix_of b2_in_code (by simp [b2]) hp) exit_b2 hwf nofun
    (match_head mid.fr 0) fun st hm hpc ↦ ?_
  obtain ⟨hok, hmem, hk⟩ := ok_b2
  have mid' := mid.block h hm hok hmem hk
  have hc : parity.eval (frameEnv m0 d 48 [] (fun _ ↦ 0) 0) = decide (n % 2 ≠ 0) := by
    simp only [parity, SBool.eval, Sym.eval]
    rw [and1]
    change (!decide ((reg d .r15).toNat % 2 = 0)) = _
    rw [mid.r15, decide_not]
  simp only [PcOk, hc] at hpc
  by_cases he : n % 2 = 0
  · simp only [he, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc
    refine at_pc (hpc.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b2_next]; rfl)))
      (callTurn hp h hstep (j := 2) (.inr rfl) (by omega) mid' fun g s ↦ ?_)
    conv_lhs => rw [show n = n - 2 + 2 by omega]
    exact gkrLayers_even (by omega) g s
  · simp only [he, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hpc
    refine at_pc (hpc.trans (hp.label label_7_at))
      (callTurn hp h hstep (j := 1) (.inl rfl) hn mid' fun g s ↦ ?_)
    by_cases h1 : n = 1
    · subst n; exact gkrLayers_one g s
    · conv_lhs => rw [show n = n - 2 + 2 by omega]
      rw [gkrLayers_odd (by omega), show n - 2 + 1 = n - 1 by omega]
/-- **`gkr_layers`'s contract.** -/
theorem gkrLayers_spec (hp : Placed code k)
    (hstep : ∀ s g, Spec (Labels.label NativeRustcVmX64.Vm.GkrStep.entryLabel) (GkrStepPre a s g) (GkrStepPost a s g)) :
    Spec (Labels.label NativeRustcVmX64.Vm.GkrLayers.entryLabel) (GkrLayersPre a s0 g0) (GkrLayersPost a s0 g0) := by
  intro m0 h
  have hS := h.1
  unfold NativeRustcVmX64.Vm.GkrLayers.entryLabel
  rw [hp.label NativeRustcVmX64.Vm.GkrLayers.entry_at]
  have hwf0 := wf0 h (d := m0) (fun _ h ↦ h) 0
  obtain ⟨hpro, hw0, hbx0, hk0⟩ := ok_b0
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hwf0 nofun
    (match_ofMachine ⟨rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial trivial)
    fun st1 hm1 hpc1 ↦ ?_
  have hw0' : ∀ w ∈ (after b0 entryS).mem, w.r = 0 := fun w hw ↦ (hw0 w hw).1
  have fr1 : Fr m0 48 gkrLayersStack slots (outs m0) 8 st1.data :=
    Fr.of_prologue hS N_ge hwf0 hm1 hpro slots_le slots_cs hw0'
  have hs1 : NativeRustcVm.SameOutside m0.dmem st1.data.dmem
      (NativeRustcVm.InRange (stackBelow m0 48) 48) :=
    fun q hq ↦ hm1.get?_mem0 hwf0 fun hw ↦ hq (written_fb hS N_ge (fun w hw ↦ ⟨hw0' w hw,
      belowRet_spec (belowRet_of_pro hpro) w hw (hw0' w hw)⟩) hw)
  obtain ⟨hts1, hgs1⟩ := keep_ts_gs h (hm1.kept hwf0) hs1 h.2.2.1 h.2.2.2.2.2.2.1
  have hbx1 : (reg st1.data .rbx).toNat % 256 = 1 := by
    rw [reg_val hm1 hbx0]; exact merge_one_mod _
  simp only [Keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at hk0
  have hc : SBool.eval (frameEnv m0 m0 48 [] (fun _ ↦ 0) 0)
      (.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)) =
        decide ((reg m0 .rsi).toNat = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg m0 .rsi) (reg m0 .rsi))
      (BitVec.ofNat 64 0) = _
    rw [test64]
  simp only [PcOk, hc] at hpc1
  by_cases h0 : (reg m0 .rsi).toNat = 0
  · simp only [h0, decide_true, ↓reduceIte] at hpc1
    have hr : (gkrLayers (reg m0 .rsi).toNat g0).run s0 = some (g0, s0) := by
      rw [h0]; exact gkrLayers_zero g0 s0
    refine at_pc (hpc1.trans (hp.label label_6_at)) (Eventually.mono
      (exit_spec hp h fr1 (by rw [hbx1, hr]; rfl) fun g' s' he ↦ ?_) fun _ h ↦
        ⟨h.1, h.2.1, h.2.2⟩)
    rw [hr] at he
    cases he
    exact ⟨hts1, hgs1⟩
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  -- `b1`: the `TState`, `depth`, the `GkrStateW`.
  have hwf1 := wf0 h fr1.frame.kept 0
  obtain ⟨hok1, hmem1, h121, h141, h151, hk1⟩ := ok_b1
  simp only [BodyOk, Bool.and_eq_true] at hok1
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 hwf1 nofun
    (hpc1.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.GkrLayers.b0_next)) (match_head fr1 0) fun st2 hm2 hpc2 ↦ ?_
  have fr2 := (fr1.block0 hS N_ge hwf1 hm2 hok1.1 slots_le (by simp [hmem1])).1
  have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq hwf1 hmem1
  simp only [Keeps, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq] at hk1
  have mid : Mid a s0 g0 m0 (reg m0 .rsi).toNat st2.data :=
    ⟨fr2, (hm2.regs _ _ h121).trans (hm1.regs _ _ hk0.2.2),
      (hm2.regs _ _ h141).trans (hm1.regs _ _ hk0.2.1),
      by rw [reg_of hm2 h151, reg_of hm1 hk0.1],
      by rw [reg_of hm2 hk1]; exact hbx1,
      g0, s0, rfl, by rw [hd2]; exact hts1, by rw [hd2]; exact hgs1, h.2.2.2.2.1⟩
  simp only [PcOk] at hpc2
  refine at_pc (hpc2.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b1_next]))) ?_
  refine loop (I := fun n st ↦ 0 < n ∧ st.pc = Host.addrOf (k + b2Offset) ∧ Mid a s0 g0 m0 n st.data)
    (fun n st ⟨hn, hpc, hmid⟩ ↦ at_pc hpc (Eventually.mono (iter_spec hp h hstep hn hmid)
      fun st' hs ↦ hs.elim (fun h ↦ .inl ⟨h.1, h.2.1, h.2.2⟩)
        fun ⟨n', h1, hlt, hpc', hmid'⟩ ↦ .inr ⟨n', hlt, h1, hpc', hmid'⟩))
    (n := (reg m0 .rsi).toNat) ⟨by omega, rfl, mid⟩

end

end

end NativeRustcVmX64.Bus.GkrLayers
