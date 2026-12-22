module

public import Bridge.NativeRustcVmArm.Code.Vm.FoldRounds.Names
public import NativeRustcVmArm.Whir.FoldRounds.Basic
public import NativeRustcVmArm.Whir.WhirLevels.Blocks

/-!
# `whir_levels`: what a callee gets, and the fold rounds' call

The transcript and buffer footprints shrink from the dispatcher's stack budget to a callee's.
`fold_call` links the exact plain-sumcheck call from `Head k` to rejection or `Mid k`. The
outgoing stack word for the other callees is mapped and apart from the transcript.
-/

namespace NativeRustcVmArm.Whir.WhirLevels

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Layout.Ladder

public section

theorem apart_sub {a b : BitVec 64} {n m o k : Nat} (h : Apart a n b m) (hnw : NoWrap a n)
    (hk : o + k ≤ n) : Apart (a + BitVec.ofNat 64 o) k b m := by
  have := NativeRustcVm.toNat_add_ofNat_le (a := a) (i := o) (by unfold NoWrap at hnw; omega)
  unfold NoWrap at hnw
  unfold Apart at h ⊢
  omega

theorem rodataApart_sub [Kraken.Labels] {a : BitVec 64} {n o k : Nat}
    (h : NativeRustcVm.RodataApart rodataAddr a n) (hnw : NoWrap a n) (hk : o + k ≤ n) :
    NativeRustcVm.RodataApart rodataAddr (a + BitVec.ofNat 64 o) k := fun t ↦
  apart_sub (h t) hnw hk

theorem outOk_sub [Kraken.Labels] {m : MachineData} {t : BitVec 64} {a : NativeRustcVm.Region} {x : BitVec 64}
    {n N o k : Nat} (h : OutOk m t a x n N) (hk : o + k ≤ n) :
    OutOk m t a (x + BitVec.ofNat 64 o) k N :=
  ⟨NativeRustcVm.Mapped.sub h.1 hk, NativeRustcVm.NoWrap.sub h.2.1 hk, apart_sub h.2.2.1 h.2.1 hk,
    apart_sub h.2.2.2.1 h.2.1 hk, apart_sub h.2.2.2.2.1 h.2.1 hk,
    apart_sub h.2.2.2.2.2 h.2.1 hk⟩

theorem whirOut_sub [Kraken.Labels] {m : MachineData} {t : BitVec 64} {a : NativeRustcVm.Region} {x : BitVec 64}
    {n N o k : Nat} (h : WhirOut m t a x n N) (hk : o + k ≤ n) :
    WhirOut m t a (x + BitVec.ofNat 64 o) k N :=
  ⟨outOk_sub h.1 hk, rodataApart_sub h.2 h.1.2.1 hk⟩

theorem whirIn_sub {m : MachineData} {x : BitVec 64} {n N o k : Nat} (h : WhirIn m x n N)
    (hk : o + k ≤ n) : WhirIn m (x + BitVec.ofNat 64 o) k N :=
  ⟨⟨NativeRustcVm.Mapped.sub h.1.1 hk, NativeRustcVm.NoWrap.sub h.1.2 hk⟩,
    apart_sub h.2 h.1.2 hk⟩

section
variable [Kraken.Labels] {a : NativeRustcVm.Region} {s0 : TState} {levels : List Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {claim : EW} {m0 : MachineData} {rate : Nat}
  {F : Nat} {sl : List (Nat × XReg)} {kp : List XReg} {st : MachineData} {N' : Nat}

namespace Ctx

variable (c : Ctx a s0 levels ba b claim m0 rate)
  (hf : Fr m0 F whirLevelsStack sl kp (outs m0) st) (hF : F ≤ whirLevelsStack) (h16 : F % 16 = 0)
  (hle : F + N' ≤ whirLevelsStack)
include c hf hF h16 hle

/-- The read-only data for a callee. -/
theorem rodataAt : RodataAt st N' := by
  refine rodataAt_callee c.ro hf.same (fun q hq t ↦ ?_) hf.sp c.hN hF (by omega)
  rcases hq with hq | hq | hq
  · exact rodata_not_stack c.ro c.hN t hq
  · exact rodata_not_out c.pout.2 c.pout.1.2.1 t hq (c.ro t).2.1
  · exact rodata_not_out c.tro c.ts0.footprint.1.2 t hq (c.ro t).2.1

/-- **The transcript's context** for a callee. -/
theorem whirT : WhirT st (tA m0) a N' :=
  ⟨(c.tctx hF h16).stackOk hf hle, (c.tctx hF h16).rcAt hf hle, c.rodataAt hf hF h16 hle,
    (c.tctx hF h16).tstateOk hf hle, c.tro⟩

/-- An output for a callee. -/
theorem whirOut {o : BitVec 64} {n : Nat} (h : WhirOut m0 (tA m0) a o n whirLevelsStack) :
    WhirOut st (tA m0) a o n N' :=
  ⟨(c.tctx hF h16).outOk hf hle h.1, h.2⟩

omit hF h16 in
/-- An input for a callee. -/
theorem whirIn {x : BitVec 64} {n : Nat} (h : WhirIn m0 x n whirLevelsStack) :
    WhirIn st x n N' :=
  ⟨⟨fun i hi ↦ hf.kept _ (h.1.1 i hi), h.1.2⟩, hf.apart c.hN h.2 hle⟩

omit hF h16 in
/-- The basis's areas for a callee. -/
theorem basisIn {x o : BitVec 64} {n : Nat} (h : BasisIn m0 x ba whirLevelsStack o n) :
    BasisIn st x ba N' o n :=
  ⟨c.whirIn hf hle h.1, h.2.1, fun r hr ↦ ⟨c.whirIn hf hle (h.2.2 r hr).1,
    (h.2.2 r hr).2⟩⟩

end Ctx

omit [Kraken.Labels] in
/-- The callee-saved registers kept keep `Regs`. -/
theorem Regs.saved {len : Nat} {st st' : MachineData} (h : Regs m0 len st)
    (hcs : ∀ r, calleeSaved r = true → st'.regs.getXReg r = st.regs.getXReg r) :
    Regs m0 len st' where
  x19 := (hcs .X19 rfl).trans h.x19
  x20 := (hcs .X20 rfl).trans h.x20
  x21 := (hcs .X21 rfl).trans h.x21
  x22 := (hcs .X22 rfl).trans h.x22
  x23 := (hcs .X23 rfl).trans h.x23
  x24 := by rw [hcs .X24 rfl]; exact h.x24
  x25 := (hcs .X25 rfl).trans h.x25

omit [Kraken.Labels] in
/-- Registers and memory kept keep `Regs`. -/
theorem Regs.congr {len : Nat} {st st' : MachineData} (h : Regs m0 len st)
    (he : ∀ r, st'.regs.getXReg r = st.regs.getXReg r) : Regs m0 len st' :=
  h.saved fun r _ ↦ he r

theorem Ctx.stackArg_ok (c : Ctx a s0 levels ba b claim m0 rate) {st : MachineData}
    (hf : WFr m0 st) : Readable st st.regs.SP.toBitVec 8 ∧
      Apart st.regs.SP.toBitVec 8 (tA m0) tstateBytes := by
  have hN := c.hN
  have hv := stack_val.1
  have hs : st.regs.SP.toBitVec = base m0 112 := hf.sp
  have hb := base_toNat (m0 := m0) (F := 112) (by omega)
  have hn := base_toNat (m0 := m0) (F := whirLevelsStack) hN
  obtain ⟨hm, hw⟩ := frame_region c hf
  rw [hs]
  refine ⟨⟨fun i hi ↦ hm i (by omega), NativeRustcVm.NoWrap.mono hw (by decide)⟩, ?_⟩
  have ht := c.tok.1
  change Apart (tA m0) tstateBytes (base m0 whirLevelsStack) whirLevelsStack at ht
  unfold Apart at ht ⊢
  omega

omit [Kraken.Labels] in
theorem changesFor {st st' : MachineData} {N : Nat}
    (ht : st.regs.X0.toBitVec = tA m0) {p : BitVec 64} {size : Nat}
    (hp : p = pA m0) (hsize : size ≤ whirBytes)
    (hw : NoWrap (pA m0) whirBytes)
    (h : ChangesIn st st' N [⟨p, size⟩, ⟨st.regs.X0.toBitVec, tstateBytes⟩]) :
    SameOutside st.dmem st'.dmem (fun q ↦ InRange (stackBelow st N) N q ∨ outs m0 q) := by
  refine NativeRustcVm.SameOutside.mono h fun q hq ↦ ?_
  rcases hq with ⟨r, hr, hq⟩ | hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · right; left
      change InRange p size q at hq
      rw [hp] at hq
      exact NativeRustcVm.InRange.mono hq (NativeRustcVm.NoWrap.mono hw hsize) hw le_rfl
        (Nat.add_le_add_left hsize _)
    · right; right
      rw [← ht]
      exact hq
  · exact Or.inl hq
end

/-! ## `fold_rounds` -/

/-- The proof state after the fold call, or rejection by its sumcheck. -/
@[expose] def FoldResult (a : NativeRustcVm.Region) (s0 : TState) (levels : List Whir.Level)
    (b : BasisW) (claim : EW) (m0 : MachineData) (rate k : Nat) (m : MachineData) : Prop :=
  (m.regs.X0 = 0 ∧ runAll s0 levels b claim m0 = none) ∨
    (m.regs.X0 = 1 ∧ ∃ s' w', Mid a s0 levels b claim m0 rate k s' w' m)

section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {levels : List Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {claim : EW} {m0 : MachineData} {rate : Nat}

/-- **`fold_rounds`** at level `k`: the run rejected (`0`), or `Mid k` (`1`). -/
theorem fold_call
    (hfr : ∀ a s w, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.FoldRounds.entryLabel) (FoldRoundsPre a s w)
      (FoldRoundsPost a s w))
    (c : Ctx a s0 levels ba b claim m0 rate) {k : Nat} {s : TState} {w : WhirStateW}
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    (hh : Head a s0 levels b claim m0 k s w st.data)
    (hpc : st.pc = Kraken.Labels.label! NativeRustcVmArm.Vm.FoldRounds.entryLabel ∧ retOf st.data = next)
    (hx0 : st.data.regs.X0 = m0.regs.X0) (hx1 : st.data.regs.X1.toNat = foldAt k)
    (hx2 : st.data.regs.X2 = m0.regs.X6)
    (hx26 : (st.data.regs.getXReg .X26).toNat = alphasAt k)
    (hx27 : X27Ok m0 levels.length k st.data)
    (cont : ∀ m2, WFr m0 m2 → FoldResult a s0 levels b claim m0 rate k m2 →
      Eventually (step1 Host.exe) R ⟨m2, next⟩) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hv, hv1, -, -⟩ := stack_val
  have hle : 112 + foldRoundsStack ≤ whirLevelsStack := by omega
  have hf := hh.fr
  have hk := hh.lt
  have ht : st.data.regs.X0.toBitVec = tA m0 := by rw [hx0]
  have hp : st.data.regs.X2.toBitVec = pA m0 := by rw [hx2]
  have hsize : stateBytes ≤ whirBytes := by decide
  have hb : w.alphas.size + st.data.regs.X1.toNat ≤ stackCap := by
    rw [hx1, hh.alphas, alphasAt_succ]
    exact (c.consumed_le hk).trans c.logN_le.2
  have hpre : FoldRoundsPre a s w st.data := by
    rw [FoldRoundsPre, ht, hp]
    have ho := whirOut_sub (o := 0) c.pout (by simpa using hsize)
    rw [NativeRustcVm.addr_add_zero] at ho
    exact ⟨c.whirT hf (by omega) rfl hle, hh.ts, hh.ws, hb,
      c.whirOut hf (by omega) rfl hle ho⟩
  refine Fr.leafAt hf c.hN hle keep_saved slots_le (fun q hq ↦ c.outs_not_frame (by omega) hq)
    (hfr a s w) hpc hpre (fun m' hq ↦
      ⟨changesFor ht hp hsize c.pout.1.2.1 hq.2.2.1, hq.2.2.2⟩)
    fun m2 hf2 hq hcs ↦ cont m2 hf2 ?_
  obtain ⟨h0, hsome, -, -⟩ := hq
  rw [hx1] at h0 hsome
  have hrun := hh.run
  rw [c.drop_eq hk] at hrun
  rcases hres : (foldRounds (foldAt k) w).run s with _ | ⟨⟨w', rs⟩, s'⟩
  · rw [hres] at h0
    exact .inl ⟨h0, hrun.trans (run_none (level := lvl (logN m0) rate k) hres)⟩
  · rw [hres] at h0
    obtain ⟨hws', hts'⟩ := hsome w' rs s' hres
    obtain ⟨ha', hg', hr', hrs⟩ := foldRounds_facts hres
    have e26 : (m2.regs.getXReg .X26).toNat = alphasAt k := by rw [hcs .X26 rfl]; exact hx26
    have e27 : X27Ok m0 levels.length k m2 := by
      unfold X27Ok; rw [hcs .X27 rfl]; exact hx27
    rw [hh.alphas] at hrs
    refine .inr ⟨h0, s', w', hf2, hh.regs.saved hcs, e26, e27, ?_, ?_, hk, ?_, ?_, ?_, ?_, ?_,
      fun hk1 ↦ ?_, fun hk1 ↦ ?_⟩
    · rw [← ht]; exact hts'
    · rw [← hp]; exact hws'
    · rw [ha', hh.alphas, alphasAt_succ]
    · rw [hg', hh.glued]
    · intro g hg
      rw [hg'] at hg
      exact (hh.starts g hg).trans (by omega)
    · rw [hr']; exact hh.roots
    · exact ⟨hr' ▸ hh.openOk.1, hh.openOk.2⟩
    · rw [List.drop_eq_nil_of_le (by omega)] at hrun
      rw [hrs]
      exact hrun.trans (run_final (level := lvl (logN m0) rate k) hres)
    · rw [c.drop_eq hk1] at hrun ⊢
      rw [hrs]
      exact hrun.trans (run_next (level := lvl (logN m0) rate k) hres)

end

end

end NativeRustcVmArm.Whir.WhirLevels
