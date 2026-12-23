module

public import NativeRustcVmArm.Whir.FinalLevel.Exec
public import NativeRustcVmArm.Whir.TFrame
public import NativeRustcVmArm.Whir.State
public import NativeRustcVmArm.Whir.WhirLevels.Basis
public import NativeRustcVmArm.Whir.FoldRounds.Basic

/-! The final level's local frame and its writable workspace areas. -/

namespace NativeRustcVmArm.Whir.FinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters

@[expose] public section

def slots : List (Nat × XReg) :=
  [(2160, .X29), (2168, .X30), (2176, .X28), (2184, .X27), (2192, .X26), (2200, .X25),
    (2208, .X24), (2216, .X23), (2224, .X22), (2232, .X21), (2240, .X20), (2248, .X19)]

abbrev tA (m0 : MachineData) : BitVec 64 := m0.regs.X0.toBitVec
abbrev bA (m0 : MachineData) : BitVec 64 := m0.regs.X7.toBitVec
abbrev pA (m0 : MachineData) : BitVec 64 := (whirStackArg m0 0).toBitVec
abbrev qA (m0 : MachineData) : BitVec 64 := off (pA m0) queriesOff
abbrev mu (m0 : MachineData) : Nat := m0.regs.X5.toNat
abbrev rounds (m0 : MachineData) (w : WhirStateW) : Array EW :=
  w.alphas.extract m0.regs.X4.toNat w.alphas.size
abbrev alphaArea (m0 : MachineData) : BitVec 64 := off (pA m0) alphasOff
abbrev alphaBytes : Nat := 728
abbrev outBytes : Nat := queryBufBytes + merkleBytes

def wout (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange (qA m0) outBytes q ∨ InRange (alphaArea m0) alphaBytes q

def outs (m0 : MachineData) (q : BitVec 64) : Prop :=
  wout m0 q ∨ InRange (tA m0) tstateBytes q

abbrev FFr (m0 st : MachineData) : Prop := Fr m0 frameBytes finalLevelStack slots [] (outs m0) st
abbrev loc (m0 : MachineData) (o : Nat) : BitVec 64 := base m0 frameBytes + BitVec.ofNat 64 o
abbrev fenv (m0 st : MachineData) (rs : List (BitVec 64 × Nat)) : Env :=
  Env.ofMachine st ((base m0 frameBytes, frameBytes) :: rs)

section
variable [Labels]

structure Ctx (a : NativeRustcVm.Region) (s0 : TState) (level : Whir.Level) (ba : BasisAddrs) (b : BasisW)
    (w : WhirStateW) (m0 : MachineData) : Prop where
  stack : StackOk m0 finalLevelStack
  rc : RcAt m0 finalLevelStack
  ro : RodataAt m0 finalLevelStack
  tok : TStateOk m0 (tA m0) a finalLevelStack
  tro : NativeRustcVm.RodataApart rodataAddr (tA m0) tstateBytes
  ts0 : TStateAt m0.dmem (tA m0) a s0
  open0 : OpenOk a s0
  wa : WhirAt m0.dmem (pA m0) w
  levelRate : level.logInvRate = m0.regs.X2.toNat
  levelQueries : level.queries = m0.regs.X3.toNat
  bw : BasisWAt m0.dmem (bA m0) ba b
  foldStart : m0.regs.X4.toNat ≤ w.alphas.size
  residual : mu m0 ≤ Whir.residualMaxLog
  alphas : w.alphas.size + mu m0 ≤ stackCap
  lane : m0.regs.X6.toNat ≤ w.alphas.size + mu m0
  gluedStart : ∀ g ∈ w.glued, g.foldStart ≤ w.alphas.size + mu m0
  rate : level.logInvRate < 64
  queries : level.queries ≤ queryCap
  arg : Readable m0 m0.regs.SP.toBitVec 8
  arg_t : Apart m0.regs.SP.toBitVec 8 (tA m0) tstateBytes
  pout : WhirOut m0 (tA m0) a (pA m0) whirBytes finalLevelStack
  bp : BasisIn m0 (bA m0) ba finalLevelStack (pA m0) whirBytes
  bt : BasisIn m0 (bA m0) ba finalLevelStack (tA m0) tstateBytes
  bap : BasisApart (bA m0) ba

abbrev Goal (a : NativeRustcVm.Region) (s0 : TState) (level : Whir.Level) (b : BasisW) (w : WhirStateW)
    (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ FinalLevelPost a s0 level b w m0 st.data

end
end

public section

theorem stack_eq : finalLevelStack = 5488 := by native_decide

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ frameBytes := by native_decide
theorem slots_ge : ∀ p ∈ slots, savedOff ≤ p.1 := by native_decide

theorem frame_sub {m0 : MachineData} {F N : Nat} (hN : N ≤ m0.regs.SP.toNat) (hF : F ≤ N)
    {q : BitVec 64} (hq : InRange (base m0 F) F q) : InRange (stackBelow m0 N) N q := by
  have e1 := base_toNat (m0 := m0) (F := F) (by omega)
  have e2 := base_toNat (m0 := m0) (F := N) hN
  exact NativeRustcVm.InRange.mono hq (base_noWrap (by omega)) (base_noWrap hN)
    (by show (base m0 N).toNat ≤ _; omega) (by show _ ≤ (base m0 N).toNat + _; omega)

theorem loc_toNat {m0 : MachineData} (hN : frameBytes ≤ m0.regs.SP.toNat) {o : Nat} (ho : o ≤ frameBytes) :
    (loc m0 o).toNat = m0.regs.SP.toNat - frameBytes + o := by
  have := m0.regs.SP.toNat_lt
  rw [NativeRustcVm.toNat_add_ofNat (by rw [base_toNat hN]; omega), base_toNat hN]

section
variable [Labels] {a : NativeRustcVm.Region} {s0 : TState} {level : Whir.Level} {ba : BasisAddrs} {b : BasisW}
  {w : WhirStateW} {m0 : MachineData}

theorem Ctx.of_pre (h : FinalLevelPre a s0 level ba b w m0) : Ctx a s0 level ba b w m0 := by
  obtain ⟨⟨hs, hc, hr, ht, htr⟩, hts, hop, hw, hrate, hqueries, hb, hstart, hmu, hal, hl, hg,
    hr64, hqcap, ha, hat, hp, hbp, hbt, hab⟩ := h
  exact ⟨hs, hc, hr, ht, htr, hts, hop, hw, hrate, hqueries, hb, hstart, hmu, hal, hl, hg,
    hr64, hqcap, ha, hat, hp, hbp, hbt, hab⟩

namespace Ctx

variable (c : Ctx a s0 level ba b w m0)
include c

theorem mu5 : mu m0 ≤ 5 := c.residual

theorem foldedCap : 2 ^ mu m0 ≤ 32 := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) c.mu5

theorem hN : finalLevelStack ≤ m0.regs.SP.toNat := c.stack.2.1

theorem hN' : 5488 ≤ m0.regs.SP.toNat := stack_eq ▸ c.hN

theorem pnw : NoWrap (pA m0) whirBytes := c.pout.1.2.1

theorem qnw : NoWrap (qA m0) outBytes := NativeRustcVm.NoWrap.sub c.pnw (by native_decide)

theorem anw : NoWrap (alphaArea m0) alphaBytes := NativeRustcVm.NoWrap.sub c.pnw (by native_decide)

theorem tnw : NoWrap (tA m0) tstateBytes := c.ts0.footprint.1.2

theorem q_sub {q : BitVec 64} (hq : InRange (qA m0) outBytes q) : InRange (pA m0) whirBytes q :=
  NativeRustcVm.InRange.of_sub hq c.pnw (by native_decide)

theorem alpha_sub {q : BitVec 64} (hq : InRange (alphaArea m0) alphaBytes q) : InRange (pA m0) whirBytes q :=
  NativeRustcVm.InRange.of_sub hq c.pnw (by native_decide)

theorem wout_sub {q : BitVec 64} (h : wout m0 q) : InRange (pA m0) whirBytes q :=
  h.elim c.q_sub c.alpha_sub

theorem q_out {q : BitVec 64} (hq : InRange (qA m0) queryBufBytes q) : InRange (qA m0) outBytes q :=
  NativeRustcVm.InRange.mono hq (NativeRustcVm.NoWrap.mono c.qnw (by native_decide)) c.qnw le_rfl
    (Nat.add_le_add_left (by native_decide) _)

theorem merkle_out {q : BitVec 64} (hq : InRange (off (pA m0) merkleOff) merkleBytes q) :
    InRange (qA m0) outBytes q := by
  rw [merkleOff_eq, ← off_off] at hq
  exact NativeRustcVm.InRange.of_sub hq c.qnw le_rfl

theorem outs_not_frame {F : Nat} (hF : F ≤ finalLevelStack) {q : BitVec 64} (hq : outs m0 q) :
    ¬InRange (base m0 F) F q := fun hf ↦ by
  have hs := frame_sub c.hN hF hf
  have hn := base_noWrap c.hN
  rcases hq with hq | hq
  · exact NativeRustcVm.Apart.not_inRange c.pout.1.2.2.2.2.1 c.pnw hn (c.wout_sub hq) hs
  · exact NativeRustcVm.Apart.not_inRange c.tok.1 c.tnw hn hq hs

theorem tctx : TCtx m0 frameBytes finalLevelStack (tA m0) a (outs m0) := by
  have hfp := c.ts0.footprint
  have hrc := c.rc
  have hpo := c.pout.1
  refine ⟨c.stack, hrc, c.tok, hfp, by native_decide, rfl, fun q hq hr ↦ ?_, fun q hq hd ↦ ?_,
    fun _ hq ↦ Or.inr hq, fun _ hq ↦ c.outs_not_frame (by native_decide) hq⟩
  · rcases hq with hq | hq
    · exact NativeRustcVm.Apart.not_inRange hpo.2.2.2.2.2 c.pnw hrc.2.1 (c.wout_sub hq) hr
    · exact NativeRustcVm.Apart.not_inRange c.tok.2.2 c.tnw hrc.2.1 hq hr
  · rcases hq with hq | hq
    · exact NativeRustcVm.Apart.not_inRange hpo.2.2.2.1 c.pnw hfp.2.1.2 (c.wout_sub hq) hd
    · exact NativeRustcVm.Apart.not_inRange hfp.2.2 c.tnw hfp.2.1.2 hq hd

theorem pIn : WhirIn m0 (pA m0) whirBytes finalLevelStack :=
  ⟨⟨c.pout.1.1, c.pnw⟩, c.pout.1.2.2.2.2.1⟩

theorem same {st : MachineData} (hf : FFr m0 st) {x : BitVec 64} {n : Nat} (hnw : NoWrap x n)
    (hs : Apart x n (stackBelow m0 finalLevelStack) finalLevelStack)
    (hp : Apart x n (pA m0) whirBytes) (ht : Apart x n (tA m0) tstateBytes) :
    NativeRustcVm.Layout.Same m0.dmem st.dmem x n := by
  refine NativeRustcVm.Layout.Same.of_sameOutside hf.same fun j hj hr ↦ ?_
  rcases hr with hr | hr | hr
  · exact NativeRustcVm.Apart.not_inRange_add hs hnw (base_noWrap c.hN) hj hr
  · exact NativeRustcVm.Apart.not_inRange_add hp hnw c.pnw hj (c.wout_sub hr)
  · exact NativeRustcVm.Apart.not_inRange_add ht hnw c.tnw hj hr

theorem basis_at {st : MachineData} (hf : FFr m0 st) : BasisWAt st.dmem (bA m0) ba b :=
  WhirLevels.basisWAt_of_same c.bw (c.same hf c.bp.1.1.2 c.bp.1.2 c.bp.2.1 c.bt.2.1) fun r hr ↦
    c.same hf (c.bp.2.2 r hr).1.1.2 (c.bp.2.2 r hr).1.2 (c.bp.2.2 r hr).2 (c.bt.2.2 r hr).2

theorem frame_mapped' {st : MachineData} (hf : FFr m0 st) :
    NativeRustcVm.Mapped st.dmem (base m0 frameBytes) frameBytes :=
  fun i hi ↦ hf.kept _ (frame_mapped c.stack (by native_decide) i hi)

theorem fwf {st : MachineData} (hf : FFr m0 st) : (fenv m0 st []).WF :=
  Env.wf_of ⟨⟨c.frame_mapped' hf, base_noWrap (Nat.le_trans (by native_decide) c.hN)⟩, trivial⟩
    (List.pairwise_singleton _ _)

theorem fwf1 {st : MachineData} (hf : FFr m0 st) {x : BitVec 64} {n : Nat}
    (hm : NativeRustcVm.Mapped m0.dmem x n) (hnw : NoWrap x n)
    (hs : Apart x n (stackBelow m0 finalLevelStack) finalLevelStack) : (fenv m0 st [(x, n)]).WF :=
  Env.wf_of ⟨⟨c.frame_mapped' hf, base_noWrap (Nat.le_trans (by native_decide) c.hN)⟩,
    ⟨fun i hi ↦ hf.kept _ (hm i hi), hnw⟩, trivial⟩
    (List.pairwise_pair.mpr (NativeRustcVm.Apart.symm (NativeRustcVmArm.Ring.apart_frame c.hN (by native_decide) hs)))

theorem aligned : (base m0 frameBytes).toNat % 16 = 0 := frame_aligned c.stack (by native_decide) rfl

theorem fmatch {st : MachineData} (hf : FFr m0 st) : Match (fenv m0 st []) fS st :=
  match_ofMachine ⟨rfl, fun _ ↦ c.aligned, trivial⟩ (by rw [hf.sp]; simp [Sym.eval])
    trivial trivial trivial trivial

section
variable {st : MachineData} {N' : Nat} (hf : FFr m0 st) (hle : frameBytes + N' ≤ finalLevelStack)
include hf hle

theorem stackOk' : StackOk st N' := c.tctx.stackOk hf hle

theorem rcAt' : RcAt st N' := c.tctx.rcAt hf hle

theorem tstateOk' : TStateOk st (tA m0) a N' := c.tctx.tstateOk hf hle

theorem rodataAt' : RodataAt st N' := by
  refine rodataAt_callee c.ro hf.same (fun q hq t ↦ ?_) hf.sp c.hN (by native_decide) (by omega)
  rcases hq with hq | hq | hq
  · exact rodata_not_stack c.ro c.hN t hq
  · exact rodata_not_out c.pout.2 c.pnw t (c.wout_sub hq) (c.ro t).2.1
  · exact rodata_not_out c.tro c.tnw t hq (c.ro t).2.1

theorem whirT : WhirT st (tA m0) a N' :=
  ⟨c.stackOk' hf hle, c.rcAt' hf hle, c.rodataAt' hf hle, c.tstateOk' hf hle, c.tro⟩

theorem localOk' {o n : Nat} (hon : o + n ≤ frameBytes) : OutOk st (tA m0) a (loc m0 o) n N' :=
  c.tctx.localOk hf hle hon

theorem whirIn' {x : BitVec 64} {n : Nat} (h : WhirIn m0 x n finalLevelStack) : WhirIn st x n N' :=
  ⟨⟨fun i hi ↦ hf.kept _ (h.1.1 i hi), h.1.2⟩, hf.apart c.hN h.2 hle⟩

end
end Ctx
end
end

end NativeRustcVmArm.Whir.FinalLevel
