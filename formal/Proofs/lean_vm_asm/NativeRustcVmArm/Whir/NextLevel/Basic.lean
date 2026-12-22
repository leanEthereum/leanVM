module

public import NativeRustcVmArm.Whir.NextLevel.Exec
public import NativeRustcVmArm.Whir.TFrame
public import NativeRustcVmArm.Whir.Frame
public import NativeRustcVmArm.Whir.State
public import NativeRustcVm.Whir.Model
public meta import NativeRustcVmArm.Spec.Whir
public meta import NativeRustcVmArm.Whir.NextLevel.Exec

/-! Addresses, frame, and the model continuation at the query-sampling boundary. -/

namespace NativeRustcVmArm.Whir.NextLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters

@[expose] public section

abbrev tA (m0 : MachineData) : BitVec 64 := m0.regs.X0.toBitVec
abbrev pA (m0 : MachineData) : BitVec 64 := (whirStackArg m0 0).toBitVec
abbrev gA (m0 : MachineData) (w : WhirStateW) : BitVec 64 :=
  off (pA m0) (gluedOff + 8 + gluedBytes * w.glued.size)

/-- The two externally mutable objects. -/
def outs (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange (tA m0) tstateBytes q ∨ InRange (pA m0) whirBytes q

abbrev NFr (m0 st : MachineData) : Prop := Fr m0 272 nextLevelStack slots keptRegs (outs m0) st
abbrev loc (m0 : MachineData) (o : Nat) : BitVec 64 := off (base m0 272) o
abbrev mu (m0 : MachineData) : Nat := m0.regs.X7.toNat
abbrev alphas (m0 : MachineData) (w : WhirStateW) : Array EW := w.alphas.extract m0.regs.X6.toNat w.alphas.size
abbrev nextParams (m0 : MachineData) : Whir.Level := ⟨m0.regs.X4.toNat, m0.regs.X5.toNat, 0⟩

abbrev runN (level : Whir.Level) (w : WhirStateW) (m0 : MachineData) (s : TState) :
    Option (WhirStateW × TState) :=
  (nextLevelM m0.regs.X1.toNat level (nextParams m0) (mu m0) w (alphas m0 w)).run s

abbrev Goal [Labels] (a : NativeRustcVm.Region) (s : TState) (level : Whir.Level) (w : WhirStateW)
    (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ NextLevelPost a s level w m0 st.data

/-- The model's suffix after drawing the query indices. -/
def suffixM (m0 : MachineData) (point : Array EW) (v : EW) (qs : Array UInt64)
    (w : WhirStateW) : VM WhirStateW := do
  let lam ← sampleChallenge
  let rows ← queryOpenings m0.regs.X1.toNat qs
  let words ← liftOpt (qs.mapM rows.leaf)
  pure (glueLevel w lam point v qs (batchedOf m0.regs.X1.toNat (alphas m0 w) words lam))

abbrev tailSample (m0 : MachineData) (point : Array EW) (v : EW) (qs : Array UInt64)
    (w : WhirStateW) (s : TState) : Option (WhirStateW × TState) :=
  (suffixM m0 point v qs w).run s

end

public section

theorem stack_eq : nextLevelStack = 3248 := rfl

theorem slots_le : ∀ p ∈ slots, 192 ≤ p.1 ∧ p.1 + 8 ≤ 272 := by native_decide

theorem slots_le' : ∀ p ∈ slots, p.1 + 8 ≤ 272 := fun p hp ↦ (slots_le p hp).2

theorem kept_saved : ∀ r ∈ keptRegs, calleeSaved r = true := by native_decide

theorem apart_nat {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) :
    a.toNat + n ≤ b.toNat ∨ b.toNat + m ≤ a.toNat := h

theorem nin {b q : BitVec 64} {n : Nat} (hb : b.toNat + n ≤ 2 ^ 64)
    (h : q.toNat < b.toNat ∨ b.toNat + n ≤ q.toNat) : ¬InRange b n q := by
  rw [Sym.inRange_iff hb]; omega

theorem inr {b q : BitVec 64} {n : Nat} (hb : b.toNat + n ≤ 2 ^ 64) (h : InRange b n q) :
    b.toNat ≤ q.toNat ∧ q.toNat < b.toNat + n := (Sym.inRange_iff hb).mp h

theorem loc_toNat {m0 : MachineData} {o : Nat} (h : 272 ≤ m0.regs.SP.toNat) (ho : o ≤ 272) :
    (loc m0 o).toNat = m0.regs.SP.toNat - 272 + o := by
  have := m0.regs.SP.toNat_lt
  rw [show loc m0 o = base m0 272 + BitVec.ofNat 64 o from rfl,
    NativeRustcVm.toNat_add_ofNat (by rw [base_toNat h]; omega), base_toNat h]

section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m0 : MachineData}

/-- Named precondition projections for the prefix and suffix. -/
structure Input (a : NativeRustcVm.Region) (s : TState) (level : Whir.Level) (w : WhirStateW)
    (m0 : MachineData) : Prop where
  transcript : WhirT m0 (tA m0) a nextLevelStack
  ts : TStateAt m0.dmem (tA m0) a s
  roots : s.roots.size < maxRoots
  openings : OpenOk a s
  state : WhirStateAt m0.dmem (pA m0) w
  rate : level.logInvRate = m0.regs.X2.toNat
  queries : level.queries = m0.regs.X3.toNat
  rate64 : level.logInvRate < 64
  queriesCap : level.queries ≤ queryCap
  width : 3 * 2 ^ m0.regs.X4.toNat ≤ maxLeafWords
  nextRate64 : m0.regs.X5.toNat < 64
  foldStart : m0.regs.X6.toNat ≤ w.alphas.size
  residual : mu m0 ≤ stackCap
  glued : w.glued.size < gluedCap
  arg : Readable m0 m0.regs.SP.toBitVec 8
  argApart : Apart m0.regs.SP.toBitVec 8 (tA m0) tstateBytes
  output : WhirOut m0 (tA m0) a (pA m0) whirBytes nextLevelStack

theorem input (h : NextLevelPre a s level w m0) : Input a s level w m0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

theorem whirOut (h : NextLevelPre a s level w m0) :
    WhirOut m0 (tA m0) a (pA m0) whirBytes nextLevelStack := (input h).output

theorem hN8 (h : NextLevelPre a s level w m0) : 272 ≤ m0.regs.SP.toNat := by
  have hh := (input h).transcript.1.2.1
  rw [stack_eq] at hh
  omega

/-- Context for every callee's transcript and caller-owned output footprint. -/
theorem ctx (h : NextLevelPre a s level w m0) : TCtx m0 272 nextLevelStack (tA m0) a (outs m0) := by
  obtain ⟨hS, hrc, -, htok, -⟩ := (input h).transcript
  have hfp := (input h).ts.footprint
  have ho := (input h).output.1
  have hfr := base_noWrap (F := 272) (hN8 h)
  refine ⟨hS, hrc, htok, hfp, by native_decide, rfl, ?_, ?_, fun _ hq ↦ Or.inl hq, ?_⟩
  · intro q hq
    rcases hq with hq | hq
    · exact NativeRustcVm.Apart.not_inRange htok.2.2 hfp.1.2 hrc.2.1 hq
    · exact NativeRustcVm.Apart.not_inRange ho.2.2.2.2.2 ho.2.1 hrc.2.1 hq
  · intro q hq
    rcases hq with hq | hq
    · exact NativeRustcVm.Apart.not_inRange hfp.2.2 hfp.1.2 hfp.2.1.2 hq
    · exact NativeRustcVm.Apart.not_inRange ho.2.2.2.1 ho.2.1 hfp.2.1.2 hq
  · intro q hq
    rcases hq with hq | hq
    · exact NativeRustcVm.Apart.not_inRange
        (NativeRustcVmArm.Ring.apart_frame hS.2.1 (by native_decide) htok.1) hfp.1.2 hfr hq
    · exact NativeRustcVm.Apart.not_inRange
        (NativeRustcVmArm.Ring.apart_frame hS.2.1 (by native_decide) ho.2.2.2.2.1) ho.2.1 hfr hq

end

end

end NativeRustcVmArm.Whir.NextLevel
