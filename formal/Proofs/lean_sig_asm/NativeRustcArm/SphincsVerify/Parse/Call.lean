module

public import NativeRustcArm.SphincsVerify.Parse.Glue
public import NativeRustcArm.SphincsVerify.Parse.Env
public import NativeRustcArm.SphincsVerify.Step

/-!
# The parse's blocks and calls in the frame and an input buffer

`Run.pfall`, `Run.pcond`, `Run.pmemcpy`, `Run.pmemset`: a block run by the executor in
`envG m rs`, in a state `m` of the frame (`Frame`), then its exit. The registers a call reads are
given as `RegIs` of the state after the block. The continuation of a call gets the state before it
(`m₁`, the block's result), the state after, and the callee's frame effects.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustcArm.Sym

public section

variable [NativeRustcArm.Host]

/-- **A block of the parse falling through.** -/
theorem Run.pfall (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {rs : List (BitVec 64 × Nat)} {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j') (hne : ds ≠ [])
    {S₀ S' : SState} (hx : exec ds S₀ = some (S', .fall)) {m : MachineData} (hF : r.Frame m)
    (hwf : (r.envG m rs).WF) (hm : Match (r.envG m rs) S₀ m) (hsp : S'.sp = .ptr 0 0)
    (hx29 : S'.reg .X29 = some (.ptr 0 16864)) (hfw : frameWrites S' = true)
    {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.envG m rs) S' m₁ → r.Frame m₁ →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₁, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ :=
  Run.fallStep r hp hb hj hne hwf hx hm fun m₁ hm₁ ↦
    h m₁ hm₁ (Run.Frame.of_matchG r hpre hF hm₁ hwf hsp hx29 hfw)

/-- **A block of the parse ending in a conditional branch.** -/
theorem Run.pcond (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {rs : List (BitVec 64 × Nat)} {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j') (hne : ds ≠ [])
    {S₀ S' : SState} {c : SBool} {l : Label} (hx : exec ds S₀ = some (S', .cond c l))
    {m : MachineData} (hF : r.Frame m) (hwf : (r.envG m rs).WF) (hm : Match (r.envG m rs) S₀ m)
    (hsp : S'.sp = .ptr 0 0) (hx29 : S'.reg .X29 = some (.ptr 0 16864))
    (hfw : frameWrites S' = true) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.envG m rs) S' m₁ → r.Frame m₁ →
      (c.eval (r.envG m rs) = true → Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₁, Kraken.Labels.label! l⟩) ∧
      (c.eval (r.envG m rs) = false → Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₁, r.pc j'⟩)) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  have hk' := hb.trans hp.1 hne
  refine exec_then hk' hx hwf hm fun st hm' hpc ↦ ?_
  obtain ⟨m₁, pc⟩ := st
  have hF₁ := Run.Frame.of_matchG r hpre hF hm' hwf hsp hx29 hfw
  obtain ⟨h1, h2⟩ := h m₁ hm' hF₁
  simp only [PcOk] at hpc
  rw [Nat.add_assoc, hj] at hpc
  cases hc : c.eval (r.envG m rs)
  · rw [hc] at hpc
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc
    subst hpc
    exact h2 hc
  · rw [hc] at hpc
    simp only [↓reduceIte] at hpc
    subst hpc
    exact h1 hc

/-- **A block of the parse, then a call**: the callee's contract, its precondition from the
state after the block. -/
theorem Run.pcall (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {rs : List (BitVec 64 × Nat)} {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {S₀ S' : SState} {l : Label} (hx : exec ds S₀ = some (S', .call l)) {m : MachineData}
    (hF : r.Frame m) (hwf : (r.envG m rs).WF) (hm : Match (r.envG m rs) S₀ m)
    (hsp : S'.sp = .ptr 0 0) (hx29 : S'.reg .X29 = some (.ptr 0 16864))
    (hfw : frameWrites S' = true) {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : Spec (Kraken.Labels.label! l) P Q) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.envG m rs) S' m₁ → r.Frame m₁ → P m₁ ∧
      ∀ m₂, Q m₁ m₂ → Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ :=
  Run.callStep r hp hb hj hwf hx hm hspec fun m₁ hm₁ ↦
    h m₁ hm₁ (Run.Frame.of_matchG r hpre hF hm₁ hwf hsp hx29 hfw)

/-- **`memcpy(a, b, n)` after a block** of the parse, frame to frame. -/
theorem Run.pmemcpy (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {rs : List (BitVec 64 × Nat)} {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {S₀ S' : SState} (hx : exec ds S₀ = some (S', .call NativeRustcArm.Common.Memcpy.entryLabel))
    {m : MachineData} (hF : r.Frame m) (hwf : (r.envG m rs).WF) (hm : Match (r.envG m rs) S₀ m)
    (hsp : S'.sp = .ptr 0 0) (hx29 : S'.reg .X29 = some (.ptr 0 16864))
    (hfw : frameWrites S' = true) {a b n : Nat}
    (h0 : ∀ m₁, Match (r.envG m rs) S' m₁ → Run.RegIs m₁ .X0 (r.off a))
    (h1 : ∀ m₁, Match (r.envG m rs) S' m₁ → Run.RegIs m₁ .X1 (r.off b))
    (h2 : ∀ m₁, Match (r.envG m rs) S' m₁ → m₁.regs.X2.toNat = n)
    (ha : a + n ≤ 16864) (hbn : b + n ≤ 16960) (hab : a + n ≤ b ∨ b + n ≤ a)
    {R : MachineState → Prop}
    (h : ∀ m₁ m₂, Match (r.envG m rs) S' m₁ → r.Frame m₁ → r.Frame m₂ → Saved m₁ m₂ →
      BytesAt m₂.dmem (r.off a) (bytesOf m₁.dmem (r.off b) n) →
      SameOutside m₁.dmem m₂.dmem (InRange (r.off a) n) →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  refine r.pcall hp hpre hb hj hx hF hwf hm hsp hx29 hfw hc.1 fun m₁ hm₁ hF₁ ↦ ?_
  have r0 := h0 m₁ hm₁
  have r1 := h1 m₁ hm₁
  have r2 := h2 m₁ hm₁
  refine ⟨r.memcpy_pre hpre hF₁ r0 r1 r2 (by omega) hbn hab, fun m₂ hQ ↦ ?_⟩
  obtain ⟨hB, hout, hS⟩ := r.memcpy_out r0 r1 r2 hQ
  have hout' : SameOutside m₁.dmem m₂.dmem (InRange (r.off a) n) :=
    SameOutside.mono hout fun p hp' ↦ by
      rcases hp' with h' | h'
      · exact h'
      · exact absurd h' (by unfold InRange; exact Nat.not_lt_zero _)
  have hF₂ := r.frame_of_call hpre hF₁ hS ha (by decide : 0 ≤ calleeStack) hout
  exact h m₁ m₂ hm₁ hF₁ hF₂ hS hB hout'

/-- **`memset(a, 0, n)` after a block** of the parse. -/
theorem Run.pmemset (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {rs : List (BitVec 64 × Nat)} {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {S₀ S' : SState} (hx : exec ds S₀ = some (S', .call NativeRustcArm.Common.Memset.entryLabel))
    {m : MachineData} (hF : r.Frame m) (hwf : (r.envG m rs).WF) (hm : Match (r.envG m rs) S₀ m)
    (hsp : S'.sp = .ptr 0 0) (hx29 : S'.reg .X29 = some (.ptr 0 16864))
    (hfw : frameWrites S' = true) {a n : Nat}
    (h0 : ∀ m₁, Match (r.envG m rs) S' m₁ → Run.RegIs m₁ .X0 (r.off a))
    (h1 : ∀ m₁, Match (r.envG m rs) S' m₁ → m₁.regs.X1.toUInt8 = 0)
    (h2 : ∀ m₁, Match (r.envG m rs) S' m₁ → m₁.regs.X2.toNat = n) (ha : a + n ≤ 16864)
    {R : MachineState → Prop}
    (h : ∀ m₁ m₂, Match (r.envG m rs) S' m₁ → r.Frame m₁ → r.Frame m₂ → Saved m₁ m₂ →
      BytesAt m₂.dmem (r.off a) (List.replicate n 0) →
      SameOutside m₁.dmem m₂.dmem (InRange (r.off a) n) →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  refine r.pcall hp hpre hb hj hx hF hwf hm hsp hx29 hfw hc.2.1 fun m₁ hm₁ hF₁ ↦ ?_
  have r0 := h0 m₁ hm₁
  have r2 := h2 m₁ hm₁
  refine ⟨r.memset_pre hpre hF₁ r0 r2 (by omega), fun m₂ hQ ↦ ?_⟩
  obtain ⟨hB, hout, hS⟩ := r.memset_out r0 r2 hQ
  rw [h1 m₁ hm₁] at hB
  have hout' : SameOutside m₁.dmem m₂.dmem (InRange (r.off a) n) :=
    SameOutside.mono hout fun p hp' ↦ by
      rcases hp' with h' | h'
      · exact h'
      · exact absurd h' (by unfold InRange; exact Nat.not_lt_zero _)
  have hF₂ := r.frame_of_call hpre hF₁ hS ha (by decide : 0 ≤ calleeStack) hout
  exact h m₁ m₂ hm₁ hF₁ hF₂ hS hB hout'

end

end NativeRustcArm.SphincsVerifyProof
