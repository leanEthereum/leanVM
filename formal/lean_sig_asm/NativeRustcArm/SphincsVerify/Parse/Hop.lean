module

public import NativeRustcArm.SphincsVerify.Parse.Facts
public meta import NativeRustcArm.SphincsVerify.Parse.Chain

/-!
# A `memcpy` hop between frame scratch areas

`Run.hop`: a block that only sets up the arguments and calls `memcpy(a, b, n)` between frame
areas, with the layer stages' facts and registers carried: the registers `kn` (atoms in the
block), the facts `L` apart from the destination, the source's bytes moved to the destination.
-/

namespace NativeRustcArm.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify

@[expose] public section

/-- The registers `kn` hold their values. -/
def RegsAre (m : MachineData) (kn : List (XReg × BitVec 64)) : Prop :=
  ∀ p ∈ kn, Run.RegIs m p.1 p.2

theorem RegsAre.nil (m : MachineData) : RegsAre m [] := fun _ h ↦ by simp at h

theorem RegsAre.cons {m : MachineData} {y : XReg} {v : BitVec 64} {kn : List (XReg × BitVec 64)}
    (h : Run.RegIs m y v) (hk : RegsAre m kn) : RegsAre m ((y, v) :: kn) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h
  · exact hk p hp

theorem RegsAre.head {m : MachineData} {y : XReg} {v : BitVec 64} {kn : List (XReg × BitVec 64)}
    (h : RegsAre m ((y, v) :: kn)) : Run.RegIs m y v := h _ List.mem_cons_self

theorem RegsAre.tail {m : MachineData} {y : XReg} {v : BitVec 64} {kn : List (XReg × BitVec 64)}
    (h : RegsAre m ((y, v) :: kn)) : RegsAre m kn := fun p hp ↦ h p (List.mem_cons_of_mem _ hp)

theorem RegsAre.of_append_left {m : MachineData} {kn kn' : List (XReg × BitVec 64)}
    (h : RegsAre m (kn ++ kn')) : RegsAre m kn := fun p hp ↦ h p (List.mem_append_left _ hp)

theorem RegsAre.of_append_right {m : MachineData} {kn kn' : List (XReg × BitVec 64)}
    (h : RegsAre m (kn ++ kn')) : RegsAre m kn' := fun p hp ↦ h p (List.mem_append_right _ hp)

/-- **Registers kept through a block and a call**: callee-saved atoms of the block. -/
theorem RegsAre.after [Labels] {env : Env} {S : SState} {m m₁ m₂ : MachineData} {kn : List (XReg × BitVec 64)}
    (hm : Match env S m₁) (hS : Saved m₁ m₂)
    (hat : ∀ y ∈ kn.map Prod.fst, S.reg y = some (.reg y) ∧ calleeSaved y = true)
    (henv : ∀ y, env.regs y = (m.regs.getXReg y).toBitVec) (h : RegsAre m kn) : RegsAre m₂ kn := by
  intro p hp
  obtain ⟨h1, h2⟩ := hat p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have := (regs_after hm hS h2 h1).trans (henv p.1)
  unfold Run.RegIs at *
  rw [this]
  exact h p hp

/-- `b7`..: the frame, SP its base. -/
def s7' : SState := init [(25776, true)] (.ptr 0 0) [(.X29, .ptr 0 25680)]

theorem noWriteIn_of_nil {S : SState} (h : S.mem = []) (o n : Nat) : Run.noWriteIn S o n = true := by
  simp [Run.noWriteIn, h]

end

public section

variable (r : Run) [NativeRustcArm.Host]

/-- **A `memcpy(a, b, 1296)` hop**: the source's bytes `cs` move to the destination; the facts
`L` apart from it and the registers `kn` are kept. -/
theorem hop (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {L : List Fact}
    {kn : List (XReg × BitVec 64)} {a b : Nat} {cs : List UInt8} (hcs : cs.length = 1296)
    {ds : List Directive} {j j' : Nat} (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j)
    (hj : j + ds.length = j') {S' : SState}
    (hx : exec ds s7' = some (S', .call NativeRustcArm.Common.Memcpy.entryLabel))
    (hsp : S'.sp = .ptr 0 0) (hx29 : S'.reg .X29 = some (.ptr 0 25680))
    (hfw : Run.frameWrites S' = true) (hmem : S'.mem = [])
    (h0 : S'.reg .X0 = some (.ptr 0 a)) (h1 : S'.reg .X1 = some (.ptr 0 b))
    (h2 : S'.reg .X2 = some (.lit 1296))
    (hat : ∀ y ∈ kn.map Prod.fst, S'.reg y = some (.reg y) ∧ calleeSaved y = true)
    {kn' : List (XReg × BitVec 64)}
    (hset : ∀ m₀ m₁, Match (r.envG m₀ []) S' m₁ → RegsAre m₁ kn')
    (hcs' : ∀ y ∈ kn'.map Prod.fst, calleeSaved y = true)
    (hFr : InFrame L = true) (hAp : Apart' L a 1296 = true) (hab : a + 1296 ≤ b ∨ b + 1296 ≤ a)
    (ha : a + 1296 ≤ 25680) (hbn : b + 1296 ≤ 25776) {m : MachineData} (hF : r.Frame m)
    (hL : Facts r m L) (hsrc : BytesAt m.dmem (r.off b) cs) (hk : RegsAre m kn)
    {R : MachineState → Prop}
    (cont : ∀ m₂, r.Frame m₂ → Facts r m₂ L → BytesAt m₂.dmem (r.off a) cs →
      RegsAre m₂ (kn ++ kn') →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
  have hm : Match (r.envG m []) s7' m :=
    r.match_frame hpre hF (known := [(.X29, .ptr 0 25680)])
      ⟨hF.2.1.trans (Run.eval_ptr0G r (m := m) (rs := []) 25680).symm, trivial⟩ trivial trivial trivial
  refine r.pmemcpy hp hpre hc (rs := []) hb hj hx hF hwf hm hsp hx29 hfw (a := a) (b := b) (n := 1296)
    (fun m₁ hm₁ ↦ (hm₁.regs .X0 _ h0).trans (Run.eval_ptr0G r (m := m) (rs := []) a))
    (fun m₁ hm₁ ↦ (hm₁.regs .X1 _ h1).trans (Run.eval_ptr0G r (m := m) (rs := []) b))
    (fun m₁ hm₁ ↦ x2_lit hm₁ h2 (by omega)) ha hbn hab ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hsrc₁ : BytesAt m₁.dmem (r.off b) cs :=
    r.bytesAt_keptG hpre hm₁ hwf (by omega) hsrc (by simp [hmem]) (noWriteIn_of_nil hmem _ _)
  have hL₁ : Facts r m₁ L :=
    Facts.of_block r hpre hm₁ hwf (by simp [hmem]) hFr
      (by simp only [List.all_eq_true]; intro p _; exact noWriteIn_of_nil hmem _ _) hL
  rw [bytesOf_eq hsrc₁ hcs] at hB
  refine cont m₂ hF₂ (Facts.of_range r hpre hFr (by omega) hAp hout hL₁) hB ?_
  have k1 := RegsAre.after hm₁ hS hat (fun _ ↦ rfl) hk
  have k2 : RegsAre m₂ kn' := by
    intro p hp
    have := hset m m₁ hm₁ p hp
    unfold Run.RegIs at *
    rw [hS.1 p.1 (hcs' p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))]
    exact this
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact k1 p hp
  · exact k2 p hp

end

end NativeRustcArm.SphincsVerifyProof.Parse
