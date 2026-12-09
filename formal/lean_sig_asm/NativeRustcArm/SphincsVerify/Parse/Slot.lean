module

public import NativeRustcArm.SphincsVerify.Parse.Turn

/-!
# A copy loop's turn: one 18-byte value from the raw signature into the frame

The 72-turn loops that copy a layer's chain values run each turn with region 0 the 18-byte frame
slot written, region 1 the 18-byte slice read, SP an atom (`Run.envS`).
`Run.slotTurn`: a turn's block, the frame's invariant after it, the slot's new bytes.
-/

namespace NativeRustcArm.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify

public section

variable (r : Run)

/-- The environment of a turn: the frame slot at `d`, the raw signature's slice at `s`. -/
abbrev envS (m : MachineData) (d s : Nat) : Env :=
  Env.ofMachine m [(r.off d, 18), (r.sigPtr + BitVec.ofNat 64 s, 18)]

/-- **A slot turn's environment is well formed.** -/
theorem envS_wf [Labels] (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {d s : Nat}
    (hd : d + 18 ≤ 25680) (hs : s + 18 ≤ 9930) : (envS r m d s).WF := by
  obtain ⟨hm1, hn1⟩ := r.frame_mapped hpre hF (a := d) (n := 18) (by omega)
  obtain ⟨hm2, hn2⟩ := sig_reg r hpre hF.2.2.2.1 hs (by omega)
  refine Env.wf_of ⟨⟨hm1, hn1⟩, ⟨hm2, hn2⟩, trivial⟩ (List.pairwise_pair.mpr ?_)
  exact apart_sig r hpre (by omega) hs (by omega)

/-- **A block's writes all in region `k`**: memory changed only there. -/
theorem sameOutside_region [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hwf : env.WF) {k : Nat} {B : BitVec 64} {sz : Nat} (hb : env.regions[k]? = some (B, sz))
    (hall : S.mem.all (fun w ↦ w.r == k && decide (w.off + w.n ≤ sz)) = true) :
    SameOutside env.mem0 m.dmem (InRange B sz) := by
  have hnw := hwf.noWrap k B sz hb
  intro p hp
  apply hm.get?_mem0 hwf
  rintro ⟨w, hw, b, sz', hb', h1, h2⟩
  have := List.all_eq_true.mp hall w hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  obtain ⟨hr, hn⟩ := this
  rw [hr, hb] at hb'
  simp only [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  apply hp
  rw [Sym.inRange_iff (by omega)]
  omega

variable [NativeRustcArm.Host]

/-- **A turn of a copy loop**: the block copies the raw slice at `s` to the frame slot at `d`. -/
theorem slotTurn (hp : Placed code r.k) (hpre : r.Pre) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    (hne : ds ≠ []) {S₀ S' : SState} {c : SBool} {l : Label}
    (hx : exec ds S₀ = some (S', .cond c l)) {m : MachineData} (hF : r.Frame m) {d s : Nat}
    (hd : d + 18 ≤ 25680) (hs : s + 18 ≤ 9930) (hm : Match (envS r m d s) S₀ m)
    (hsp : S'.sp = .sp) (hx29 : S'.reg .X29 = some (.reg .X29))
    (hcopy : copies S'.mem 0 0 1 0 18 = true)
    (hmem : S'.mem.all (fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 18)) = true)
    {R : MachineState → Prop}
    (h : ∀ m₁, Match (envS r m d s) S' m₁ → r.Frame m₁ →
      BytesAt m₁.dmem (r.off d) (slice r.sigBytes s 18) →
      SameOutside m.dmem m₁.dmem (InRange (r.off d) 18) →
      ((c.eval (envS r m d s) = true →
        Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₁, Labels.label l⟩) ∧
      (c.eval (envS r m d s) = false →
        Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₁, r.pc j'⟩))) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  have hwf := envS_wf r hpre hF hd hs
  have hk' := hb.trans hp.1 hne
  refine exec_then hk' hx hwf hm fun st hm' hpc ↦ ?_
  obtain ⟨m₁, pc⟩ := st
  have hb0 : (envS r m d s).regions[0]? = some (r.off d, 18) := rfl
  have hout := sameOutside_region hm' hwf hb0 hmem
  have hF₁ : r.Frame m₁ := by
    refine hF.of_block ?_ ?_ hout (fun p hp' ↦ r.inRange_off hpre (by omega) hp') (hm'.kept hwf)
    · rw [hm'.sp, hsp]; exact hF.1
    · rw [hm'.regs .X29 _ hx29]; exact hF.2.1
  have hbytes : BytesAt m₁.dmem (r.off d) (slice r.sigBytes s 18) := by
    have := copy hm' hb0 (o := 0) (r' := 1) (o' := 0) (n := 18) (by omega) hcopy
      (bs := slice r.sigBytes s 18) (by simp [slice, r.hsig]; omega) (by
        show BytesAt m.dmem (r.sigPtr + BitVec.ofNat 64 s + BitVec.ofNat 64 0) _
        rw [add_ofNat_zero]
        exact wire_bytes r hpre hF hs)
    rwa [add_ofNat_zero] at this
  obtain ⟨h1, h2⟩ := h m₁ hm' hF₁ hbytes hout
  simp only [PcOk] at hpc
  rw [Nat.add_assoc, hj] at hpc
  cases hc : c.eval (envS r m d s)
  · rw [hc] at hpc
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc
    subst hpc
    exact h2 hc
  · rw [hc] at hpc
    simp only [↓reduceIte] at hpc
    subst hpc
    exact h1 hc

end

end NativeRustcArm.SphincsVerifyProof.Parse
