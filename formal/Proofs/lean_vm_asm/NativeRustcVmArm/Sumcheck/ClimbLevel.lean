module

public import NativeRustcVmArm.Sumcheck.ClimbLevel.Tail

/-!
# `TState::climb_level` on AArch64

**`climbLevel_spec`**: X0 becomes `climbLevel ns`'s tag; on `Some`, the parents at X3 and their
count in X1, the `TState` at X0 its state; given `back_digest`'s and `hash_pair`'s contracts.
`b0` saves X29, X30, X28 to X19 and tests `n`: `0` returns `1` with no parent (`b15` to `b17`).
Otherwise `b1` keeps the `TState`, the nodes and `n` in X23, X22, X21 and starts the loop (`Inv` at
node `0`, measure `n - i`): a node to `Ready` (`head_spec`), then its parent written (`tail_spec`),
to the next head or the end.
-/

namespace NativeRustcVmArm.Sumcheck.ClimbLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateClimbLevel
open NativeRustcVmArm.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.Transcript.ClimbLevel

public section

variable [Host] {k : Nat}

/-- **`TState::climb_level` meets its contract.** -/
theorem climbLevel_spec (hp : Placed code k)
    (hbd : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TStateBackDigest.entryLabel)
      (BackDigestPre a s) (BackDigestPost a s))
    (hhp : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.HashPair.entryLabel) HashPairPre HashPairPost)
    (a : NativeRustcVm.Region) (s : TState) (ns : List NodeW) :
    Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TStateClimbLevel.entryLabel) (ClimbLevelPre a s ns)
      (ClimbLevelPost a s ns) := by
  intro m0 hpre
  have hst := hpre.1
  have g := geo hst
  have A := areas hpre
  have hts := hpre.2.2.1
  have hlen : ns.length = m0.regs.X2.toNat := hpre.2.2.2.2.1
  have hcap : ns.length ≤ queryCap := hpre.2.2.2.2.2.1
  unfold queryCap at hcap
  have hwf0 : (frameEnv m0 m0 208 []).WF :=
    Env.wf_of ⟨⟨frame_mapped (F := 208) hst (by decide), g.fnw⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hm0 : Match (frameEnv m0 m0 208 []) entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by decide) (by decide), trivial⟩
      frameBase_add.symm trivial trivial trivial trivial
  unfold NativeRustcVmArm.Vm.TStateClimbLevel.entryLabel
  rw [hp.label (j := NativeRustcVmArm.Vm.TStateClimbLevel.entryOffset)
    NativeRustcVmArm.Vm.TStateClimbLevel.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf0 hm0 fun st1 hm1 hpc1 => ?_
  obtain ⟨hpro, hws1⟩ := after_eq run_b0 ▸ ok_b0
  have hf1 : Frame m0 208 slots st1.data := Frame.of_prologue hwf0 hm1 hpro slots_le
  have hs1 : NativeRustcVm.SameOutside m0.dmem st1.data.dmem (NativeRustcVm.InRange (fb m0) 208) :=
    sameOutside_region hwf0 hm1 rfl hws1
  have hframe : ∀ {d : MachineData},
      NativeRustcVm.SameOutside m0.dmem d.dmem (NativeRustcVm.InRange (fb m0) 208) →
      Kept m0.dmem d.dmem → TStateAt d.dmem m0.regs.X0.toBitVec a s :=
    fun hs hk ↦ hts.frame hk (fun q hq ↦ A.t_frame g hq) hs
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs] at hpc1
  by_cases hn0 : ns = []
  · -- `n = 0`: `1`, no parent.
    subst hn0
    have hx2 : (m0.regs.getXReg .X2).toBitVec = BitVec.ofNat 64 0 := by
      show m0.regs.X2.toBitVec = _
      apply BitVec.eq_of_toNat_eq
      rw [UInt64.toNat_toBitVec, ← hlen]; rfl
    rw [hx2] at hpc1
    simp only [beq_self_eq_true, ↓reduceIte] at hpc1
    have hwf := wf0 hst hf1
    refine exec_at (infix_of b15_in_code (by simp [b15]) hp) run_b15 hwf
      (hpc1.trans (hp.label (j := b15Offset) label_11_at)) (match_frS hst hf1)
      fun st2 hm2 hpc2 => ?_
    simp only [PcOk] at hpc2
    refine exec_at (infix_of b16_in_code (by simp [b16]) hp) run_b16z hwf
      (hpc2.trans (by rw [Nat.add_assoc, b15_next])) hm2 fun st3 hm3 hpc3 => ?_
    simp only [PcOk] at hpc3
    refine Eventually.mono (finish hp hst hf1 run_b17z end_z
      (hpc3.trans (by rw [Nat.add_assoc, b16_next])) hm3)
      fun st' ⟨hpc', hx0', hx1', hd', hsv'⟩ ↦ ⟨hpc', ?_, ?_, ?_, ?_, hsv'⟩
    · rw [run_nil]; exact UInt64.toBitVec_inj.mp hx0'
    · intro ps s' h
      rw [run_nil] at h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨by rw [← UInt64.toNat_toBitVec, hx1']; rfl, fun i hi ↦ absurd hi (by simp)⟩
    · intro u s' h
      rw [run_nil] at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [hd']; exact hframe hs1 hf1.kept
    · intro q hq; rw [hd']; exact hs1 q fun h ↦ hq (g.frame_out h)
  have hpos : 0 < ns.length := List.length_pos_iff.mpr hn0
  have hx2 : ((m0.regs.getXReg .X2).toBitVec == BitVec.ofNat 64 0) = false := by
    rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]
    intro h
    have h' : m0.regs.X2.toNat = 0 := by
      rw [← UInt64.toNat_toBitVec]
      exact (congrArg BitVec.toNat h).trans (by simp)
    omega
  rw [hx2] at hpc1
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc1
  -- `b1`: the loop's registers.
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 hwf0
    (hpc1.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b0_next)) hm1 fun st2 hm2 hpc2 => ?_
  obtain ⟨hpro2, hws2, hx21, hx22, hx23, hx20, hx19, hx24, hx25, hx26⟩ := after_eq run_b1 ▸ ok_b1
  have hf2 : Frame m0 208 slots st2.data := Frame.of_prologue hwf0 hm2 hpro2 slots_le
  have hs2 : NativeRustcVm.SameOutside m0.dmem st2.data.dmem (NativeRustcVm.InRange (fb m0) 208) :=
    sameOutside_region hwf0 hm2 rfl hws2
  have hI : Inv m0 a s ns 0 [] s st2.data := by
    refine ⟨⟨hf2, UInt64.toBitVec_inj.mp (hm2.regs .X21 _ hx21),
      UInt64.toBitVec_inj.mp (hm2.regs .X22 _ hx22), UInt64.toBitVec_inj.mp (hm2.regs .X23 _ hx23),
      (hm2.regs .X24 _ hx24).trans (ptr0 (o := 40) (n := 40) rfl),
      UInt64.toBitVec_inj.mp (hm2.regs .X26 _ hx26), Nat.zero_le _,
      fun i hi ↦ absurd hi (by simp), hframe hs2 hf2.kept,
      fun q hq ↦ hs2 q fun h ↦ hq (g.frame_out h), hm2.regs .X19 _ hx19, ?_⟩,
      hm2.regs .X20 _ hx20, hpos, le_refl _, ?_⟩
    · rw [show st2.data.regs.X25.toBitVec = _ from hm2.regs .X25 _ hx25]
      simp only [Sym.eval, add64, List.length_nil, Nat.mul_zero, Nat.zero_add, off]
      rfl
    · rw [List.drop_zero]; simp [prefixed]
  simp only [PcOk] at hpc2
  refine loop (I := fun n st ↦ ∃ i ps s', n = ns.length - i ∧
      st.pc = Host.addrOf (k + b5Offset) ∧ Inv m0 a s ns i ps s' st.data)
    (fun n st ⟨i, ps, s', hn, hpc, hI⟩ ↦ ?_)
    ⟨0, [], s, rfl, hpc2.trans (hp.label (j := b5Offset) label_4_at), hI⟩
  refine eventually_trans _ _ _ _ (head_spec hp hbd hpre hpc hI) fun st' h ↦ ?_
  rcases h with h | h
  · exact .done _ (Or.inl h)
  refine Eventually.mono (tail_spec hp hhp hpre h) fun st'' h' ↦ ?_
  rcases h' with h' | ⟨j, ps', s'', hij, hpc', hI'⟩
  · exact Or.inl h'
  · exact Or.inr ⟨ns.length - j, by have := hI'.lt; omega, j, ps', s'', rfl, hpc', hI'⟩

end

end NativeRustcVmArm.Sumcheck.ClimbLevel
