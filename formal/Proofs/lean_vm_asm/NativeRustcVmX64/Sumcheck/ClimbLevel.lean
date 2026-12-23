module

public import NativeRustcVmX64.Sumcheck.ClimbLevel.Tail

/-!
# `TState::climb_level` on x86-64

**`climbLevel_spec`**: RAX becomes `climbLevel ns`'s tag; on `Some`, the parents at RCX and their
count in RDX, the `TState` at RDI its state; given `back_digest`'s and `hash_pair`'s contracts.
`b0` pushes RBP to RBX, saves the `TState`'s address, sets EAX = `1` and tests `n`: `0` returns
`1` with no parent (`b17`, `b18`). Otherwise `b1` saves `n` and the nodes and starts the loop
(`Inv` at node `0`, measure `n - i`): a node to `Ready` (`head_spec`), then its parent written
(`tail_spec`), to the next head or the end.
-/

namespace NativeRustcVmX64.Sumcheck.ClimbLevel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateClimbLevel
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.Transcript.ClimbLevel

public section

variable [Host] {k : Nat}

/-- **`TState::climb_level` meets its contract.** -/
theorem climbLevel_spec (hp : Placed code k)
    (hbd : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateBackDigest.entryLabel)
      (BackDigestPre a s) (BackDigestPost a s))
    (hhp : Spec (Labels.label NativeRustcVmX64.Vm.HashPair.entryLabel) HashPairPre HashPairPost)
    (a : NativeRustcVm.Region) (s : TState) (ns : List NodeW) :
    Spec (Labels.label NativeRustcVmX64.Vm.TStateClimbLevel.entryLabel) (ClimbLevelPre a s ns)
      (ClimbLevelPost a s ns) := by
  intro m0 hpre
  have hst := hpre.1
  have g := geo hst
  have A := areas hpre
  have hts := hpre.2.2.1
  have hlen : ns.length = (reg m0 .rdx).toNat := hpre.2.2.2.2.1
  have hcap : ns.length ≤ queryCap := hpre.2.2.2.2.2.1
  unfold queryCap at hcap
  have hwf0 := frame_wf (m0 := m0) (d := m0) (F := 192) (rest := []) (vars := fun _ ↦ 0) (ret := 0)
    ⟨frame_mapped hst (by native_decide), frame_noWrap hst (by native_decide)⟩ (by simp)
    (List.pairwise_singleton _ _)
  have hm0 : Match (frameEnv m0 m0 192 [] (fun _ ↦ 0) 0) entryS m0 :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial trivial
  unfold NativeRustcVmX64.Vm.TStateClimbLevel.entryLabel
  rw [hp.label NativeRustcVmX64.Vm.TStateClimbLevel.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hwf0 nofun hm0
    fun st1 hm1 hpc1 => ?_
  obtain ⟨hpro, hws1, hrax1⟩ := ok_b0
  simp only [PcOk] at hpc1
  have hframe : ∀ {d : MachineData},
      NativeRustcVm.SameOutside m0.dmem d.dmem (NativeRustcVm.InRange (fb m0) 192) →
      Kept m0.dmem d.dmem → TStateAt d.dmem (reg m0 .rdi) a s :=
    fun hs hk ↦ hts.frame hk (fun q hq ↦ A.t_frame g (inRange_mono hq (by omega))) hs
  split at hpc1
  · -- `n = 0`: `1`, no parent.
    rename_i hc
    have hn0 : ns = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [hlen]
      simp only [c0, SBool.eval, CmpOp.apply, Sym.eval, low_W64, BinOp.apply, ext_W64,
        Env.ofMachine_regs, BitVec.and_self, beq_iff_eq] at hc
      show (m0.regs.get64 .rdx).toNat = 0
      rw [hc]; rfl
    subst hn0
    have hf1 : Frame m0 192 slots 8 st1.data :=
      Frame.of_prologue Frame.entry hwf0 hm1 hpro slots_le (by native_decide)
    have hs1 : NativeRustcVm.SameOutside m0.dmem st1.data.dmem (NativeRustcVm.InRange (fb m0) 192) :=
      sameOutside_low hwf0 hm1 (r := 0) rfl (by native_decide) hws1
    have hrax : reg st1.data .rax = 1#64 := hm1.regs .rax _ hrax1
    refine exec_at (infix_of b17_in_code (by simp [b17]) hp) exit_b17 (wf0 hst hf1 0) nofun
      (hpc1.trans (hp.label label_1_at)) (match_frS hf1 0) fun st2 hm2 hpc2 => ?_
    simp only [PcOk] at hpc2
    refine Eventually.mono (finish hp hst hf1 exit_b18z end_z
      (hpc2.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b17_next))
      hm2) fun st' ⟨hpc', hrsp', hrax', hrdx', hd', hsv'⟩ ↦ ⟨hpc', hrsp', ?_, ?_, ?_, ?_, hsv'⟩
    · rw [hrax', run_nil]; exact hrax
    · intro ps s' h
      rw [run_nil] at h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨by rw [hrdx']; rfl, fun i hi ↦ absurd hi (by simp)⟩
    · intro u s' h
      rw [run_nil] at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [hd']; exact hframe hs1 hf1.kept
    · intro q hq; rw [hd']; exact hs1 q fun h ↦ hq (g.frame_out h)
  rename_i hc
  have hn0 : 0 < ns.length := by
    rcases Nat.eq_zero_or_pos ns.length with h | h
    · exfalso; apply hc
      simp only [c0, SBool.eval, CmpOp.apply, Sym.eval, low_W64, BinOp.apply, ext_W64,
        Env.ofMachine_regs, BitVec.and_self, beq_iff_eq]
      apply BitVec.eq_of_toNat_eq
      show (m0.regs.get64 .rdx).toNat = _
      rw [← show ns.length = (m0.regs.get64 .rdx).toNat from hlen, h]; rfl
    · exact h
  -- `b1`: `n` and the nodes saved, the loop's registers.
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 hwf0 nofun
    (hpc1.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b0_next)) hm1
    fun st2 hm2 hpc2 => ?_
  obtain ⟨hpro2, hws2, hwt, hwn, hwv, hr14, hr15, hr13, hkeep⟩ := ok_b1
  have hf2 : Frame m0 192 slots 8 st2.data :=
    Frame.of_prologue Frame.entry hwf0 hm2 hpro2 slots_le (by native_decide)
  have hs2 : NativeRustcVm.SameOutside m0.dmem st2.data.dmem (NativeRustcVm.InRange (fb m0) 192) :=
    sameOutside_low hwf0 hm2 (r := 0) rfl (by native_decide) hws2
  have hI : Inv m0 a s ns 0 [] s st2.data := by
    refine ⟨⟨hf2, wordAt_written hm2 rfl (by omega) hwt rfl,
      wordAt_written hm2 rfl (by omega) hwn rfl, wordAt_written hm2 rfl (by omega) hwv rfl,
      Nat.zero_le _, fun i hi ↦ absurd hi (by simp), hframe hs2 hf2.kept,
      fun q hq ↦ hs2 q fun h ↦ hq (g.frame_out h), hm2.regs .r13 _ hr13, ?_⟩,
      hm2.regs .rsi _ (hkeep .rsi (by simp)), hm2.regs .rdx _ (hkeep .rdx (by simp)),
      hm2.regs .r15 _ hr15, hn0, le_refl _, ?_⟩
    · rw [show reg st2.data .r14 = _ from hm2.regs .r14 _ hr14]
      simp only [Sym.eval, Env.ofMachine_regs, add64]
      rw [List.length_nil, Nat.mul_zero, Nat.zero_add, off, BitVec.add_comm]
    · rw [List.drop_zero]; simp [prefixed]
  simp only [PcOk] at hpc2
  refine loop (I := fun n st ↦ ∃ i ps s', n = ns.length - i ∧
      st.pc = Host.addrOf (k + b2Offset) ∧ Inv m0 a s ns i ps s' st.data)
    (fun n st ⟨i, ps, s', hn, hpc, hI⟩ ↦ ?_)
    ⟨0, [], s, rfl, hpc2.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b1_next), hI⟩
  have hi := hI.lt
  refine eventually_trans _ _ _ _ (head_spec hp hbd hpre hpc hI) fun st' h ↦ ?_
  rcases h with h | h
  · exact .done _ (Or.inl h)
  refine Eventually.mono (tail_spec hp hhp hpre h) fun st'' h' ↦ ?_
  rcases h' with h' | ⟨j, ps', s'', hij, hpc', hI'⟩
  · exact Or.inl h'
  · exact Or.inr ⟨ns.length - j, by have := hI'.lt; omega, j, ps', s'', rfl, hpc', hI'⟩

end

end NativeRustcVmX64.Sumcheck.ClimbLevel
