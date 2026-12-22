module

public import NativeRustcVmArm.Whir.MathFrame
public import NativeRustcVmArm.Whir.FoldRounds.Exec

/-!
# Entering the plain fold sumcheck

Both resize guards succeed when the old and new alpha lengths fit in the state. The resulting
symbolic state describes the copied claim, resized buffer, and call arguments.
-/

namespace NativeRustcVmArm.Whir.FoldRounds

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.FoldRounds
open NativeVm.Model NativeRustcVm.Whir NativeRustcVm.Transcript
open NativeRustcVm (Region WordAt)

@[expose] public section

abbrev frameBase (m : MachineData) : BitVec 64 := stackBelow m 96

abbrev entryEnv (m : MachineData) : Env :=
  Env.ofMachine m [(frameBase m, 96), (m.regs.X2.toBitVec, stateBytes)]

/-- Immediately before control transfers to the sumcheck. -/
def callS : SState := after b3 (after b1 (after b0 entryS))

end

public section

variable [Host] {k : Nat} {m : MachineData} {a : Region} {s : TState} {w : WhirStateW}

/-- Both symbolic regions are mapped and apart. -/
theorem entryWf (pre : FoldRoundsPre a s w m) : (entryEnv m).WF := by
  obtain ⟨hStack, -, -, -, -⟩ := pre.1
  obtain ⟨hmap, hnw, -⟩ := frame_ok hStack (show 96 ≤ foldRoundsStack by unfold foldRoundsStack; omega)
  obtain ⟨hm, hn, -, -, hd, -⟩ := pre.2.2.2.2.1
  refine Env.wf_of ⟨⟨hmap, hnw⟩, ⟨hm, hn⟩, trivial⟩ ?_
  refine List.Pairwise.cons ?_ (List.pairwise_singleton _ _)
  intro r hr
  rw [List.mem_singleton] at hr
  subst r
  exact (apart_frame hd (show 96 ≤ foldRoundsStack by unfold foldRoundsStack; omega) hStack.2.1).symm

private theorem entryMatch (pre : FoldRoundsPre a s w m) : Match (entryEnv m) entryS m := by
  have hStack := pre.1.1
  refine match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hStack (show 96 ≤ foldRoundsStack by
    unfold foldRoundsStack; omega) rfl, rfl, by simp, trivial⟩ ?_ ?_ trivial trivial trivial
  · change m.regs.SP.toBitVec = (m.regs.SP.toBitVec - 96#64) + 96#64
    rw [BitVec.sub_add_cancel]
  · refine ⟨?_, trivial⟩
    change m.regs.X2.toBitVec = m.regs.X2.toBitVec + 0#64
    rw [BitVec.add_zero]

private theorem alphaCount (pre : FoldRoundsPre a s w m) :
    (entryEnv m).load 1 24 8 = w.alphas.size.toUInt64.toBitVec := by
  refine load_word (env := entryEnv m) (r := 1) (off := 24) ?_
  exact pre.2.2.1.alphas.2.1

/-- The guarded resize reaches the actual call instruction. -/
theorem enter (hp : Placed code k) (pre : FoldRoundsPre a s w m) :
    Eventually (step1 Host.exe) (fun st ↦ Match (entryEnv m) callS st.data ∧
      PcOk (entryEnv m) (.call NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain.entryLabel)
        (Host.addrOf (k + b3Offset + b3.length)) st) ⟨m, Kraken.Labels.label! entryLabel⟩ := by
  rw [hp.label (j := entryOffset) entry_at]
  have hwf := entryWf pre
  have ha := alphaCount pre
  have hn := pre.2.2.2.1
  have hle : w.alphas.size + m.regs.X1.toNat ≤ 30 := hn
  have haNat : ((entryEnv m).load 1 24 8).toNat = w.alphas.size := by
    rw [ha, UInt64.toNat_toBitVec, natCast_toUInt64_toNat (by omega)]
  have hsum : ((entryEnv m).load 1 24 8 + m.regs.X1.toBitVec).toNat =
      w.alphas.size + m.regs.X1.toNat := by
    rw [BitVec.toNat_add, haNat, UInt64.toNat_toBitVec, Nat.mod_eq_of_lt (by omega)]
  have inf : ∀ {ds : List Directive} {i : Nat}, ds.IsInfixAt code i → ds ≠ [] →
      ds.IsInfixAt Host.prog (k + i) := fun h hn ↦ h.trans hp.1 hn
  refine exec_then (inf b0_in_code (by simp [b0])) run_b0 hwf (entryMatch pre) fun st0 hm0 hc0 ↦ ?_
  have e0 : k + entryOffset + b0.length = k + b1Offset := by
    change k + b0Offset + b0.length = k + b1Offset
    rw [Nat.add_assoc, b0_next]
  have hc0' : st0.pc = Host.addrOf (k + b1Offset) := by
    let up := (entryEnv m).load 1 24 8 + m.regs.X1.toBitVec
    simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, ext_W64, low_W64,
      Env.ofMachine_regs] at hc0
    change st0.pc = (if (!up.ult 30#64 && !(up == 30#64)) = true then
      Kraken.Labels.label! ".LFoldRounds_2" else _) at hc0
    simp only [bv_ult_toNat, bv_beq_toNat, show up.toNat = _ from hsum,
      show (30#64 : BitVec 64).toNat = 30 from rfl, e0] at hc0
    by_cases hlt : w.alphas.size + m.regs.X1.toNat < 30
    · simpa [hlt] using hc0
    · simpa [show w.alphas.size + m.regs.X1.toNat = 30 by omega] using hc0
  refine exec_at (inf b1_in_code (by simp [b1])) (exec_after run_b0 run_b1) hwf hc0' hm0
    fun st1 hm1 hc1 ↦ ?_
  have hc1' : st1.pc = Host.addrOf (k + b3Offset) := by
    let old := (entryEnv m).load 1 24 8
    let up := old + m.regs.X1.toBitVec
    simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, ext_W64, low_W64,
      Env.ofMachine_regs] at hc1
    change st1.pc = (if !(up.ult old) = true then Kraken.Labels.label! ".LFoldRounds_3" else _) at hc1
    rw [bv_ult_toNat, show up.toNat = _ from hsum, show old.toNat = _ from haNat] at hc1
    simpa [show ¬w.alphas.size + m.regs.X1.toNat < w.alphas.size by omega,
      hp.label (j := b3Offset) label_3_at] using hc1
  refine exec_at (inf b3_in_code (by simp [b3])) (exec_after run_b1 run_b3) hwf hc1' hm1
    fun st3 hm3 hc3 ↦ .done _ ⟨?_, hc3⟩
  rwa [callS, after_eq run_b3]

end

end NativeRustcVmArm.Whir.FoldRounds
