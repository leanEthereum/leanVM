module

public import NativeRustcVmArm.Whir.SampleQueries.Exit
public import NativeRustcVmArm.Whir.Block

/-! Return paths and updates to the outer iteration counters. -/

namespace NativeRustcVmArm.Whir.SampleQueries

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVm.Transcript
open NativeRustcVm NativeRustcVm.Whir NativeVm.Model NativeRustcVmArm.Vm.SampleQueries

public section

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {m : MachineData} {k : Nat}

theorem success (hp : Placed code k) (h : SampleQueriesPre a s0 m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b15Offset)) (hf : SFr m st.data)
    {qs : List UInt64} {s : TState}
    (hm : auxP (dep m) (cnt m) (cnt m) s0 = (qs.toArray, s))
    (hb : BufWordsAt st.data.dmem (oA m) queryCap qs) (ht : TStateAt st.data.dmem (tA m) a s) :
    Eventually (step1 Host.exe) (Goal a s0 m) st := by
  refine hf.regsBlock (b15_in_code.trans hp.1 (by simp [b15])) run_b15 hpc rfl rfl rfl
    fun st' hf' hd hr hpc' ↦ ?_
  have en : k + b15Offset + b15.length = k + b16Offset := by rw [Nat.add_assoc, b15_next]
  change st'.pc = Host.addrOf (k + b15Offset + b15.length) at hpc'
  exact finish hp h (en ▸ hpc') hf' (reg_of hr (r := .X0) rfl rfl) hm (hd.symm ▸ hb) (hd.symm ▸ ht)

/-- Increment the challenge counter and subtract the number of windows written this turn. -/
theorem advance (hp : Placed code k) (h : SampleQueriesPre a s0 m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b5Offset)) {j r n : Nat} {s : TState} {qs : List UInt64}
    (ha : Advance a s0 m j r n s qs st.data) {R : MachineState → Prop}
    (hend : ∀ u, Goal a s0 m u → R u)
    (cont : ∀ st', st'.pc = Host.addrOf (k + b6Offset) → Outer a s0 m (j + 1) (r - n) s qs st'.data →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine ha.fr.regsBlock (b5_in_code.trans hp.1 (by simp [b5])) run_b5 hpc rfl rfl rfl
    fun u hf hd hm hpc' ↦ ?_
  have jc := ha.jlt
  have hc := cnt_le h
  have ha25 : (st.data.regs.X25 + (1 : UInt64)).toNat = j + 1 := by
    rw [word_toNat_add (by rw [ha.iterations]; change j + 1 < 2 ^ 64; have : queryCap = 226 := rfl; omega),
      ha.iterations]
    rfl
  have a25 : u.data.regs.X25 = st.data.regs.X25 + 1 := reg_of hm (r := .X25) rfl (by
    sym_simp
    change (st.data.regs.X25.toBitVec + 1#64) = (st.data.regs.X25 + 1).toBitVec
    rw [UInt64.toBitVec_add]; rfl)
  have a27 : u.data.regs.X27 = st.data.regs.X27 - st.data.regs.X22 := reg_of hm (r := .X27) rfl (by
    sym_simp
    change (st.data.regs.X27.toBitVec - st.data.regs.X22.toBitVec) =
      (st.data.regs.X27 - st.data.regs.X22).toBitVec
    rw [UInt64.toBitVec_sub])
  have hn : u.data.regs.X27.toNat = r - n := by
    rw [a27, word_toNat_sub (by rw [ha.remaining, ha.chunkCount]; exact ha.nr), ha.remaining, ha.chunkCount]
  have e5 : k + b5Offset + b5.length = k + b6Offset := by rw [Nat.add_assoc, b5_next]
  simp only [PcOk] at hpc'
  sym_simp at hpc'
  change u.pc = (if (((st.data.regs.X25 + 1).toBitVec == st.data.regs.X20.toBitVec) = true) then
    Kraken.Labels.label! ".LSampleQueries_12" else Host.addrOf (k + b5Offset + b5.length)) at hpc'
  rw [bv_beq_toNat, UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, ha25, ha.regs.count] at hpc'
  by_cases hj : j + 1 = cnt m
  · have hp' : u.pc = Host.addrOf (k + b15Offset) := by
      simpa [show j + 1 = m.regs.X2.toNat from hj, hp.label (j := b15Offset) label_12_at] using hpc'
    have hpref := ha.model
    rw [hj] at hpref
    exact Eventually.mono (success hp h hp' hf hpref.doneFuel (hd.symm ▸ ha.buf) (hd.symm ▸ ha.ts)) hend
  · have hp' : u.pc = Host.addrOf (k + b6Offset) := by
      simpa [show j + 1 ≠ m.regs.X2.toNat from hj, e5] using hpc'
    have same {r : XReg} (hr : (after b5 regsS).reg r = some (.reg r)) :
        u.data.regs.getXReg r = st.data.regs.getXReg r := reg_of hm hr rfl
    exact cont _ hp' ⟨hf, ha.regs.move (same (r := .X19) rfl) (same (r := .X20) rfl)
      (same (r := .X21) rfl) (same (r := .X24) rfl),
      (same (r := .X23) rfl).trans ha.transcript, a25 ▸ ha25,
      (congrArg UInt64.toNat (same (r := .X26) rfl)).trans ha.cap, hn,
      (congrArg UInt64.toNat (same (r := .X29) rfl)).trans ha.count, hd.symm ▸ ha.spill,
      by omega, ha.len, hd.symm ▸ ha.ts, hd.symm ▸ ha.buf, ha.model⟩

end

end NativeRustcVmArm.Whir.SampleQueries
