module

public import NativeRustcVmArm.Sumcheck.Leaf.WholeLast
public import NativeRustcVmArm.Sumcheck.Leaf.WholeSetup

/-! Hash the selected leaf: absorb its whole rate blocks, then absorb and pad the last block. -/

namespace NativeRustcVmArm.Sumcheck.Leaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript
open NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings NativeVm.Model LeanVM.Semantics
open NativeRustcVm.Keccak Native.Keccak.Proof

public section

variable [Host] {c : Nat} {m : MachineData} {r : RowsW} {a : NativeRustcVm.Region} {q P : BitVec 64}

omit [Host] in
private theorem zeroLanes {d : MachineData} (h : LanesAt d.dmem m (fun _ ↦ 0)) :
    LanesAt d.dmem m (Keccak.lane (wordBlocks (word r (k m)) 0)) := by
  intro i hi
  simpa only [wordBlocks, lane_replicate hi] using h i hi

private theorem wholeLoop (hp : Placed code c) (h : Keccak256WordsLeafPre a q r m)
    (g : Input m a r P) (hkf : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {n : Nat} (hn : n < nBlocks r) {st : MachineState} (hpc : st.pc = Host.addrOf (c + b86Offset))
    (s : FullCtx m r P n st.data) (hL : LanesAt st.data.dmem m (Keccak.lane (wordBlocks (word r (k m)) n))) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m ∧ Keccak256WordsLeafPost r m s.data) st := by
  refine absorbWholeBlock hp h g hkf hn hpc s hL fun st' hp' s' hL' ↦ ?_
  refine advanceWhole hp h.1 g hp' s' hn hL' fun st'' hp'' s'' hL'' ↦ ?_
  by_cases hdone : n + 1 = nBlocks r
  · simp only [hdone, ↓reduceIte] at hp''
    rw [hdone] at s'' hL''
    exact restoreWhole hp h g hp'' s'' hL'' fun st''' hp''' hb ls hL''' ↦
      absorbLast hp h g hkf hp''' hb ls hL'''
  · simp only [hdone, ↓reduceIte] at hp''
    exact wholeLoop hp h g hkf (n := n + 1) (by omega) hp'' s'' hL''
termination_by nBlocks r - n
decreasing_by omega

/-- `keccak256_words` at the query-opening call site hashes the selected row's leaf. -/
theorem keccak256WordsLeaf_spec (hp : Placed code c)
    (hms : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hkf : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    (a : NativeRustcVm.Region) (q : BitVec 64) (r : RowsW) :
    Spec (Kraken.Labels.label! entryLabel) (Keccak256WordsLeafPre a q r) (Keccak256WordsLeafPost r) := by
  intro m h
  obtain ⟨P, g⟩ := input h
  refine entry hp h.1 hms fun st hpc hb args hL ↦ ?_
  refine dimensions hp h g hpc hb args hL ?_ ?_
  · intro st' hp' hb' ls hz hL'
    exact absorbLast hp h g hkf hp' hb' ls (hz.symm ▸ zeroLanes hL')
  · intro st' hp' hb' ws hn hL'
    exact setupWhole hp h g hp' hb' ws hL' fun st'' hp'' fs hL'' ↦
      wholeLoop hp h g hkf hn hp'' fs (zeroLanes hL'')

end
end NativeRustcVmArm.Sumcheck.Leaf
