module

public import X86.Pilot.PBitsMem

/-!
# A tail call of `Mem::put`

`tail_spec`: a walk's `out` leaf at a label runs that label's contract from the leaf's machine. `tailPut`: a function
entered at `m` whose memory changed only in its window (`Win m`, its stack below the return address) and which jumps
to `Mem::put` with RSP back at the entry and the callee-saved registers restored returns to `m`'s caller with `put`'s
model effect against `m` (`MemAt (cStk - 8)`: `put` runs in the entry's window).
-/

namespace X86.Pilot.AHx

open X86 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.PBits X86.Pilot.PutModel

@[expose] public section

/-- **A tail jump**: the label's contract, from the leaf's machine. -/
theorem tail_spec [XHostV] {l : Label} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : Spec (Labels.label l) P Q) {st : MachineState} (hpc : st.pc = Labels.label l) (hP : P st.data) :
    Eventually (stepX) (fun s => s.pc = retOf st.data ∧ rspOf s.data = rspOf st.data + 8#64 ∧ Q st.data s.data)
      st := by
  obtain ⟨d, pc⟩ := st
  dsimp only at hpc ⊢
  subst hpc
  exact h d hP

variable [AllocModel] [XHostV]

/-- **A tail call of `Mem::put`** with the `Mem` at `M`: see the module doc. -/
theorem tailPut (hput : PutSpec) {m : MachineData} {M : BitVec 64} (hM : MemAt (cStk - 8) m M) {st : MachineState}
    (hpc : st.pc = Labels.label putL) (hrsp : rspOf st.data = rspOf m) (hdi : reg st.data .rdi = M)
    (hsi : (reg st.data .rsi).toNat < 2 ^ 32) (hcs : ∀ r, calleeSaved r = true → reg st.data r = reg m r)
    (hdf : st.data.df = m.df) (hra : word st.data.dmem (rspOf m) = word m.dmem (rspOf m))
    (hf : SameOutside m.dmem st.data.dmem (Win m)) (hk : Kept m.dmem st.data.dmem)
    (hfit : putE (memOf m.dmem M) (reg st.data .rsi).toNat (reg st.data .rdx, reg st.data .rcx) ≠ none) :
    Eventually (stepX) (fun s => s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧
      (∀ mw, (memOf m.dmem M).put (reg st.data .rsi).toNat (reg st.data .rdx, reg st.data .rcx) = .ok mw →
        reg s.data .rax = 0 ∧ MemEff m.dmem s.data.dmem M (Win m) mw) ∧ Regs m s.data) st := by
  have he0 := hM.walk hM.refl hf (fun q h => by rw [winN_call]; exact h) hk
  rw [winN_call] at he0
  have hr0 : rspOf st.data = rspOf m - BitVec.ofNat 64 0 := by rw [hrsp]; simp
  have hP : PutPre st.data := ⟨by
      rw [hdi]
      exact (hM.sub (n' := cStk - 8) he0 hdf hr0 (by omega) (by decide)).toCall, hsi,
    by rw [hdi, he0.dec]; exact hfit⟩
  have hw : Win st.data = Win m := by funext q; unfold Win W; rw [hrsp]
  refine (tail_spec hput hpc hP).mono fun s ⟨h1, h2, h3⟩ => ⟨?_, by rw [h2, hrsp], fun mw h => ?_,
    fun r hr => (h3.2.1 r hr).trans (hcs r hr), h3.2.2.trans hdf⟩
  · rw [h1]
    show Int64.ofBitVec (word st.data.dmem (rspOf st.data)) = Int64.ofBitVec (word m.dmem (rspOf m))
    rw [hrsp, hra]
  · obtain ⟨hax, he1⟩ := h3.1 mw (by rw [hdi, he0.dec]; exact h)
    rw [hdi, hw] at he1
    exact ⟨hax, memEff_trans (Y := Win m) he0 he1 fun _ h => h⟩

end

end X86.Pilot.AHx
