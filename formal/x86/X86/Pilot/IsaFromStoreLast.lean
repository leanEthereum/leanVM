module

public import X86.Pilot.IsaFromStore

/-!
# `Program::from`: the last store of an instruction

From the store loop's head at column 14: the last slot stored, then the next instruction's head, or after the last
instruction the call `malloc(9)` (`AtM`).
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Code.F.From_3aa22174

@[expose] public section

section
variable [XHostV]

/-- **The model's next instruction**: all thirteen slots of `pc` stored is instruction `pc + 1` begun. -/
theorem curF_next (m : MachineData) {pc i : Nat} (hi : i < 16 * nOf m) : curF m pc 13 i = curF m (pc + 1) 0 i := by
  have hn : 0 < nOf m := by omega
  have hd : i / nOf m < 16 := (Nat.div_lt_iff_lt_mul hn).mpr hi
  unfold curF
  have key : (i % nOf m < pc ∨ i % nOf m = pc ∧ i / nOf m < 3 + 13) ↔ i % nOf m < pc + 1 := by omega
  by_cases hA : i % nOf m < pc + 1
  · have hL := key.mpr hA
    have hR : i % nOf m < pc + 1 ∨ i % nOf m = pc + 1 ∧ i / nOf m < 3 + 0 := .inl hA
    simp only [hL, hR, ↓reduceIte]
  · have hL : ¬(i % nOf m < pc ∨ i % nOf m = pc ∧ i / nOf m < 3 + 13) := fun h => hA (key.mp h)
    simp only [hL, ↓reduceIte]
    by_cases hB : i % nOf m = pc + 1 ∧ i / nOf m < 3 + 0
    · have hR : i % nOf m < pc + 1 ∨ i % nOf m = pc + 1 ∧ i / nOf m < 3 + 0 := .inr hB
      simp only [hR, ↓reduceIte]
      unfold stv
      have hS : ¬(3 ≤ i / nOf m ∧ i / nOf m < 16) := by omega
      simp only [hS, ↓reduceIte]
    · have hR : ¬(i % nOf m < pc + 1 ∨ i % nOf m = pc + 1 ∧ i / nOf m < 3 + 0) := by omega
      simp only [hR, ↓reduceIte]

end

section
variable [AllocModel] [XHostV]

/-- **At the call `malloc(9)`**, `stacked` complete. -/
structure AtM (k : Nat) (m : MachineData) (P : BitVec 64) (st : MachineState) : Prop where
  ip : st.pc = Labels.label "malloc"
  ret : retOf st.data = Host.addrOf (k + 203)
  rsp : rspOf st.data = B G m + BitVec.ofNat 64 8
  rdi : reg st.data .rdi = BitVec.ofNat 64 9
  rbx : reg st.data .rbx = BitVec.ofNat 64 9
  r14 : reg st.data .r14 = P
  r15 : reg st.data .r15 = BitVec.ofNat 64 (16 * nOf m)
  mid : M1 m P (curF m (nOf m) 0) st.data

/-- Instructions' addresses are distinct up to the end. -/
theorem opA_inj {m : MachineData} (hpre : Pre m) {a b : Nat} (ha : a ≤ nOf m) (hb : b ≤ nOf m)
    (h : opA m a = opA m b) : a = b := by
  have hn := hpre.nLe
  have h2 : BitVec.ofNat 64 (40 * a) = BitVec.ofNat 64 (40 * b) := by
    have := congrArg (fun x => x - progP m) h
    simpa only [opA, BitVec.add_comm (progP m), BitVec.add_sub_cancel] using this
  have h3 := congrArg BitVec.toNat h2
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [ha, hn]),
    Nat.mod_eq_of_lt (by omega_only [hb, hn])] at h3
  omega_only [h3]

end

end

end X86.Pilot.IsaFrom
