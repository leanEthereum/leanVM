module

public import X86.Pilot.NC7Steps8
public import X86.Pilot.NC7Facts1

/-!
# `New_call_7`: the committed inputs' lane and block heads

111 (`K111`) to the block head 121 (`K121`, block 0), 121 to the first row turn 137 (`K137`, row 0); a row turn's
end (`turn_next`): the row stored, to the next turn or to 145 (`K145`).
-/

namespace X86.Pilot.NC7Steps9

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4
  X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Facts1

@[expose] public section

variable [XHostV] [AllocModel]

/-- **A row turn's end**: row `i` stored, RAX, RCX, RDX advanced, the lane's registers kept; to the next turn or,
after 64, to 145. -/
theorem turn_next {k : Nat} {m : MachineData} (hpre : Pre m) {g : Nat} {sP uP : BitVec 64} {l w i : Nat}
    {st : MachineState} (hK : K137 k m g sP uP l w i st) {st1 : MachineState}
    (hpc : st1.pc = Host.addrOf (k + 145) ∧ i + 1 = 64 ∨ st1.pc = Host.addrOf (k + 137) ∧ i + 1 < 64)
    (hsp : rspOf st1.data = rspOf st.data) (hdf : st1.data.df = st.data.df)
    (hf : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 (184 + 8 * i)) 8))
    (hk : Kept st.data.dmem st1.data.dmem)
    (hv : word st1.data.dmem (G m + BitVec.ofNat 64 (184 + 8 * i)) = inpOf m (512 * g + 64 * w + i) l)
    (hax : reg st1.data .rax = reg st.data .rax + 1#64) (hcx : reg st1.data .rcx = reg st.data .rcx + 1#64)
    (hdx : reg st1.data .rdx = 8#64 + reg st.data .rdx)
    (hkp : ∀ q ∈ [Reg64.r9, .rbp, .rbx, .r15, .r13, .rdi, .r12, .r14], reg st1.data q = reg st.data q) :
    K137 k m g sP uP l w (i + 1) st1 ∨ K145 k m g sP uP l w st1 := by
  have hi := hK.i64
  have hcf : CallFrame m (G m) (wsB m g sP uP) st1.data :=
    hK.tf.cf.keep hf (ws_off hpre (wsB_off m g sP uP) (by omega) (by omega) (by decide)) hdf hk
  have htf := TF.step hpre hK.tf hcf (hsp.trans hK.tf.rsp) hf (fun q h => .inl (fr_in0 hpre h (by omega))) hk
    (notIn_fr2 hpre (by omega) (by omega) (by decide))
  have hkl : KL m g sP l st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, (hkp .r12 (by simp)).trans hK.kl.r12, (hkp .r14 (by simp)).trans hK.kl.r14⟩
    · rw [fw_keep hpre hf (by omega) (by omega) (by decide)]
      exact hK.kl.w24
    · rw [fw_keep hpre hf (by omega) (by omega) (by decide)]
      exact hK.kl.w64
    · rw [fw_keep hpre hf (by omega) (by omega) (by decide)]
      exact hK.kl.w80
    · rw [fw_keep hpre hf (by omega) (by omega) (by decide)]
      exact hK.kl.w88
    · rw [fw_keep hpre hf (by omega) (by omega) (by decide)]
      exact hK.kl.w96
  have hst := Loaded.keep hpre hK.tf.sB hK.st0 hf fun q h => fr_in0 hpre h (by omega)
  have hrw := RowsAt.step hpre hi hK.rows hf hv
  rcases hpc with ⟨hpc, h64⟩ | ⟨hpc, h64⟩
  · refine .inr ⟨hpc, htf, hK.com, hK.l25, hK.w8, hkl, (hkp .r9 (by simp)).trans hK.r9,
      (hkp .rbp (by simp)).trans hK.rbp, (hkp .rbx (by simp)).trans hK.rbx, (hkp .r15 (by simp)).trans hK.r15,
      (hkp .r13 (by simp)).trans hK.r13, h64 ▸ hrw, hst⟩
  · refine .inl ⟨hpc, htf, hK.com, hK.l25, hK.w8, h64, hkl, (hkp .r9 (by simp)).trans hK.r9,
      (hkp .rbp (by simp)).trans hK.rbp, (hkp .rbx (by simp)).trans hK.rbx, (hkp .r15 (by simp)).trans hK.r15,
      (hkp .r13 (by simp)).trans hK.r13, (hkp .rdi (by simp)).trans hK.rdi, ?_, ?_, ?_, hrw, hst⟩
    · rw [hdx, hK.rdx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · rw [hax, hK.rax]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · rw [hcx, hK.rcx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega

end

end X86.Pilot.NC7Steps9
