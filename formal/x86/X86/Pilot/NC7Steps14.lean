module

public import X86.Pilot.NC7Steps10
public import X86.Pilot.NC7Facts2

/-!
# `New_call_7`: the rows inputs' heads and row turn

183 (`R183`) to the block head 190 (`R190`, block 0), 190 to the first row turn 205 (`R205`); a row turn: instance
`512 g + 64 w + i` past the rows' count stores a zero row, else its word `l` through 196; then the next turn or 211
(`R211`).
-/

namespace X86.Pilot.NC7Steps14

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4
  X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps10 X86.Pilot.NC7Facts2

@[expose] public section

variable [XHostV] [AllocModel]

/-- **Rows, the rows read** (211): block `w`'s 64 rows in the buffer. -/
structure R211 (k : Nat) (m : MachineData) (g : Nat) (sP uP : BitVec 64) (l w : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 211)
  tf : TF m g sP uP (wsB m g sP uP) st.data
  row : inW m 0 = 0
  l25 : l < 25
  w8 : w < 8
  rl : RL m g sP l st.data
  r12 : reg st.data .r12 = BitVec.ofNat 64 w
  r13 : reg st.data .r13 = BitVec.ofNat 64 (512 * g + 64 * w)
  r15 : reg st.data .r15 = inW m 1 + BitVec.ofNat 64 (102400 * g + 8 * l + 12800 * w)
  rbx : reg st.data .rbx = sP + BitVec.ofNat 64 (4096 * l + 8 * w)
  rdi : reg st.data .rdi = inW m 1 + BitVec.ofNat 64 (102400 * g + 8 * l)
  rows : RowsAt m g l w 64 st.data.dmem
  st0 : Loaded m g sP l w st.data.dmem

omit [XHostV] [AllocModel] in
/-- An instance past the rows' count is zero. -/
theorem inp_rzero {m : MachineData} (hc : inW m 0 = 0) {i l : Nat} (hi : ¬i < (inW m 2).toNat) : inpOf m i l = 0 := by
  unfold inpOf rows
  simp only [ne_eq, hc, not_true_eq_false, ↓reduceIte, hi]

/-- An instance below the rows' count: its word `l`, as the entry had it. -/
theorem inp_row {m : MachineData} (hpre : Pre m) (hc : inW m 0 = 0) {g : Nat} (hg : g ≤ eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (XT m g)) {i l : Nat} (hi : i < (inW m 2).toNat) (hl : l < 25) :
    word d (inW m 1 + BitVec.ofNat 64 (8 * (25 * i + l))) = inpOf m i l := by
  have hdp : dataP m = inW m 1 := by
    unfold dataP
    split
    · next h => exact absurd hc h
    · rfl
  have hdn : dataN m = 200 * (inW m 2).toNat := by
    unfold dataN
    split
    · next h => exact absurd hc h
    · rfl
  have hX := notXT hpre (hpre.xMap) hpre.xNw hpre.fX hpre.oX hpre.rX hg
  rw [hdp, hdn] at hX
  unfold inpOf rows
  simp only [ne_eq, hc, not_true_eq_false, ↓reduceIte, hi]
  refine hf.word fun j hj h => hX (8 * (25 * i + l) + j) (by omega) ?_
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h

/-- **A rows turn's end**: row `i` stored, RAX, RCX, RDX advanced, the lane's registers kept; to the next turn or,
after 64, to 211. -/
theorem rturn_next {k : Nat} {m : MachineData} (hpre : Pre m) {g : Nat} {sP uP : BitVec 64} {l w i : Nat}
    {st : MachineState} (hK : R205 k m g sP uP l w i st) {st1 : MachineState}
    (hpc : st1.pc = Host.addrOf (k + 211) ∧ i + 1 = 64 ∨ st1.pc = Host.addrOf (k + 205) ∧ i + 1 < 64)
    (hsp : rspOf st1.data = rspOf st.data) (hdf : st1.data.df = st.data.df)
    (hf : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 (184 + 8 * i)) 8))
    (hk : Kept st.data.dmem st1.data.dmem)
    (hv : word st1.data.dmem (G m + BitVec.ofNat 64 (184 + 8 * i)) = inpOf m (512 * g + 64 * w + i) l)
    (hax : reg st1.data .rax = reg st.data .rax + 1#64) (hcx : reg st1.data .rcx = 200#64 + reg st.data .rcx)
    (hdx : reg st1.data .rdx = 8#64 + reg st.data .rdx)
    (hkp : ∀ q ∈ [Reg64.r12, .r13, .r15, .rbx, .rdi, .r14], reg st1.data q = reg st.data q) :
    R205 k m g sP uP l w (i + 1) st1 ∨ R211 k m g sP uP l w st1 := by
  have hi := hK.i64
  have hcf : CallFrame m (G m) (wsB m g sP uP) st1.data :=
    hK.tf.cf.keep hf (ws_off hpre (wsB_off m g sP uP) (by omega) (by omega) (by decide)) hdf hk
  have htf := TF.step hpre hK.tf hcf (hsp.trans hK.tf.rsp) hf (fun q h => .inl (fr_in0 hpre h (by omega))) hk
    (notIn_fr2 hpre (by omega) (by omega) (by decide))
  have hrl : RL m g sP l st1.data := by
    refine ⟨?_, ?_, (hkp .r14 (by simp)).trans hK.rl.r14⟩
    · rw [fw_keep hpre hf (by omega) (by omega) (by decide)]
      exact hK.rl.w24
    · rw [fw_keep hpre hf (by omega) (by omega) (by decide)]
      exact hK.rl.w32
  have hst := Loaded.keep hpre hK.tf.sB hK.st0 hf fun q h => fr_in0 hpre h (by omega)
  have hrw := RowsAt.step hpre hi hK.rows hf hv
  rcases hpc with ⟨hpc, h64⟩ | ⟨hpc, h64⟩
  · refine .inr ⟨hpc, htf, hK.row, hK.l25, hK.w8, hrl, (hkp .r12 (by simp)).trans hK.r12,
      (hkp .r13 (by simp)).trans hK.r13, (hkp .r15 (by simp)).trans hK.r15, (hkp .rbx (by simp)).trans hK.rbx,
      (hkp .rdi (by simp)).trans hK.rdi, h64 ▸ hrw, hst⟩
  · refine .inl ⟨hpc, htf, hK.row, hK.l25, hK.w8, h64, hrl, (hkp .r12 (by simp)).trans hK.r12,
      (hkp .r13 (by simp)).trans hK.r13, (hkp .r15 (by simp)).trans hK.r15, (hkp .rbx (by simp)).trans hK.rbx,
      (hkp .rdi (by simp)).trans hK.rdi, ?_, ?_, ?_, hrw, hst⟩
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

end X86.Pilot.NC7Steps14
