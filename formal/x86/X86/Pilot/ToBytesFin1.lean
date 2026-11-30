module

public import X86.Pilot.ToBytesPhKit
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`: the insertion's last probe

`fin1`: from `A156`, `w156` compares distinct path `bsLoop ...`'s position with path `i`'s (`bs_spec`): present,
`distinct` stays and the insertion moves to the next path (`A131 (i + 1)`) or past the last (`A191`); absent, the
insertion at the count of smaller keys (`A161`, `takeWhile_length`).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.ToBytesSort X86.Pilot.ToBytesSearch

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **The insertion's last probe.** -/
theorem fin1 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (p i : Nat) (c q : BitVec 64)
    (st : MachineState) (hA : A156 k m p i c q st) : Eventually (stepX)
    (fun st' => (∃ pos, A161 k m p i c q pos st') ∨ A131 k m p (i + 1) c q st' ∨ A191 k m p c q st') st := by
  have hwin := hpre.win
  obtain ⟨hB, -, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  obtain ⟨fM0, -, -⟩ := frameT hwin (Kept.refl m.dmem)
  have hph := hpre.phase p hA.lt
  have hdv := hA.dv
  have hlen := hdv.lenLt
  have hpos := hA.pos
  obtain ⟨hbp, hfound, hbelow⟩ := bs_spec (x := pkey m p i) (strict_dl m p i) hpos
  have hc0 : c.toNat ≠ 0 := by have := hdv.le; omega
  have hbuf := hdv.buf hc0
  have hcl := hdv.le
  generalize hb : bsLoop (kAt m p (dlI m p i)) (pkey m p i) 0 (dlI m p i).length = bp at hbp hfound hbelow
  have hr15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 bp := hb ▸ hA.r15
  obtain ⟨jM, jN, -⟩ := hbuf.slot (o := 8 * bp) (l := 8) (by omega) (by decide)
  have hjm := getD_mem hbp
  have hjlt : (dlI m p i).getD bp 0 < phN m p := Nat.lt_trans (dl_lt hjm) hA.hi
  have h2 := (hph.paths _ hjlt).src
  obtain ⟨a2, -, -⟩ := h2.frame hwin (by decide)
  have a1 := hbuf.apart (o := 8 * bp) (l := 8) (by omega) (by decide) fM0 (by decide)
  have a12 := hbuf.apart (o := 8 * bp) (l := 8) (by omega) (by decide) h2.map (by decide)
  unfold Apart at a1 a2 a12
  let E := Env.ofMachine st.data [(B G m, 288), (q + BitVec.ofNat 64 (8 * bp), 8),
    (pA m p ((dlI m p i).getD bp 0), 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨jM, jN⟩, ⟨h2.map.of_kept hk, h2.nw⟩] [a1, a2, a12]
  have q0 : E.load 1 0 8 = pA m p ((dlI m p i).getD bp 0) := by
    rw [load_eq (r := 1) rfl jM (by decide), BitVec.add_zero]
    exact hdv.el _ hbp
  have hm : Match E S156 st.data := by
    match_with using [S156] [hA.rsp, hA.r14] [hal]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r10) (BinOp.apply .mul .W64 (st.data.regs.get64 .r15)
        (BitVec.ofNat 64 8)) = _
      rw [hA.r10, hr15, mulN, Env.base_eq (b := q + BitVec.ofNat 64 (8 * bp)) (n := 8) rfl, BitVec.ofInt_ofNat,
        BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      congr 2
      omega
  have q48 : E.load 2 48 8 = idxW m p ((dlI m p i).getD bp 0) := by
    rw [load_eq (r := 2) rfl (h2.map.of_kept hk) (by decide), h2.word hwin hM (by decide)]
    rfl
  have hkey : (idxW m p ((dlI m p i).getD bp 0)).toNat = kAt m p (dlI m p i) bp := rfl
  have hkx : (idxW m p i).toNat = pkey m p i := rfl
  have w152 : word st.data.dmem (fa m 152) = q := hM.cf.word_at (o := 152) (v := q) (by simp [ws131, wsQ])
  have w24 : word st.data.dmem (fa m 24) = pA m p (phN m p) :=
    hM.cf.word_at (o := 24) (v := pA m p (phN m p)) (by simp [ws131])
  have l152 : E.load 0 152 8 = q := by rw [load_eq (r := 0) rfl fM (by decide)]; exact w152
  have l24 : E.load 0 24 8 = pA m p (phN m p) := by rw [load_eq (r := 0) rfl fM (by decide)]; exact w24
  have hhi := hA.hi
  have hN := hph.le
  ok_split w156_ok with a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7
  walk_open hp w156 hwf hA.ip hm [] [] as st1 hm1 hc1 hpc1
  · -- present, another path
    have he : CmpOp.apply .eq .W64 (E.load 2 48 8) (st.data.regs.get64 .rax) = true := hc1.2.1
    rw [ceq, q48, hA.rax] at he
    have hf : ∃ t < (dlI m p i).length, kAt m p (dlI m p i) t = pkey m p i :=
      ⟨bp, hbp, by rw [← hkey, ← hkx, he]⟩
    have hsame := dl_found hf
    have hl : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 56) (st.data.regs.get64 .rbp))
      (E.load 0 24 8)) = true := hc1.1
    rw [Bool.not_eq_true', hA.rbp, pA_succ, l24] at hl
    have hne : i + 1 ≠ phN m p := fun e => by rw [e, (ceq _ _).mpr rfl] at hl; exact absurd hl (by decide)
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a7
    have hww : writesWithin w156.S0 [] = true := by simp only [writesWithin, a7, List.all_nil]
    refine .done _ (.inr (.inl ⟨hpc1, hA.lt, by omega, (reg_of hm1 a4).trans (eval_ptr rfl 16), ?_,
      (keepR hm1 a1 (by simp)).trans (hA.r9.trans (by rw [hsame])), (reg_of hm1 a5).trans l152,
      (keepR hm1 a1 (by simp)).trans hA.r12, (keepR hm1 a1 (by simp)).trans hA.rbx,
      (reg_of hm1 a6).trans (eval_ptr rfl 36), ?_, by rw [hsame, hd]; exact hdv⟩))
    · rw [reg_of hm1 a3]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 56) (st.data.regs.get64 .rbp) = _
      rw [hA.rbp, pA_succ]
    · rw [hsame]
      exact Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl
  · -- present, past the last path
    have he : CmpOp.apply .eq .W64 (E.load 2 48 8) (st.data.regs.get64 .rax) = true := hc1.2.1
    rw [ceq, q48, hA.rax] at he
    have hf : ∃ t < (dlI m p i).length, kAt m p (dlI m p i) t = pkey m p i :=
      ⟨bp, hbp, by rw [← hkey, ← hkx, he]⟩
    have hsame := dl_found hf
    have hl : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 56) (st.data.regs.get64 .rbp))
      (E.load 0 24 8)) = false := hc1.1
    rw [Bool.not_eq_false', hA.rbp, pA_succ, l24, ceq, pA, pA, ptr_step_eq (by omega) (by omega) (by omega)] at hl
    have hD : dIdx m p = dlI m p i := by
      show distinctOf (pkey m p) (phN m p) = _
      rw [show phN m p = i + 1 by omega]
      exact hsame
    have hdN : dN m p = (dlI m p i).length := by rw [dN, hD]
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a7
    have hww : writesWithin w156.S0 [] = true := by simp only [writesWithin, a7, List.all_nil]
    refine .done _ (.inr (.inr ⟨hpc1, hA.lt, (reg_of hm1 a4).trans (eval_ptr rfl 16),
      (keepR hm1 a1 (by simp)).trans (hA.r9.trans (by rw [hdN])), (reg_of hm1 a5).trans l152,
      (keepR hm1 a1 (by simp)).trans hA.r12, (keepR hm1 a1 (by simp)).trans hA.rbx,
      (reg_of hm1 a6).trans (eval_ptr rfl 36), ?_, by rw [hD, hd]; exact hdv⟩))
    refine Mid.sub (Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl) fun x hx => ?_
    simp only [wsZ, ws131, hdN, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)
  · -- absent: the insertion
    have he : CmpOp.apply .eq .W64 (E.load 2 48 8) (st.data.regs.get64 .rax) = false := hc1.1
    have hnf : ¬∃ t < (dlI m p i).length, kAt m p (dlI m p i) t = pkey m p i := fun h => by
      have := hfound.mpr h
      have hxe : idxW m p ((dlI m p i).getD bp 0) = idxW m p i := BitVec.eq_of_toNat_eq this
      rw [q48, hA.rax, hxe, (ceq _ _).mpr rfl] at he
      exact absurd he (by decide)
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf b6
    have hww : writesWithin w156.S1 [] = true := by simp only [writesWithin, b6, List.all_nil]
    have htw := takeWhile_length (ins_spec (key := pkey m p) i).1 (pkey m p i)
    have hpe : bp + (if kAt m p (dlI m p i) bp < pkey m p i then 1 else 0) =
        ((dlI m p i).takeWhile fun x => decide (pkey m p x < pkey m p i)).length := by
      refine eq_of_split (P := fun t => kAt m p (dlI m p i) t < pkey m p i) hbelow (fun t ht => ?_)
        (by split <;> omega) (List.takeWhile_sublist _).length_le
      rw [htw t ht]
      unfold kAt
      rw [getD_bang]
    refine .done _ (.inl ⟨_, hpc1, hA.lt, hA.hi, dl_new hnf, hpe, (reg_of hm1 b3).trans (eval_ptr rfl 16), ?_,
      (keepR hm1 b1 (by simp)).trans hA.rbp, (keepR hm1 b1 (by simp)).trans hA.r9,
      (keepR hm1 b1 (by simp)).trans hA.r10, (keepR hm1 b1 (by simp)).trans hA.r12,
      (keepR hm1 b1 (by simp)).trans hA.rbx, (reg_of hm1 b4).trans (eval_ptr rfl 36),
      Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hdv⟩)
    rw [reg_of hm1 b5]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (if CmpOp.apply .ult .W64 (E.load 2 48 8)
      (st.data.regs.get64 .rax) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
    rw [cult, q48, hA.rax, hkey, hkx, hr15]
    by_cases hlt : kAt m p (dlI m p i) bp < pkey m p i
    · simp only [hlt, decide_true, ↓reduceIte, addN]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, addN]

end

end

end X86.Pilot.ToBytes
