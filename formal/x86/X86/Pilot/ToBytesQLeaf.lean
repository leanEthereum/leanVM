module

public import X86.Pilot.ToBytesQKit2
public import X86.Pilot.ToBytesWalksQ3
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`: the distinct leaves' head and past them

`lo`: from `A314 j`, `w314` reads distinct path `j`'s leaf (zeros above its length a trap, excluded by `qzeros_len`):
as long as the zeros, nothing to write, the next distinct path (`A314 (j + 1)`) or past the last (`A343`); longer, its
words from the zeros (`A328 j zeros`). `s343`: past the leaves, `w343` enters the levels' loop (`A351 0`) or, with no
level, ends the phase (`A501`, `qphase_flat`).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.ToBytesSort

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **A distinct leaf's head.** -/
theorem lo {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (p : Nat) (c q : BitVec 64) (j : Nat)
    (st : MachineState) (hA : A314 k m p c q j st) : Eventually (stepX)
    (fun st' => A328 k m p c q j (zerosOf m p) st' ∨ A314 k m p c q (j + 1) st' ∨ A343 k m p c q st') st := by
  have hwin := hpre.win
  obtain ⟨hB, -, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  obtain ⟨fM0, -, -⟩ := frameT hwin (Kept.refl m.dmem)
  have hph := hpre.phase p hA.lt
  have hdv := hA.dv
  have hj := hA.hj
  have hdl : dN m p < 2 ^ 60 := hdv.lenLt
  have hcl : dN m p ≤ c.toNat := hdv.le
  have hc0 : c.toNat ≠ 0 := by omega
  have hbuf := hdv.buf hc0
  have hqn := hbuf.nw
  unfold NoWrap at hqn
  obtain ⟨jM, jN, -⟩ := hbuf.slot (o := 8 * j) (l := 8) (by omega_only [hj, hcl]) (by decide)
  have a1 := hbuf.apart (o := 8 * j) (l := 8) (by omega_only [hj, hcl]) (by decide) fM0 (by decide)
  have hP := hph.paths _ (qdAt_lt hj)
  have h2 : Src m (pA m p (dAt m p j)) 24 := by
    have := hP.src.part (o := 0) (l := 24) (by decide) (by decide)
    rwa [BitVec.add_zero] at this
  have a12 := hbuf.apart (o := 8 * j) (l := 8) (by omega_only [hj, hcl]) (by decide) h2.map (by decide)
  obtain ⟨a2, -, -⟩ := h2.frame hwin (by decide)
  unfold Apart at a1 a2 a12
  let E := Env.ofMachine st.data [(B G m, 288), (q + BitVec.ofNat 64 (8 * j), 8), (pA m p (dAt m p j), 24)]
    (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨jM, jN⟩, ⟨h2.map.of_kept hk, h2.nw⟩] [a1, a2, a12]
  have q0 : E.load 1 0 8 = pA m p (dAt m p j) := by
    rw [load_eq (r := 1) rfl jM (by decide), BitVec.add_zero]
    exact hdv.el j hj
  have hm : Match E S314 st.data := by
    match_with using [S314] [hA.rsp, hA.rdx, q0] [hal]
  have hL : Src m (leafP m p (dAt m p j)) (8 * (path m p (dAt m p j)).leaf.length) := hP.leaf
  have hlb := qsrc_lt hL
  have hzl := qzeros_len hj
  have l16 : E.load 2 16 8 = BitVec.ofNat 64 (path m p (dAt m p j)).leaf.length := by
    rw [load_eq (r := 2) rfl (h2.map.of_kept hk) (by decide), h2.word hwin hM (by decide), qleaf_len]
    exact wN _
  have l8 : E.load 2 8 8 = leafP m p (dAt m p j) := by
    rw [load_eq (r := 2) rfl (h2.map.of_kept hk) (by decide), h2.word hwin hM (by decide)]
    rfl
  have l72 : E.load 0 72 8 = BitVec.ofNat 64 (zerosOf m p) := by
    rw [load_eq (r := 0) rfl fM (by decide)]
    exact hM.cf.word_at (o := 72) (v := BitVec.ofNat 64 (zerosOf m p)) (by simp [ws314])
  have l104 : E.load 0 104 8 = BitVec.ofNat 64 (8 * zerosOf m p) := by
    rw [load_eq (r := 0) rfl fM (by decide)]
    exact hM.cf.word_at (o := 104) (v := BitVec.ofNat 64 (8 * zerosOf m p)) (by simp [ws314])
  have l112 : E.load 0 112 8 = q + BitVec.ofNat 64 (8 * dN m p) := by
    rw [load_eq (r := 0) rfl fM (by decide)]
    exact hM.cf.word_at (o := 112) (v := q + BitVec.ofNat 64 (8 * dN m p)) (by simp [ws314])
  have hstep : BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .rdx) =
      q + BitVec.ofNat 64 (8 * (j + 1)) := by rw [hA.rdx, qstep8]
  have hcmp : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (E.regs .rdx)) (E.load 0 112 8) =
      decide (8 * (j + 1) = 8 * dN m p) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .rdx)) _ = _
    rw [hstep, l112, qcmp_ptr (by omega) (by omega_only [hj]) (by omega_only [hqn, hcl])]
  have hrcx : E.regs .rcx = BitVec.ofNat 64 (zerosOf m p) := hA.rcx
  ok_split w314_ok with a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
    c11 c12 c13
  walk_open hp w314 hwf hA.ip hm [hrcx, l16, hcmp] [hzl, hlb, hj, hdl] as st1 hm1 hc1 hpc1
  · -- no word past the zeros, more distinct paths
    have he : zerosOf m p = (path m p (dAt m p j)).leaf.length := by leaf_only hc1.2.1 [hrcx, l16] [hzl, hlb]
    have hne : j + 1 ≠ dN m p := by leaf_only hc1.1 [hcmp] [hj]
    have hb : b314 m p (j + 1) = b314 m p j := by rw [qb314_succ hj, qleafB_nil (by omega), List.append_nil]
    refine .done _ (.inr (.inl ⟨hpc1, hA.lt, by omega, (reg_of hm1 b6).trans (eval_ptr rfl 16),
      (reg_of hm1 b4).trans hstep, (reg_of hm1 b3).trans l72, ?_, qdv_walk0 hwin hM hm1 hwf b11 rfl rfl hdv⟩))
    rw [hb]
    exact Mid.walk0 hwin hM hm1 hwf b11 rfl rfl rfl
  · -- no word past the zeros, the last distinct path
    have he : zerosOf m p = (path m p (dAt m p j)).leaf.length := by leaf_only hc1.2.1 [hrcx, l16] [hzl, hlb]
    have hlast : j + 1 = dN m p := by leaf_only hc1.1 [hcmp] [hj]
    have hb : b314 m p (dN m p) = b314 m p j := by
      rw [← hlast, qb314_succ hj, qleafB_nil (by omega), List.append_nil]
    refine .done _ (.inr (.inr ⟨hpc1, hA.lt, (reg_of hm1 b6).trans (eval_ptr rfl 16), ?_,
      qdv_walk0 hwin hM hm1 hwf b11 rfl rfl hdv⟩))
    rw [hb]
    exact Mid.walk0 hwin hM hm1 hwf b11 rfl rfl rfl
  · -- words past the zeros
    have hlt : zerosOf m p < (path m p (dAt m p j)).leaf.length := by leaf_only hc1.1 [hrcx, l16] [hzl, hlb]
    have hW1 : ∀ o, o + 8 ≤ 288 → word st1.data.dmem (fa m o) = (loadSym w314.S2.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 288) (by rw [c13]; rfl) rfl ho
    have w24 : word st1.data.dmem (B G m + BitVec.ofNat 64 24) = q + BitVec.ofNat 64 (8 * (j + 1)) := by
      rw [show B G m + BitVec.ofNat 64 24 = fa m 24 from rfl, hW1 24 (by decide), c11]
      exact hstep
    refine .done _ (.inl ⟨hpc1, hA.lt, hj, Nat.le_refl _, hlt, (reg_of hm1 c6).trans (eval_ptr rfl 16),
      (reg_of hm1 c9).trans l8, (reg_of hm1 c3).trans l104, ?_, (reg_of hm1 c8).trans (eval_ptr rfl 120),
      (reg_of hm1 c7).trans (eval_ptr rfl 32), (reg_of hm1 c5).trans (eval_ptr rfl 40), ?_,
      qdv_walk0 hwin hM hm1 hwf c12 rfl rfl hdv⟩)
    · rw [reg_of hm1 c10]
      show BinOp.apply .shl .W64 (E.load 2 16 8) (BitVec.ofNat 64 3) = _
      rw [l16, shlN (by decide), Nat.mul_comm]
    · rw [qb328_zero]
      exact Mid.add (Mid.walk0 hwin hM hm1 hwf c12 rfl rfl rfl) w24

/-- **Past the leaves.** -/
theorem s343 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (p : Nat) (c q : BitVec 64)
    (st : MachineState) (hA : A343 k m p c q st) : Eventually (stepX)
    (fun st' => A351 k m p c q 0 st' ∨ A501 k m p c q st') st := by
  have hwin := hpre.win
  obtain ⟨hB, -, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  have hph := hpre.phase p hA.lt
  have hdv := hA.dv
  have hdl : dN m p < 2 ^ 60 := hdv.lenLt
  have hht : heightOf m p ≤ 32 := hph.height
  have hhW : (hW m p).toNat = heightOf m p := by
    simp only [hW, heightOf, path, pathAt, List.length_map, List.length_range]
  let E := Env.ofMachine st.data [(B G m, 288)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hm : Match E S343 st.data := by match_with using [S343] [hA.rsp] [hal]
  have l96 : E.load 0 96 8 = BitVec.ofNat 64 (heightOf m p) := by
    rw [load_eq (r := 0) rfl fM (by decide), hM.cf.word_at (o := 96) (v := hW m p) (by simp [ws314, wsQ]),
      wN (hW m p), hhW]
  have l88 : E.load 0 88 8 = BitVec.ofNat 64 (dN m p) := by
    rw [load_eq (r := 0) rfl fM (by decide)]
    exact hM.cf.word_at (o := 88) (v := BitVec.ofNat 64 (dN m p)) (by simp [ws314])
  have l192 : E.load 0 192 8 = BitVec.ofNat 64 (8 * dN m p) := by
    rw [load_eq (r := 0) rfl fM (by decide)]
    exact hM.cf.word_at (o := 192) (v := BitVec.ofNat 64 (8 * dN m p)) (by simp [ws314])
  ok_split w343_ok with a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 b7 b8 b9
  walk_open hp w343 hwf hA.ip hm [l96] [hht] as st1 hm1 hc1 hpc1
  · -- no level: the phase's end
    have h0 : heightOf m p = 0 := by leaf_only hc1 [l96] [hht]
    have hww : writesWithin w343.S0 [] = true := by simp only [writesWithin, a6, List.all_nil]
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a6
    refine .done _ (.inr ⟨hpc1, hA.lt, (reg_of hm1 a2).trans (eval_ptr rfl 16), ?_, hd ▸ hdv⟩)
    rw [qphase_flat hph.pos h0]
    refine Mid.sub (Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl) fun x hx => ?_
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_append.mpr (.inl h)
    · refine List.mem_append.mpr (.inr ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      simp [h]
  · -- the levels' loop
    have h0 : heightOf m p ≠ 0 := by leaf_only hc1 [l96] [hht]
    have hww : writesWithin w343.S1 [] = true := by simp only [writesWithin, b9, List.all_nil]
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf b9
    refine .done _ (.inl ⟨hpc1, hA.lt, by omega, (reg_of hm1 b4).trans (eval_ptr rfl 16), reg_of hm1 b8,
      (reg_of hm1 b5).trans l88, ?_, ⟨(reg_of hm1 b6).trans (eval_ptr rfl 64),
      (reg_of hm1 b7).trans (eval_ptr rfl 120)⟩, ?_, hd ▸ hdv⟩)
    · rw [reg_of hm1 b3]
      show BinOp.apply .add .W64 (E.load 0 192 8) (BinOp.apply .mul .W64 (E.load 0 192 8) (BitVec.ofNat 64 4)) = _
      rw [l192, mulN, addN]
      congr 1
      omega
    · rw [qb351_zero]
      refine Mid.sub (Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl) fun x hx => ?_
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_append.mpr (.inl h)
      · refine List.mem_append.mpr (.inr ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h <;> simp [h]

end

end

end X86.Pilot.ToBytes
