module

public import X86.Pilot.ToBytesQZeros
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`: the other distinct leaves' zeros

`zo`: from `A223 t`, `w223` reads distinct path `t + 1`'s leaf: empty, the least zeros become 0 and the loop goes on
(`A223 (t + 1)`) or ends (`A251`); else its loop (`A234 t 0`). `zi`: a word of it (`w234`): nonzero, its zeros end
(`qlz_stop`) and the least so far takes them (`qmin_ite`); zero, the next word, or past the last all zeros
(`qlz_all`).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.ToBytesSort

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **Another distinct leaf.** -/
theorem zo {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (p : Nat) (c q : BitVec 64) (t : Nat)
    (st : MachineState) (hA : A223 k m p c q t st) : Eventually (stepX)
    (fun st' => A234 k m p c q t 0 st' ∨ A223 k m p c q (t + 1) st' ∨ A251 k m p c q st') st := by
  have hwin := hpre.win
  obtain ⟨hB, -, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  obtain ⟨fM0, -, -⟩ := frameT hwin (Kept.refl m.dmem)
  have hph := hpre.phase p hA.lt
  have hdv := hA.dv
  have ht := hA.ht
  have hdl : dN m p < 2 ^ 60 := hdv.lenLt
  have hcl : dN m p ≤ c.toNat := hdv.le
  have hc0 : c.toNat ≠ 0 := by omega
  have hbuf := hdv.buf hc0
  obtain ⟨jM, jN, -⟩ := hbuf.slot (o := 8 * t) (l := 16) (by omega_only [ht, hcl]) (by decide)
  have a1 := hbuf.apart (o := 8 * t) (l := 16) (by omega_only [ht, hcl]) (by decide) fM0 (by decide)
  have hP := hph.paths _ (qdAt_lt ht)
  have h2 : Src m (pA m p (dAt m p (t + 1))) 24 := by
    have := hP.src.part (o := 0) (l := 24) (by decide) (by decide)
    rwa [BitVec.add_zero] at this
  have a12 := hbuf.apart (o := 8 * t) (l := 16) (by omega_only [ht, hcl]) (by decide) h2.map (by decide)
  obtain ⟨a2, -, -⟩ := h2.frame hwin (by decide)
  unfold Apart at a1 a2 a12
  let E := Env.ofMachine st.data [(B G m, 288), (q + BitVec.ofNat 64 (8 * t), 16), (pA m p (dAt m p (t + 1)), 24)]
    (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨jM, jN⟩, ⟨h2.map.of_kept hk, h2.nw⟩] [a1, a2, a12]
  have q8 : E.load 1 8 8 = pA m p (dAt m p (t + 1)) := by
    rw [load_eq (r := 1) rfl jM (by decide), ← add_ofNat_add, show 8 * t + 8 = 8 * (t + 1) by omega]
    exact hdv.el (t + 1) ht
  have hm : Match E S223 st.data := by
    match_with using [S223] [hA.rsp, hA.regs.r13, hA.regs.r14, q8] [hal]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r10) (BinOp.apply .mul .W64 (st.data.regs.get64 .rcx)
      (BitVec.ofNat 64 8)) = _
    rw [hA.regs.r10, hA.rcx, mulN, Env.base_eq (b := q + BitVec.ofNat 64 (8 * t)) (n := 16) rfl,
      BitVec.ofInt_ofNat, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    congr 2
    omega
  have hL : Src m (leafP m p (dAt m p (t + 1))) (8 * (path m p (dAt m p (t + 1))).leaf.length) := hP.leaf
  have hlb := qsrc_lt hL
  have l16 : E.load 2 16 8 = BitVec.ofNat 64 (path m p (dAt m p (t + 1))).leaf.length := by
    rw [load_eq (r := 2) rfl (h2.map.of_kept hk) (by decide), h2.word hwin hM (by decide), qleaf_len]
    exact wN _
  have l8 : E.load 2 8 8 = leafP m p (dAt m p (t + 1)) := by
    rw [load_eq (r := 2) rfl (h2.map.of_kept hk) (by decide), h2.word hwin hM (by decide)]
    rfl
  have rcx := hA.rcx
  have rax := hA.rax
  have hzs := qzUpTo_succ ht
  ok_split w223_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
  walk_open hp w223 hwf hA.ip hm [rcx, rax, l16] [ht, hdl, hlb] as st1 hm1 hc1 hpc1
  · -- an empty leaf, more leaves
    have h0 : (path m p (dAt m p (t + 1))).leaf.length = 0 := by leaf_only hc1 [rcx, rax, l16] [ht, hdl, hlb]
    have hne : t + 1 ≠ dN m p - 1 := by leaf_only hc1 [rcx, rax, l16] [ht, hdl, hlb]
    have hz : lz (path m p (dAt m p (t + 1))) = 0 := by have := qlz_le (path m p (dAt m p (t + 1))); omega
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a9
    have hww : writesWithin w223.S0 [] = true := by simp only [writesWithin, a9, List.all_nil]
    refine .done _ (.inr (.inl ⟨hpc1, hA.lt, by omega, (reg_of hm1 a5).trans (eval_ptr rfl 16), ?_,
      (keepR hm1 a1 (by simp)).trans rax, ?_,
      qzregs hm1 a1 (by simp) (by simp) (by simp) (by simp) (by simp) a7 a8 rfl hA.regs,
      Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hdv⟩))
    · rw [reg_of hm1 a2]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1) = _
      rw [rcx, addN]
    · rw [reg_of hm1 a6, hzs, hz, Nat.min_zero]
      rfl
  · -- an empty leaf, the last
    have h0 : (path m p (dAt m p (t + 1))).leaf.length = 0 := by leaf_only hc1 [rcx, rax, l16] [ht, hdl, hlb]
    have he : t + 1 = dN m p - 1 := by leaf_only hc1 [rcx, rax, l16] [ht, hdl, hlb]
    have hz : lz (path m p (dAt m p (t + 1))) = 0 := by have := qlz_le (path m p (dAt m p (t + 1))); omega
    have hdn : t + 1 + 1 = dN m p := by omega
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a9
    have hww : writesWithin w223.S0 [] = true := by simp only [writesWithin, a9, List.all_nil]
    refine .done _ (.inr (.inr ⟨hpc1, hA.lt, (reg_of hm1 a5).trans (eval_ptr rfl 16), ?_,
      qzregs hm1 a1 (by simp) (by simp) (by simp) (by simp) (by simp) a7 a8 rfl hA.regs,
      Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hdv⟩))
    rw [reg_of hm1 a6, ← qzUpTo_dN, ← hdn, hzs, hz, Nat.min_zero]
    rfl
  · -- its loop
    have h0 : (path m p (dAt m p (t + 1))).leaf.length ≠ 0 := by leaf_only hc1 [rcx, rax, l16] [ht, hdl, hlb]
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf b9
    have hww : writesWithin w223.S1 [] = true := by simp only [writesWithin, b9, List.all_nil]
    refine .done _ (.inl ⟨hpc1, hA.lt, ht, by omega, fun u hu => absurd hu (Nat.not_lt_zero _),
      (reg_of hm1 b5).trans (eval_ptr rfl 16), (reg_of hm1 b3).trans l8, reg_of hm1 b6, ?_, ?_,
      (keepR hm1 b1 (by simp)).trans rcx, (keepR hm1 b1 (by simp)).trans rax,
      (keepR hm1 b1 (by simp)).trans hA.r11,
      qzregs hm1 b1 (by simp) (by simp) (by simp) (by simp) (by simp) b7 b8 rfl hA.regs,
      Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hdv⟩)
    · rw [reg_of hm1 b2]
      show BinOp.apply .shl .W64 (E.load 2 16 8) (BitVec.ofNat 64 3) = _
      rw [l16, shlN (by decide), Nat.sub_zero, Nat.mul_comm]
    · rw [reg_of hm1 b4]
      show BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (BinOp.apply .shl .W64
        (E.load 2 16 8) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 18446744073709551608)) (BitVec.ofNat 64 3))
        (BitVec.ofNat 64 1) = _
      rw [l16, qdec8 (by omega_only [h0]) hlb]

/-- **A word of another distinct leaf.** -/
theorem zi {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (p : Nat) (c q : BitVec 64) (t j : Nat)
    (st : MachineState) (hA : A234 k m p c q t j st) : Eventually (stepX)
    (fun st' => A234 k m p c q t (j + 1) st' ∨ A223 k m p c q (t + 1) st' ∨ A251 k m p c q st') st := by
  have hwin := hpre.win
  obtain ⟨hB, -, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  have hph := hpre.phase p hA.lt
  have hdv := hA.dv
  have ht := hA.ht
  have hdl : dN m p < 2 ^ 60 := hdv.lenLt
  have hd0 := qdN_pos hph.pos
  have hP := hph.paths _ (qdAt_lt ht)
  have hj := hA.hj
  have hL : Src m (leafP m p (dAt m p (t + 1))) (8 * (path m p (dAt m p (t + 1))).leaf.length) := hP.leaf
  have hlb := qsrc_lt hL
  have hL0 : Src m (leafP m p (dAt m p 0)) (8 * (path m p (dAt m p 0)).leaf.length) :=
    (hph.paths _ (qdAt_lt hd0)).leaf
  have hz64 : zUpTo m p (t + 1) < 2 ^ 64 := by
    have h1 := qzUpTo_le1 (m := m) (p := p) t (by omega)
    rw [qzUpTo_one hd0] at h1
    have h2 := qlz_le (path m p (dAt m p 0))
    have h3 := qsrc_lt hL0
    omega_only [h1, h2, h3]
  have h1 := hL.part (o := 8 * j) (l := 8) (by omega_only [hj]) (by decide)
  obtain ⟨a1, -, -⟩ := h1.frame hwin (by decide)
  unfold Apart at a1
  let E := Env.ofMachine st.data [(B G m, 288), (leafP m p (dAt m p (t + 1)) + BitVec.ofNat 64 (8 * j), 8)]
    (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨h1.map.of_kept hk, h1.nw⟩] [a1]
  have hm : Match E S234 st.data := by
    match_with using [S234] [hA.rsp, hA.regs.r13, hA.regs.r14] [hal]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BinOp.apply .mul .W64 (st.data.regs.get64 .r8)
      (BitVec.ofNat 64 8)) = _
    rw [hA.rsi, hA.r8, mulN, Env.base_eq (b := leafP m p (dAt m p (t + 1)) + BitVec.ofNat 64 (8 * j)) (n := 8) rfl,
      BitVec.ofInt_ofNat, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    congr 2
    omega
  have lw : (Sym.load 1 0 8).eval E = (path m p (dAt m p (t + 1))).leaf.getD j 0 := by
    show E.load 1 0 8 = _
    rw [load_eq (r := 1) rfl (h1.map.of_kept hk) (by decide), BitVec.add_zero, hL.word hwin hM (by omega_only [hj]),
      qleaf_get hj]
  have hzs := hA.zs
  have rcx := hA.rcx
  have rax := hA.rax
  have hq : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (st.data.regs.get64 .rdx) =
      BitVec.ofNat 64 (8 * ((path m p (dAt m p (t + 1))).leaf.length - j) - 8) := by
    rw [hA.rdx, qsub8 (by omega_only [hj]) (by omega_only [hlb, hj])]
  have hzu := qzUpTo_succ ht
  have hr11 : ∀ v, v < 2 ^ 64 → lz (path m p (dAt m p (t + 1))) = v →
      (if (!CmpOp.apply .ult .W64 (st.data.regs.get64 .r11) (BitVec.ofNat 64 v)) = true then BitVec.ofNat 64 v
        else st.data.regs.get64 .r11) = BitVec.ofNat 64 (zUpTo m p (t + 1 + 1)) := fun v hv hlz => by
    rw [hA.r11, qmin_ite hz64 hv, hzu, hlz]
  have hzero : ∀ u, u < j + 1 → (path m p (dAt m p (t + 1))).leaf.getD j 0 = 0 →
      (path m p (dAt m p (t + 1))).leaf.getD u 0 = 0 := fun u hu h0 => by
    rcases Nat.lt_or_ge u j with h | h
    · exact hzs u h
    · rw [show u = j by omega]
      exact h0
  ok_split w234_ok with a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  walk_open hp w234 hwf hA.ip hm [rcx, rax, hq] [ht, hdl, hj, hlb] as st1 hm1 hc1 hpc1
  · -- a nonzero word, more leaves
    have hne := qne0 lw hc1.2.1
    have hz : lz (path m p (dAt m p (t + 1))) = j := qlz_stop _ j hzs hj hne
    have hn1 : t + 1 ≠ dN m p - 1 := by leaf_only hc1 [rcx, rax, hq] [ht, hdl, hj, hlb]
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a7
    have hww : writesWithin w234.S0 [] = true := by simp only [writesWithin, a7, List.all_nil]
    refine .done _ (.inr (.inl ⟨hpc1, hA.lt, by omega, (reg_of hm1 a3).trans (eval_ptr rfl 16), ?_,
      (keepR hm1 a1 (by simp)).trans rax, ?_,
      qzregs hm1 a1 (by simp) (by simp) (by simp) (by simp) (by simp) a5 a6 rfl hA.regs,
      Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hdv⟩))
    · rw [reg_of hm1 a2]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1) = _
      rw [rcx, addN]
    · rw [reg_of hm1 a4]
      show (if (!CmpOp.apply .ult .W64 (st.data.regs.get64 .r11) (st.data.regs.get64 .r8)) = true then
        st.data.regs.get64 .r8 else st.data.regs.get64 .r11) = _
      rw [hA.r8]
      exact hr11 j (by omega_only [hj, hlb]) hz
  · -- a nonzero word, the last leaf
    have hne := qne0 lw hc1.2.1
    have hz : lz (path m p (dAt m p (t + 1))) = j := qlz_stop _ j hzs hj hne
    have he : t + 1 = dN m p - 1 := by leaf_only hc1 [rcx, rax, hq] [ht, hdl, hj, hlb]
    have hdn : t + 1 + 1 = dN m p := by omega
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a7
    have hww : writesWithin w234.S0 [] = true := by simp only [writesWithin, a7, List.all_nil]
    refine .done _ (.inr (.inr ⟨hpc1, hA.lt, (reg_of hm1 a3).trans (eval_ptr rfl 16), ?_,
      qzregs hm1 a1 (by simp) (by simp) (by simp) (by simp) (by simp) a5 a6 rfl hA.regs,
      Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hdv⟩))
    rw [reg_of hm1 a4, ← qzUpTo_dN, ← hdn]
    show (if (!CmpOp.apply .ult .W64 (st.data.regs.get64 .r11) (st.data.regs.get64 .r8)) = true then
      st.data.regs.get64 .r8 else st.data.regs.get64 .r11) = _
    rw [hA.r8]
    exact hr11 j (by omega_only [hj, hlb]) hz
  · -- a zero word, more words
    have h0 := qeq0 lw hc1.2.1
    have hlt : j + 1 < (path m p (dAt m p (t + 1))).leaf.length := by
      leaf_only hc1 [rcx, rax, hq] [ht, hdl, hj, hlb]
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf b7
    have hww : writesWithin w234.S1 [] = true := by simp only [writesWithin, b7, List.all_nil]
    refine .done _ (.inl ⟨hpc1, hA.lt, ht, hlt, fun u hu => hzero u hu h0, (reg_of hm1 b3).trans (eval_ptr rfl 16),
      (keepR hm1 b1 (by simp)).trans hA.rsi, ?_, ?_, (keepR hm1 b1 (by simp)).trans hA.rdi,
      (keepR hm1 b1 (by simp)).trans rcx, (keepR hm1 b1 (by simp)).trans rax,
      (keepR hm1 b1 (by simp)).trans hA.r11,
      qzregs hm1 b1 (by simp) (by simp) (by simp) (by simp) (by simp) b5 b6 rfl hA.regs,
      Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hdv⟩)
    · rw [reg_of hm1 b4]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r8) (BitVec.ofNat 64 1) = _
      rw [hA.r8, addN]
    · rw [reg_of hm1 b2]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (st.data.regs.get64 .rdx) = _
      rw [hq]
      congr 1
      omega_only [hlt]
  · -- a zero word, the last, more leaves
    have h0 := qeq0 lw hc1.2.2.1
    have hlt : j + 1 = (path m p (dAt m p (t + 1))).leaf.length := by
      leaf_only hc1 [rcx, rax, hq] [ht, hdl, hj, hlb]
    have hn1 : t + 1 ≠ dN m p - 1 := by leaf_only hc1 [rcx, rax, hq] [ht, hdl, hj, hlb]
    have hz : lz (path m p (dAt m p (t + 1))) = (path m p (dAt m p (t + 1))).leaf.length :=
      qlz_all _ fun u hu => hzero u (by omega) h0
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf c9
    have hww : writesWithin w234.S2 [] = true := by simp only [writesWithin, c9, List.all_nil]
    refine .done _ (.inr (.inl ⟨hpc1, hA.lt, by omega, (reg_of hm1 c4).trans (eval_ptr rfl 16), ?_,
      (keepR hm1 c1 (by simp)).trans rax, ?_,
      qzregs hm1 c1 (by simp) (by simp) (by simp) (by simp) (by simp) c7 c8 rfl hA.regs,
      Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hdv⟩))
    · rw [reg_of hm1 c2]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1) = _
      rw [rcx, addN]
    · rw [reg_of hm1 c6]
      show (if (!CmpOp.apply .ult .W64 (st.data.regs.get64 .r11) (st.data.regs.get64 .rdi)) = true then
        st.data.regs.get64 .rdi else st.data.regs.get64 .r11) = _
      rw [hA.rdi]
      exact hr11 _ (by omega_only [hlb]) hz
  · -- a zero word, the last, the last leaf
    have h0 := qeq0 lw hc1.2.2.1
    have hlt : j + 1 = (path m p (dAt m p (t + 1))).leaf.length := by
      leaf_only hc1 [rcx, rax, hq] [ht, hdl, hj, hlb]
    have he : t + 1 = dN m p - 1 := by leaf_only hc1 [rcx, rax, hq] [ht, hdl, hj, hlb]
    have hdn : t + 1 + 1 = dN m p := by omega
    have hz : lz (path m p (dAt m p (t + 1))) = (path m p (dAt m p (t + 1))).leaf.length :=
      qlz_all _ fun u hu => hzero u (by omega) h0
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf c9
    have hww : writesWithin w234.S2 [] = true := by simp only [writesWithin, c9, List.all_nil]
    refine .done _ (.inr (.inr ⟨hpc1, hA.lt, (reg_of hm1 c4).trans (eval_ptr rfl 16), ?_,
      qzregs hm1 c1 (by simp) (by simp) (by simp) (by simp) (by simp) c7 c8 rfl hA.regs,
      Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hdv⟩))
    rw [reg_of hm1 c6, ← qzUpTo_dN, ← hdn]
    show (if (!CmpOp.apply .ult .W64 (st.data.regs.get64 .r11) (st.data.regs.get64 .rdi)) = true then
      st.data.regs.get64 .rdi else st.data.regs.get64 .r11) = _
    rw [hA.rdi]
    exact hr11 _ (by omega_only [hlb]) hz

end

end

end X86.Pilot.ToBytes
