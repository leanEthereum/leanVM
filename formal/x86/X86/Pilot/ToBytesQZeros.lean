module

public import X86.Pilot.ToBytesQKit
public import X86.Pilot.ToBytesWalksQ1
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`: the first distinct leaf's zeros

`z0`: from `A191`, `w191` reads the first distinct path's leaf: empty, past it with no zeros (`A215`); else its loop
(`A203 0`). `tw0`: a word of it (`w203`): nonzero, its zeros end (`qlz_stop`); zero, the next word or, past the last,
all zeros (`qlz_all`). `z1`: from `A215`, `w215` saves the distinct paths' bytes and enters the other leaves' loop
(`A223 0`) or, with one distinct path, goes past the zeros (`A251`).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.ToBytesSort

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **The first distinct leaf.** -/
theorem z0 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (p : Nat) (c q : BitVec 64)
    (st : MachineState) (hA : A191 k m p c q st) : Eventually (stepX)
    (fun st' => A203 k m p c q 0 st' ∨ A215 k m p c q st') st := by
  have hwin := hpre.win
  obtain ⟨hB, -, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  obtain ⟨fM0, -, -⟩ := frameT hwin (Kept.refl m.dmem)
  have hph := hpre.phase p hA.lt
  have hdv := hA.dv
  have hd0 := qdN_pos hph.pos
  have hcl : dN m p ≤ c.toNat := hdv.le
  have hc0 : c.toNat ≠ 0 := by omega
  have hbuf := hdv.buf hc0
  obtain ⟨jM, jN, -⟩ := hbuf.slot (o := 0) (l := 8) (by omega_only [hc0]) (by decide)
  have a1 := hbuf.apart (o := 0) (l := 8) (by omega_only [hc0]) (by decide) fM0 (by decide)
  have hP := hph.paths _ (qdAt_lt hd0)
  have h2 : Src m (pA m p (dAt m p 0)) 24 := by
    have := hP.src.part (o := 0) (l := 24) (by decide) (by decide)
    rwa [BitVec.add_zero] at this
  have a12 := hbuf.apart (o := 0) (l := 8) (by omega_only [hc0]) (by decide) h2.map (by decide)
  rw [BitVec.add_zero] at jM jN a1 a12
  obtain ⟨a2, -, -⟩ := h2.frame hwin (by decide)
  unfold Apart at a1 a2 a12
  let E := Env.ofMachine st.data [(B G m, 288), (q, 8), (pA m p (dAt m p 0), 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨jM, jN⟩, ⟨h2.map.of_kept hk, h2.nw⟩] [a1, a2, a12]
  have q0 : E.load 1 0 8 = pA m p (dAt m p 0) := by
    rw [load_eq (r := 1) rfl jM (by decide), BitVec.add_zero]
    have := hdv.el 0 hd0
    rwa [Nat.mul_zero, BitVec.add_zero] at this
  have hm : Match E S191 st.data := by
    match_with using [S191] [hA.rsp, hA.r14, hA.r10] [hal]
  have hL : Src m (leafP m p (dAt m p 0)) (8 * (path m p (dAt m p 0)).leaf.length) := hP.leaf
  have hlb := qsrc_lt hL
  have l16 : E.load 2 16 8 = BitVec.ofNat 64 (path m p (dAt m p 0)).leaf.length := by
    rw [load_eq (r := 2) rfl (h2.map.of_kept hk) (by decide), h2.word hwin hM (by decide), qleaf_len]
    exact wN _
  have l8 : E.load 2 8 8 = leafP m p (dAt m p 0) := by
    rw [load_eq (r := 2) rfl (h2.map.of_kept hk) (by decide), h2.word hwin hM (by decide)]
    rfl
  ok_split w191_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  walk_open hp w191 hwf hA.ip hm [] [] as st1 hm1 hc1 hpc1
  · -- an empty leaf
    have h0 : (path m p (dAt m p 0)).leaf.length = 0 := by leaf_only hc1 [l16] [hlb]
    have hz : lz (path m p (dAt m p 0)) = 0 := by have := qlz_le (path m p (dAt m p 0)); omega
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a9
    have hww : writesWithin w191.S0 [] = true := by simp only [writesWithin, a9, List.all_nil]
    refine .done _ (.inr ⟨hpc1, hA.lt, (reg_of hm1 a5).trans (eval_ptr rfl 16),
      (reg_of hm1 a6).trans (by rw [hz]; rfl), ⟨(keepR hm1 a1 (by simp)).trans hA.r9,
      (keepR hm1 a1 (by simp)).trans hA.r10, (keepR hm1 a1 (by simp)).trans hA.r12,
      (keepR hm1 a1 (by simp)).trans hA.rbx, (reg_of hm1 a7).trans (eval_ptr rfl 32),
      (reg_of hm1 a8).trans (eval_ptr rfl 36), reg_of hm1 a4⟩, Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl,
      hd ▸ hdv⟩)
  · -- its loop
    have h0 : (path m p (dAt m p 0)).leaf.length ≠ 0 := by leaf_only hc1 [l16] [hlb]
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf b10
    have hww : writesWithin w191.S1 [] = true := by simp only [writesWithin, b10, List.all_nil]
    refine .done _ (.inl ⟨hpc1, hA.lt, by omega, fun u hu => absurd hu (Nat.not_lt_zero _),
      (reg_of hm1 b6).trans (eval_ptr rfl 16), (reg_of hm1 b3).trans l8, reg_of hm1 b7, ?_, ?_,
      ⟨(keepR hm1 b1 (by simp)).trans hA.r9, (keepR hm1 b1 (by simp)).trans hA.r10,
      (keepR hm1 b1 (by simp)).trans hA.r12, (keepR hm1 b1 (by simp)).trans hA.rbx,
      (reg_of hm1 b8).trans (eval_ptr rfl 32), (reg_of hm1 b9).trans (eval_ptr rfl 36), reg_of hm1 b5⟩,
      Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hdv⟩)
    · rw [reg_of hm1 b2]
      show BinOp.apply .shl .W64 (E.load 2 16 8) (BitVec.ofNat 64 3) = _
      rw [l16, shlN (by decide), Nat.sub_zero, Nat.mul_comm]
    · rw [reg_of hm1 b4]
      show BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (BinOp.apply .shl .W64
        (E.load 2 16 8) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 18446744073709551608)) (BitVec.ofNat 64 3))
        (BitVec.ofNat 64 1) = _
      rw [l16, qdec8 (by omega_only [h0]) hlb]

/-- **A word of the first distinct leaf.** -/
theorem tw0 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (p : Nat) (c q : BitVec 64) (j : Nat)
    (st : MachineState) (hA : A203 k m p c q j st) : Eventually (stepX)
    (fun st' => A203 k m p c q (j + 1) st' ∨ A215 k m p c q st') st := by
  have hwin := hpre.win
  obtain ⟨hB, -, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  have hph := hpre.phase p hA.lt
  have hdv := hA.dv
  have hd0 := qdN_pos hph.pos
  have hP := hph.paths _ (qdAt_lt hd0)
  have hj := hA.hj
  have hL : Src m (leafP m p (dAt m p 0)) (8 * (path m p (dAt m p 0)).leaf.length) := hP.leaf
  have hlb := qsrc_lt hL
  have h1 := hL.part (o := 8 * j) (l := 8) (by omega_only [hj]) (by decide)
  obtain ⟨a1, -, -⟩ := h1.frame hwin (by decide)
  unfold Apart at a1
  let E := Env.ofMachine st.data [(B G m, 288), (leafP m p (dAt m p 0) + BitVec.ofNat 64 (8 * j), 8)]
    (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨h1.map.of_kept hk, h1.nw⟩] [a1]
  have hm : Match E S203 st.data := by
    match_with using [S203] [hA.rsp, hA.regs.r13, hA.regs.r14] [hal]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BinOp.apply .mul .W64 (st.data.regs.get64 .r11)
      (BitVec.ofNat 64 8)) = _
    rw [hA.rcx, hA.r11, mulN, Env.base_eq (b := leafP m p (dAt m p 0) + BitVec.ofNat 64 (8 * j)) (n := 8) rfl,
      BitVec.ofInt_ofNat, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    congr 2
    omega
  have lw : (Sym.load 1 0 8).eval E = (path m p (dAt m p 0)).leaf.getD j 0 := by
    show E.load 1 0 8 = _
    rw [load_eq (r := 1) rfl (h1.map.of_kept hk) (by decide), BitVec.add_zero, hL.word hwin hM (by omega_only [hj]),
      qleaf_get hj]
  have hzs := hA.zs
  have hq : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (st.data.regs.get64 .rax) =
      BitVec.ofNat 64 (8 * ((path m p (dAt m p 0)).leaf.length - j) - 8) := by
    rw [hA.rax, qsub8 (by omega_only [hj]) (by omega_only [hlb, hj])]
  ok_split w203_ok with a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 b7 b8 c1 c2 c3 c4 c5 c6 c7 c8
  walk_open hp w203 hwf hA.ip hm [hq] [hj, hlb] as st1 hm1 hc1 hpc1
  · -- a nonzero word: the zeros end
    have hne := qne0 lw hc1.1
    have hz : lz (path m p (dAt m p 0)) = j := qlz_stop _ j hzs hj hne
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a5
    have hww : writesWithin w203.S0 [] = true := by simp only [writesWithin, a5, List.all_nil]
    refine .done _ (.inr ⟨hpc1, hA.lt, (reg_of hm1 a2).trans (eval_ptr rfl 16),
      (keepR hm1 a1 (by simp)).trans (hA.r11.trans (by rw [hz])), ⟨(keepR hm1 a1 (by simp)).trans hA.regs.r9,
      (keepR hm1 a1 (by simp)).trans hA.regs.r10, (keepR hm1 a1 (by simp)).trans hA.regs.r12,
      (keepR hm1 a1 (by simp)).trans hA.regs.rbx, (reg_of hm1 a3).trans (eval_ptr rfl 32),
      (reg_of hm1 a4).trans (eval_ptr rfl 36), (keepR hm1 a1 (by simp)).trans hA.regs.rbp⟩,
      Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hdv⟩)
  · -- a zero word, more words
    have h0 := qeq0 lw hc1.2.1
    have hlt : j + 1 < (path m p (dAt m p 0)).leaf.length := by leaf_only hc1 [hq] [hj, hlb]
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf b7
    have hww : writesWithin w203.S1 [] = true := by simp only [writesWithin, b7, List.all_nil]
    refine .done _ (.inl ⟨hpc1, hA.lt, hlt, fun u hu => ?_, (reg_of hm1 b3).trans (eval_ptr rfl 16),
      (keepR hm1 b1 (by simp)).trans hA.rcx, ?_, ?_, (keepR hm1 b1 (by simp)).trans hA.rdx,
      ⟨(keepR hm1 b1 (by simp)).trans hA.regs.r9, (keepR hm1 b1 (by simp)).trans hA.regs.r10,
      (keepR hm1 b1 (by simp)).trans hA.regs.r12, (keepR hm1 b1 (by simp)).trans hA.regs.rbx,
      (reg_of hm1 b5).trans (eval_ptr rfl 32), (reg_of hm1 b6).trans (eval_ptr rfl 36),
      (keepR hm1 b1 (by simp)).trans hA.regs.rbp⟩, Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hdv⟩)
    · rcases Nat.lt_or_ge u j with h | h
      · exact hzs u h
      · rw [show u = j by omega]
        exact h0
    · rw [reg_of hm1 b4]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r11) (BitVec.ofNat 64 1) = _
      rw [hA.r11, addN]
    · rw [reg_of hm1 b2]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (st.data.regs.get64 .rax) = _
      rw [hq]
      congr 1
      omega_only [hlt]
  · -- a zero word, the last: all zeros
    have h0 := qeq0 lw hc1.2.1
    have hlt : j + 1 = (path m p (dAt m p 0)).leaf.length := by leaf_only hc1 [hq] [hj, hlb]
    have hz : lz (path m p (dAt m p 0)) = (path m p (dAt m p 0)).leaf.length := by
      refine qlz_all _ fun u hu => ?_
      rcases Nat.lt_or_ge u j with h | h
      · exact hzs u h
      · rw [show u = j by omega]
        exact h0
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf c7
    have hww : writesWithin w203.S2 [] = true := by simp only [writesWithin, c7, List.all_nil]
    refine .done _ (.inr ⟨hpc1, hA.lt, (reg_of hm1 c3).trans (eval_ptr rfl 16), ?_,
      ⟨(keepR hm1 c1 (by simp)).trans hA.regs.r9, (keepR hm1 c1 (by simp)).trans hA.regs.r10,
      (keepR hm1 c1 (by simp)).trans hA.regs.r12, (keepR hm1 c1 (by simp)).trans hA.regs.rbx,
      (reg_of hm1 c5).trans (eval_ptr rfl 32), (reg_of hm1 c6).trans (eval_ptr rfl 36),
      (keepR hm1 c1 (by simp)).trans hA.regs.rbp⟩, Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hdv⟩)
    rw [reg_of hm1 c4, hz]
    exact hA.rdx

/-- **Past the first distinct leaf.** -/
theorem z1 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (p : Nat) (c q : BitVec 64)
    (st : MachineState) (hA : A215 k m p c q st) : Eventually (stepX)
    (fun st' => A223 k m p c q 0 st' ∨ A251 k m p c q st') st := by
  have hwin := hpre.win
  obtain ⟨hB, -, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  have hph := hpre.phase p hA.lt
  have hdv := hA.dv
  have hd0 := qdN_pos hph.pos
  have hdl : dN m p < 2 ^ 60 := hdv.lenLt
  let E := Env.ofMachine st.data [(B G m, 288)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hm : Match E S215 st.data := by
    match_with using [S215] [hA.rsp, hA.regs.r13, hA.regs.r14] [hal]
  have r9 := hA.regs.r9
  have hz1 := qzUpTo_one hd0
  have w192 : ∀ {S : SState} {st1 : MachineState}, Match E S st1.data → (∀ o, o + 8 ≤ 288 →
      word st1.data.dmem (fa m o) = (loadSym S.mem 0 o 8).eval E) →
      loadSym S.mem 0 192 8 = .bin .mul .W64 (.reg .r9) (.lit 8) →
      word st1.data.dmem (B G m + BitVec.ofNat 64 192) = BitVec.ofNat 64 (8 * dN m p) := by
    intro S st1 _ hW h
    rw [show B G m + BitVec.ofNat 64 192 = fa m 192 from rfl, hW 192 (by decide), h]
    show BinOp.apply .mul .W64 (st.data.regs.get64 .r9) (BitVec.ofNat 64 8) = _
    rw [r9, mulN, Nat.mul_comm]
  ok_split w215_ok with a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8 b9
  walk_open hp w215 hwf hA.ip hm [r9] [hdl] as st1 hm1 hc1 hpc1
  · -- one distinct path
    have h1 : dN m p = 1 := by leaf_only hc1 [r9] [hdl]
    have hM1 := Mid.walk0 hwin hM hm1 hwf a7 rfl rfl rfl
    have hw := w192 hm1 (fun o ho => hm1.word hwf (r := 0) (sz := 288) (by rw [a8]; rfl) rfl ho) a6
    refine .done _ (.inr ⟨hpc1, hA.lt, (reg_of hm1 a3).trans (eval_ptr rfl 16), ?_,
      ⟨(keepR hm1 a1 (by simp)).trans hA.regs.r9, (keepR hm1 a1 (by simp)).trans hA.regs.r10,
      (keepR hm1 a1 (by simp)).trans hA.regs.r12, (keepR hm1 a1 (by simp)).trans hA.regs.rbx,
      (reg_of hm1 a4).trans (eval_ptr rfl 32), (reg_of hm1 a5).trans (eval_ptr rfl 36),
      (keepR hm1 a1 (by simp)).trans hA.regs.rbp⟩, Mid.add hM1 hw, ?_⟩)
    · rw [keepR hm1 a1 (by simp), ← qzUpTo_dN, h1, hz1]
      exact hA.r11
    · exact qdv_walk0 hwin hM hm1 hwf a7 rfl rfl hdv
  · -- the other leaves' loop
    have h1 : dN m p ≠ 1 := by leaf_only hc1 [r9] [hdl]
    have hM1 := Mid.walk0 hwin hM hm1 hwf b8 rfl rfl rfl
    have hw := w192 hm1 (fun o ho => hm1.word hwf (r := 0) (sz := 288) (by rw [b9]; rfl) rfl ho) b7
    refine .done _ (.inl ⟨hpc1, hA.lt, by omega, (reg_of hm1 b4).trans (eval_ptr rfl 16), reg_of hm1 b3, ?_, ?_,
      ⟨(keepR hm1 b1 (by simp)).trans hA.regs.r9, (keepR hm1 b1 (by simp)).trans hA.regs.r10,
      (keepR hm1 b1 (by simp)).trans hA.regs.r12, (keepR hm1 b1 (by simp)).trans hA.regs.rbx,
      (reg_of hm1 b5).trans (eval_ptr rfl 32), (reg_of hm1 b6).trans (eval_ptr rfl 36),
      (keepR hm1 b1 (by simp)).trans hA.regs.rbp⟩, Mid.add hM1 hw, ?_⟩)
    · rw [reg_of hm1 b2]
      show BinOp.apply .shr .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608)
        (BinOp.apply .mul .W64 (st.data.regs.get64 .r9) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 3) = _
      rw [r9, qdec8' (by omega_only [hd0]) (by omega_only [hdl])]
    · rw [keepR hm1 b1 (by simp)]
      show _ = BitVec.ofNat 64 (zUpTo m p 1)
      rw [hz1]
      exact hA.r11
    · exact qdv_walk0 hwin hM hm1 hwf b8 rfl rfl hdv

end

end

end X86.Pilot.ToBytes
