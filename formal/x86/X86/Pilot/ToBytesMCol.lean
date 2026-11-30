module

public import X86.Pilot.ToBytesMKit
public import X86.Pilot.ToBytesLScan
public import X86.Pilot.ToBytesWalksM1
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`: a level's collection

`col`: from `A382 i`, `w382` writes distinct path `i`'s node of level `l` to slot `i` of `nodes` (its position shifted
by `shrx`, its sibling copied through the frame's scratch bytes): the next path (`A382 (i + 1)`), or past the last the
dedup's scan (`A411 0`) or, with one path, the nodes' loop (`A430 0`). The height's trap (`l` below the path's
siblings, `PathOk.height`) and the leaf to the level's end (a zero count) are refuted.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.ToBytesSort X86.Pilot.ToBytesSearch

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **A level's collection.** -/
theorem col {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (p : Nat) (c q : BitVec 64) (l : Nat)
    (nb : BitVec 64) (i : Nat) (st : MachineState) (hA : A382 k m p c q l nb i st) : Eventually (stepX)
    (fun st' => A382 k m p c q l nb (i + 1) st' ∨ A411 k m p c q l nb 0 st' ∨ A430 k m p c q l nb 0 st') st := by
  have hwin := hpre.win
  obtain ⟨hB, -, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  obtain ⟨fM0, -, -⟩ := frameT hwin (Kept.refl m.dmem)
  have hph := hpre.phase p hA.lt
  have hdNle := ldN_le m p
  have hN := hph.le
  have hN' : dN m p ≤ 256 := by omega
  have hi := hA.hi
  have hl := hA.hl
  have hht : heightOf m p ≤ 32 := hph.height
  have hdv := hA.dv
  have hcl : dN m p ≤ c.toNat := hdv.le
  have hc0 : c.toNat ≠ 0 := by omega
  have hqb := hdv.buf hc0
  have hqn := hqb.nw
  unfold NoWrap at hqn
  have hnb := hA.nbuf
  have hbf := hnb.buf
  have hnw := hbf.nw
  unfold NoWrap at hnw
  have hdj : dAt m p i < phN m p :=
    (((ins_spec (key := pkey m p) (phN m p)).2 _).mp (getD_mem (show i < (dIdx m p).length from hi))).1
  have hP := hph.paths _ hdj
  have h2 : Src m (pA m p (dAt m p i)) 56 := hP.src
  have hlenS : heightOf m p ≤ (pathAt m.dmem (pA m p (dAt m p i))).sibs.length := hP.height
  have hsN : (sibP m p (dAt m p i)).toNat + 32 * (pathAt m.dmem (pA m p (dAt m p i))).sibs.length ≤ 2 ^ 64 :=
    hP.sibs.nw
  have h3 : Src m (sibP m p (dAt m p i) + BitVec.ofNat 64 (32 * l)) 32 :=
    hP.sibs.part (o := 32 * l) (l := 32) (by omega) (by decide)
  have hidx := hP.idx
  -- the regions
  obtain ⟨jM, jN, -⟩ := hqb.slot (o := 8 * i) (l := 8) (by omega) (by decide)
  obtain ⟨nM, nN, -⟩ := hbf.slot (o := 40 * i) (l := 40) (by omega) (by decide)
  have p01 := hqb.apart (o := 8 * i) (l := 8) (by omega) (by decide) fM0 (by decide)
  obtain ⟨p02, -, -⟩ := h2.frame hwin (by decide)
  obtain ⟨p03, -, -⟩ := h3.frame hwin (by decide)
  have p04 := hbf.apart (o := 40 * i) (l := 40) (by omega) (by decide) fM0 (by decide)
  have p12 := hqb.apart (o := 8 * i) (l := 8) (by omega) (by decide) h2.map (by decide)
  have p13 := hqb.apart (o := 8 * i) (l := 8) (by omega) (by decide) h3.map (by decide)
  have p14 : Apart (q + BitVec.ofNat 64 (8 * i)) 8 (nb + BitVec.ofNat 64 (40 * i)) 40 := by
    have := hA.apQ hc0
    unfold Apart at this ⊢
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  have p23 : Apart (pA m p (dAt m p i)) 56 (sibP m p (dAt m p i) + BitVec.ofNat 64 (32 * l)) 32 := by
    have : Apart (sibP m p (dAt m p i)) (32 * (pathAt m.dmem (pA m p (dAt m p i))).sibs.length)
        (pA m p (dAt m p i)) 56 := hP.apS (by omega)
    unfold Apart at this ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have p24 := hbf.apart (o := 40 * i) (l := 40) (by omega) (by decide) h2.map (by decide)
  have p34 := hbf.apart (o := 40 * i) (l := 40) (by omega) (by decide) h3.map (by decide)
  unfold Apart at p01 p02 p03 p04 p12 p13 p14 p23 p24 p34
  let E := Env.ofMachine st.data [(B G m, 288), (q + BitVec.ofNat 64 (8 * i), 8), (pA m p (dAt m p i), 56),
    (sibP m p (dAt m p i) + BitVec.ofNat 64 (32 * l), 32), (nb + BitVec.ofNat 64 (40 * i), 40)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨fM, fN⟩, ⟨jM, jN⟩, ⟨h2.map.of_kept hk, h2.nw⟩, ⟨h3.map.of_kept hk, h3.nw⟩, ⟨nM, nN⟩]
      [p01, p02, p03, p04, p12, p13, p14, p23, p24, p34]
  have q0 : E.load 1 0 8 = pA m p (dAt m p i) := by
    rw [load_eq (r := 1) rfl jM (by decide), BitVec.add_zero]
    exact hdv.el i hi
  have l32 : E.load 2 32 8 = sibP m p (dAt m p i) := by
    rw [load_eq (r := 2) rfl (h2.map.of_kept hk) (by decide), h2.word hwin hM (by decide)]
    rfl
  have l40 : E.load 2 40 8 = BitVec.ofNat 64 (pathAt m.dmem (pA m p (dAt m p i))).sibs.length := by
    rw [load_eq (r := 2) rfl (h2.map.of_kept hk) (by decide), h2.word hwin hM (by decide)]
    simp only [pathAt, List.length_map, List.length_range]
    exact wN _
  have l48 : E.load 2 48 8 = BitVec.ofNat 64 (path m p (dAt m p i)).idx := by
    rw [load_eq (r := 2) rfl (h2.map.of_kept hk) (by decide), h2.word hwin hM (by decide)]
    exact wN _
  have hm : Match E S382 st.data := by
    match_with using [S382] [hA.rsp, hA.regs.r13, hA.regs.r14, q0] [hal]
    all_goals first
      | (show BinOp.apply .add .W64 (st.data.regs.get64 .r11) (BinOp.apply .mul .W64 (st.data.regs.get64 .rsi)
            (BitVec.ofNat 64 8)) = _
         rw [hA.r11, hA.rsi, mulN, Env.base_eq (b := q + BitVec.ofNat 64 (8 * i)) (n := 8) rfl, BitVec.ofInt_ofNat,
           BitVec.add_zero, Nat.mul_comm]
         simp only [BinOp.apply, low_W64, ext_W64])
      | (show E.load 1 0 8 = _
         rw [q0, Env.base_eq (b := pA m p (dAt m p i)) (n := 56) rfl, BitVec.ofInt_ofNat, BitVec.add_zero])
      | (show BinOp.apply .add .W64 (E.load 2 32 8) (BinOp.apply .shl .W64 (st.data.regs.get64 .r15)
            (BitVec.ofNat 64 5)) = _
         rw [l32, hA.r15, shlN (by omega), Env.base_eq (b := sibP m p (dAt m p i) + BitVec.ofNat 64 (32 * l))
           (n := 32) rfl, BitVec.ofInt_ofNat, BitVec.add_zero, show l * 2 ^ 5 = 32 * l from by rw [Nat.mul_comm]]
         simp only [BinOp.apply, low_W64, ext_W64])
      | (show st.data.regs.get64 .rdi = _
         rw [hA.rdi, Env.base_eq (b := nb + BitVec.ofNat 64 (40 * i)) (n := 40) rfl, BitVec.ofInt_ofNat,
           ← add_ofNat_add])
  -- node `i` written to slot `i`
  have hcol : ∀ (S : SState) (st1 : MachineState) (lim0 : List (Nat × Nat × Nat)), Match E S st1.data →
      limOk lim0 = true → wordsAvoid (ws382 m p c q nb) 0 288 lim0 = true → (∀ e ∈ lim0, e.1 = 0) →
      writesWithin S (lim0 ++ [(4, 0, 40)]) = true → S.regions = [288, 8, 56, 32, 40] →
      loadSym S.mem 4 0 8 = .bin .shr .W64 (.load 2 48 8) (.reg .rcx) → loadSym S.mem 4 8 8 = .load 3 0 8 →
      loadSym S.mem 4 16 8 = .load 3 8 8 → loadSym S.mem 4 24 8 = .load 3 16 8 →
      loadSym S.mem 4 32 8 = .load 3 24 8 →
      Mid G (ws382 m p c q nb) m (b351 m p l) st1.data ∧ DV m p c q (dIdx m p) st1.data.dmem ∧
        NB m nb (dN m p) ((esOf m p l).take (i + 1)) (dN m p) [] st1.data.dmem := by
    intro S st1 lim0 hm1 hl0 hav he0 hww hrg l0 l8 l16 l24 l32'
    have hf : SameOutside st.data.dmem st1.data.dmem _ := hm1.sameOutside_within hwf hww
    have hb4 : (nb + BitVec.ofNat 64 (40 * i)).toNat = nb.toNat + 40 * i := toNat_add_ofNat _ _ (by omega)
    obtain ⟨hM1, hb1, hdv1⟩ := mslot hwin hM hl0 hav hbf hf (fun x hx =>
      (mlimX rfl rfl he0 hx).imp id fun h => (inRange_iff hnw).mpr (by rw [hb4] at h; omega))
      (hm1.kept hwf) hm1.df hdv hA.apQ
    have hlt : ((esOf m p l).take i).length = i := by
      rw [List.length_take, Nat.min_eq_left (by simp only [esOf, List.length_map]; exact Nat.le_of_lt hi)]
    refine ⟨hM1, hdv1, ?_⟩
    rw [mtake_succ (by simp only [esOf, List.length_map]; exact hi)]
    refine mnb_push hnb (by omega) hf (fun t ht hne j hj hx => ?_) hb1 ?_
    · rw [hlt] at hne
      rcases mlimX rfl rfl he0 hx with ⟨e, he, h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨-, e1, e2, e3⟩ := limOk_mem hl0 he
        have := (inWinT hwin (q := nb + BitVec.ofNat 64 (40 * t) + BitVec.ofNat 64 j) (by omega) (by omega)
          (by omega)).2.1
        rw [← add_ofNat_add, hbf.fresh _ (by omega)] at this
        exact absurd this (by decide)
      · rw [hb4] at h1 h2
        rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at h1 h2
        omega
    · rw [hlt, mes_getD hi]
      obtain ⟨sM, -, -⟩ := hb1.slot (o := 40 * i) (l := 40) (by omega) (by decide)
      refine ⟨?_, ?_⟩
      · have h := hm1.word hwf (r := 4) (sz := 40) (b := nb + BitVec.ofNat 64 (40 * i)) (o := 0) (by rw [hrg]; rfl)
          rfl (by decide)
        rw [BitVec.add_zero, l0] at h
        rw [h]
        show BinOp.apply .shr .W64 (E.load 2 48 8) (st.data.regs.get64 .rcx) = _
        rw [l48, hA.rcx, mshrN (by have : (path m p (dAt m p i)).idx < 2 ^ 32 := hidx; omega) (by omega)]
        rfl
      · have hsib : (nodeOf m p l (dAt m p i)).2 =
            bytesOf m.dmem (sibP m p (dAt m p i) + BitVec.ofNat 64 (32 * l)) 32 := by
          simp only [nodeOf, path, pathAt]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by
            have := hlenS; simp only [pathAt, List.length_map, List.length_range] at this; omega)]
          rfl
        have hw : ∀ o, o ∈ [0, 8, 16, 24] →
            word st1.data.dmem (nb + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 8 + BitVec.ofNat 64 o) =
              word m.dmem (sibP m p (dAt m p i) + BitVec.ofNat 64 (32 * l) + BitVec.ofNat 64 o) := by
          intro o ho
          have ho' : o + 8 ≤ 32 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega
          have hlo : (loadSym S.mem 4 (8 + o) 8).eval E = E.load 3 o 8 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
            rcases ho with rfl | rfl | rfl | rfl
            · show (loadSym S.mem 4 8 8).eval E = _
              rw [l8]; rfl
            · show (loadSym S.mem 4 16 8).eval E = _
              rw [l16]; rfl
            · show (loadSym S.mem 4 24 8).eval E = _
              rw [l24]; rfl
            · show (loadSym S.mem 4 32 8).eval E = _
              rw [l32']; rfl
          have h := hm1.word hwf (r := 4) (sz := 40) (b := nb + BitVec.ofNat 64 (40 * i)) (o := 8 + o)
            (by rw [hrg]; rfl) rfl (by omega)
          rw [add_ofNat_add, hlo, load_eq (r := 3) rfl (h3.map.of_kept hk) ho', h3.word hwin hM ho'] at h
          exact h
        rw [hsib, bytes32 (sM.shift (o := 8) (by decide)), bytes32 h3.map]
        have e0 := hw 0 (by simp)
        simp only [BitVec.add_zero] at e0
        rw [e0, hw 8 (by simp), hw 16 (by simp), hw 24 (by simp)]
  have hr15E : E.regs .r15 = BitVec.ofNat 64 l := hA.r15
  have hrsiE : E.regs .rsi = BitVec.ofNat 64 i := hA.rsi
  have hr10E : E.regs .r10 = BitVec.ofNat 64 (dN m p) := hA.r10
  have hSl : (pathAt m.dmem (pA m p (dAt m p i))).sibs.length < 2 ^ 60 := by omega
  ok_split w382_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
    b15 b16 b17 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20
  walk_open hp w382 hwf hA.ip hm [hr15E, l40, hrsiE, hr10E] [hl, hht, hlenS, hSl, hi, hN'] as st1 hm1 hc1 hpc1
  · -- the next path
    have hne : i + 1 ≠ dN m p := by leaf_only hc1.1 [hrsiE, hr10E] [hi, hN']
    obtain ⟨hM1, hdv1, hnb1⟩ := hcol _ st1 [(0, 32, 64)] hm1 rfl rfl (by decide) a13 a14 a8 a9 a10 a11 a12
    refine .done _ (.inl ⟨hpc1, hA.lt, hl, by omega, (reg_of hm1 a4).trans (eval_ptr rfl 16),
      (keepR hm1 a1 (by simp)).trans hA.r12, (keepR hm1 a1 (by simp)).trans hA.r11,
      (keepR hm1 a1 (by simp)).trans hA.r10, ?_, ?_, ?_, (keepR hm1 a1 (by simp)).trans hA.rcx,
      (keepR hm1 a1 (by simp)).trans hA.r15, (keepR hm1 a1 (by simp)).trans hA.rbx,
      (keepR hm1 a1 (by simp)).trans hA.rbp,
      ⟨(reg_of hm1 a6).trans (eval_ptr rfl 64), (reg_of hm1 a7).trans (eval_ptr rfl 120)⟩, hM1, hdv1, hnb1,
      hA.apQ⟩)
    · rw [reg_of hm1 a2]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1) = _
      rw [hA.rsi, addN]
    · rw [reg_of hm1 a3]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 40) (st.data.regs.get64 .rdi) = _
      rw [hA.rdi, ladd40, show 40 * i + 8 + 40 = 40 * (i + 1) + 8 by omega]
    · rw [reg_of hm1 a5]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r8) (BitVec.ofNat 64 1) = _
      rw [hA.r8, mr8]
  · -- one path: the nodes' loop
    have h1 : i + 1 < 2 := by leaf_only hc1.2.1 [hrsiE] [hi, hN']
    have h2 : dN m p = i + 1 := by leaf_only hc1.2.2.1 [hrsiE, hr10E] [hi, hN']
    obtain ⟨hM1, hdv1, hnb1⟩ := hcol _ st1 [(0, 24, 64), (0, 72, 80), (0, 112, 120)] hm1 rfl rfl (by decide) b16 b17
      b11 b12 b13 b14 b15
    have hes : (esOf m p l).take (i + 1) = esOf m p l :=
      List.take_of_length_le (by simp only [esOf, List.length_map]; exact Nat.le_of_eq h2)
    have hnd : nodesOf m p l = esOf m p l := by
      rw [nodesOf_eq]
      exact ldedup_norep _ fun t ht => absurd ht (by simp only [esOf, List.length_map]; change ¬t + 1 < dN m p; omega)
    have hlen : (nodesOf m p l).length = i + 1 := by rw [hnd]; simp only [esOf, List.length_map]; exact h2
    have hW1 : ∀ o, o + 8 ≤ 288 → word st1.data.dmem (fa m o) = (loadSym w382.S3.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 288) (by rw [b17]; rfl) rfl ho
    have l208 : E.load 0 208 8 = BitVec.ofNat 64 (dN m p) := by
      rw [load_eq (r := 0) rfl fM (by decide)]
      exact hM.cf.word_at (o := 208) (v := BitVec.ofNat 64 (dN m p)) (by simp [ws382])
    have hM2 : Mid G (ws411 m p c q nb l) m (b351 m p l) st1.data := by
      refine Mid.sub (Mid.add (Mid.add (Mid.add hM1 (o := 24) (v := BitVec.ofNat 64 (40 * dN m p)) ?_)
        (o := 72) (v := BitVec.ofNat 64 (dN m p)) ?_) (o := 112) (v := BitVec.ofNat 64 (l + 1)) ?_) ?_
      · rw [hW1 24 (by decide), b10]; exact hA.rbp
      · rw [hW1 72 (by decide), b9]; exact l208
      · rw [hW1 112 (by decide), b8]; exact hA.rbx
      · intro x hx
        simp only [ws411, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with hx | hx | hx | hx
        · exact .inl (.inl (.inl hx))
        · exact .inl (.inl (.inr hx))
        · exact .inl (.inr hx)
        · exact .inr hx
    refine .done _ (.inr (.inr ⟨hpc1, hA.lt, hl, by omega, (reg_of hm1 b4).trans (eval_ptr rfl 16),
      ⟨(reg_of hm1 b3).trans (hA.r12.trans (BitVec.add_zero nb).symm), ?_, ?_,
        (keepR hm1 b1 (by simp)).trans hA.r12⟩,
      ⟨(reg_of hm1 b5).trans (eval_ptr rfl 64), (reg_of hm1 b6).trans (eval_ptr rfl 120)⟩,
      by rw [lb430_zero]; exact hM2, hdv1, by rw [hnd, ← hes]; exact hnb1, hA.apQ⟩))
    · rw [reg_of hm1 b7]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1)) (BinOp.apply .mul .W64
        (BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 4)))
        (BitVec.ofNat 64 8)) = _
      rw [hA.r12, hA.rsi, addN, mrow, hlen]
    · rw [reg_of hm1 b2]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1) = _
      rw [hA.rsi, addN, hlen]
  · -- more paths: the dedup's scan
    have h1 : ¬i + 1 < 2 := by leaf_only hc1.1 [hrsiE] [hi, hN']
    have h2 : dN m p = i + 1 := by leaf_only hc1.2.1 [hrsiE, hr10E] [hi, hN']
    obtain ⟨hM1, hdv1, hnb1⟩ := hcol _ st1 [(0, 24, 64), (0, 72, 80), (0, 112, 120)] hm1 rfl rfl (by decide) c19 c20
      c14 c15 c16 c17 c18
    have hes : (esOf m p l).take (i + 1) = esOf m p l :=
      List.take_of_length_le (by simp only [esOf, List.length_map]; exact Nat.le_of_eq h2)
    have hW1 : ∀ o, o + 8 ≤ 288 → word st1.data.dmem (fa m o) = (loadSym w382.S4.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 288) (by rw [c20]; rfl) rfl ho
    have l208 : E.load 0 208 8 = BitVec.ofNat 64 (dN m p) := by
      rw [load_eq (r := 0) rfl fM (by decide)]
      exact hM.cf.word_at (o := 208) (v := BitVec.ofNat 64 (dN m p)) (by simp [ws382])
    have hM2 : Mid G (ws411 m p c q nb l) m (b351 m p l) st1.data := by
      refine Mid.sub (Mid.add (Mid.add (Mid.add hM1 (o := 24) (v := BitVec.ofNat 64 (40 * dN m p)) ?_)
        (o := 72) (v := BitVec.ofNat 64 (dN m p)) ?_) (o := 112) (v := BitVec.ofNat 64 (l + 1)) ?_) ?_
      · rw [hW1 24 (by decide), c13]; exact hA.rbp
      · rw [hW1 72 (by decide), c12]; exact l208
      · rw [hW1 112 (by decide), c11]; exact hA.rbx
      · intro x hx
        simp only [ws411, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with hx | hx | hx | hx
        · exact .inl (.inl (.inl hx))
        · exact .inl (.inl (.inr hx))
        · exact .inl (.inr hx)
        · exact .inr hx
    refine .done _ (.inr (.inl ⟨hpc1, hA.lt, hl, by omega, fun t ht => absurd ht (Nat.not_lt_zero _),
      (reg_of hm1 c7).trans (eval_ptr rfl 16), (reg_of hm1 c8).trans (hA.r12.trans (BitVec.add_zero nb).symm),
      (reg_of hm1 c6).trans rfl, ?_, ?_, ?_, ?_, (keepR hm1 c1 (by simp)).trans hA.r12,
      ⟨(reg_of hm1 c9).trans (eval_ptr rfl 64), (reg_of hm1 c10).trans (eval_ptr rfl 120)⟩,
      hM2, hdv1, by rw [← hes]; exact hnb1, hA.apQ⟩))
    · rw [reg_of hm1 c2]
      show st.data.regs.get64 .r8 = _
      rw [hA.r8, msub1 (by omega), show dN m p - 2 - 0 = i - 1 by omega]
    · rw [reg_of hm1 c3]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 80) = _
      rw [hA.r12]
      simp only [BinOp.apply, low_W64, ext_W64]
    · rw [reg_of hm1 c4]
      show st.data.regs.get64 .rsi = _
      rw [hA.rsi, show dN m p - 1 = i by omega]
    · rw [reg_of hm1 c5]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1) = _
      rw [hA.rsi, addN, h2]

end

end

end X86.Pilot.ToBytes
