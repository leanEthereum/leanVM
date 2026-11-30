module

public import X86.Pilot.ToBytesLBytes
public import X86.Pilot.ToBytesLDedup
public import X86.Pilot.ToBytesWalksL3
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`: the dedup's scan

`scan`: from `A411 j`, `w411` compares node `j + 1`'s key with node `j`'s. A repeat: the dedup of the first `j + 2`
is the first `j + 1` (`ldedup_rep`), so the nodes' loop (`A430 0`, the repeat the last pair) or the compaction
(`A485 (j + 2)`). No repeat: the next node (`A411 (j + 1)`), or past the last pair the nodes are all of them
(`ldedup_norep`, `A430 0`; the leaf to the level's end needs a zero count and is refuted).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.ToBytesSort X86.Pilot.ToBytesSearch

@[expose] public section

theorem lb430_zero (m : MachineData) (p l : Nat) : b430 m p l 0 = b351 m p l := by
  simp [b430]

theorem les_len (m : MachineData) (p l : Nat) : (esOf m p l).length = dN m p := by
  simp [esOf, dN]

section
variable [AllocModel] [XHost]

/-- **The dedup's scan.** -/
theorem scan {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (p : Nat) (c q : BitVec 64) (l : Nat)
    (nb : BitVec 64) (j : Nat) (st : MachineState) (hA : A411 k m p c q l nb j st) : Eventually (stepX)
    (fun st' => A411 k m p c q l nb (j + 1) st' ∨ (∃ r, A485 k m p c q l nb r st') ∨
      A430 k m p c q l nb 0 st') st := by
  have hwin := hpre.win
  obtain ⟨hB, -, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  obtain ⟨fM0, -, -⟩ := frameT hwin (Kept.refl m.dmem)
  have hnb := hA.nbuf
  have hbf := hnb.buf
  have hnw := hbf.nw
  unfold NoWrap at hnw
  have hj := hA.hj
  have hes := les_len m p l
  have hph := hpre.phase p hA.lt
  have hdNle := ldN_le m p
  have hN := hph.le
  obtain ⟨jM, jN, -⟩ := hbf.slot (o := 40 * j) (l := 48) (by omega) (by decide)
  have a1 := hbf.apart (o := 40 * j) (l := 48) (by omega) (by decide) fM0 (by decide)
  unfold Apart at a1
  let E := Env.ofMachine st.data [(B G m, 288), (nb + BitVec.ofNat 64 (40 * j), 48)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨jM, jN⟩] [a1]
  have hm : Match E S411 st.data := by
    match_with using [S411] [hA.rsp, hA.regs.r13, hA.regs.r14] [hal]
    all_goals (show st.data.regs.get64 .r8 = _
               rw [hA.r8, Env.base_eq (b := nb + BitVec.ofNat 64 (40 * j)) (n := 48) rfl, BitVec.ofInt_ofNat,
                 BitVec.add_zero])
  have k0 : E.load 1 0 8 = BitVec.ofNat 64 ((esOf m p l).getD j (0, [])).1 := by
    rw [load_eq (r := 1) rfl jM (by decide), BitVec.add_zero]
    exact (hnb.el j (by omega)).key
  have k1 : E.load 1 40 8 = BitVec.ofNat 64 ((esOf m p l).getD (j + 1) (0, [])).1 := by
    rw [load_eq (r := 1) rfl jM (by decide), ← add_ofNat_add, show 40 * j + 40 = 40 * (j + 1) by omega]
    exact (hnb.el (j + 1) (by omega)).key
  have hx0 := les_key_lt hpre hA.lt l j
  have hx1 := les_key_lt hpre hA.lt l (j + 1)
  have heq : ∀ v, CmpOp.apply .eq .W64 (E.load 1 40 8) (E.load 1 0 8) = v →
      (((esOf m p l).getD (j + 1) (0, [])).1 = ((esOf m p l).getD j (0, [])).1 ↔ v = true) := fun v hv => by
    rw [← hv, ceq, k0, k1, lofNat_eq (by omega) (by omega)]
  -- the last pair: `dN ≤ j + 2`
  have hlast : ∀ v, (CmpOp.apply .ult .W64 (st.data.regs.get64 .rsi) (BinOp.apply .add .W64 (BitVec.ofNat 64 2)
      (st.data.regs.get64 .rdi)) || CmpOp.apply .eq .W64 (st.data.regs.get64 .rsi) (BinOp.apply .add .W64
      (BitVec.ofNat 64 2) (st.data.regs.get64 .rdi))) = v → (dN m p ≤ j + 2 ↔ v = true) := fun v hv => by
    rw [hA.rsi, hA.rdi, addN, cult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hv
    subst hv
    by_cases h : dN m p = 2 + j
    · rw [h, (ceq _ _).mpr rfl]
      simp only [Bool.or_true, iff_true]
      omega
    · have : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (dN m p)) (BitVec.ofNat 64 (2 + j)) = false := by
        cases hc : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (dN m p)) (BitVec.ofNat 64 (2 + j))
        · rfl
        · exact absurd ((lofNat_eq (by omega) (by omega)).mp ((ceq _ _).mp hc)) h
      rw [this, Bool.or_false, decide_eq_true_iff]
      omega
  have hpen : ∀ v, (!CmpOp.apply .eq .W64 (st.data.regs.get64 .rdx) (BinOp.apply .add .W64 (st.data.regs.get64 .rdi)
      (BitVec.ofNat 64 1))) = v → (dN m p - 1 = j + 1 ↔ v = false) := fun v hv => by
    rw [hA.rdx, hA.rdi, addN] at hv
    subst hv
    rw [Bool.not_eq_false', ceq, lofNat_eq (by omega) (by omega)]
  ok_split w411_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 b1 b2 b3 b4 b5 b6 b7 b8 b9 c1 c2 c3 c4 c5 c6 c7 c8 c9
    c10 c11 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  walk_open hp w411 hwf hA.ip hm [] [] as st1 hm1 hc1 hpc1
  · -- a repeat, the last pair
    have hrep := (heq true hc1.2.1).mpr rfl
    have hl2 : dN m p = j + 2 := by have := (hlast true hc1.1).mpr rfl; omega
    have hdd : nodesOf m p l = (esOf m p l).take (j + 1) := by
      rw [nodesOf_eq, ← ldedup_rep j _ (by omega) hA.nd hrep,
        List.take_of_length_le (show (esOf m p l).length ≤ j + 2 by omega)]
    have hlen : (nodesOf m p l).length = j + 1 := by rw [hdd, List.length_take]; omega
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a11
    have hww : writesWithin w411.S0 [] = true := by simp only [writesWithin, a11, List.all_nil]
    refine .done _ (.inr (.inr ⟨hpc1, hA.lt, hA.hl, by omega, (reg_of hm1 a6).trans (eval_ptr rfl 16),
      ⟨(reg_of hm1 a5).trans (hA.r12.trans (BitVec.add_zero nb).symm), ?_, ?_,
        (keepR hm1 a1 (by simp)).trans hA.r12⟩,
      ⟨(reg_of hm1 a8).trans (eval_ptr rfl 64), (reg_of hm1 a9).trans (eval_ptr rfl 120)⟩,
      by rw [lb430_zero]; exact Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hA.dv,
      ⟨hd ▸ hbf, by omega, Nat.le_refl _, fun t ht => by
        rw [hd, hdd, lgetD_take (by omega)]; exact hnb.el t (by omega), fun t h1 h2 => absurd h2 (by omega)⟩,
      hA.apQ⟩))
    · rw [reg_of hm1 a10]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BitVec.ofNat 64 1)) (BinOp.apply .mul .W64
        (BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 4)))
        (BitVec.ofNat 64 8)) = _
      rw [hA.r12, hA.rdi, addN, mulN, addN, mulN, hlen]
      simp only [BinOp.apply, low_W64, ext_W64]
      congr 2
      omega
    · rw [reg_of hm1 a3]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BitVec.ofNat 64 1) = _
      rw [hA.rdi, addN, hlen]
  · -- a repeat: the compaction from `j + 2`
    have hrep := (heq true hc1.2.1).mpr rfl
    have hl2 : j + 2 < dN m p := by
      have h := hc1.1
      have : ¬dN m p ≤ j + 2 := fun h' => absurd ((hlast _ h).mp h') (by decide)
      omega
    have hdd : dedupByKey Prod.fst ((esOf m p l).take (j + 2)) = (esOf m p l).take (j + 1) :=
      ldedup_rep j _ (by omega) hA.nd hrep
    have hlen : (dedupByKey Prod.fst ((esOf m p l).take (j + 2))).length = j + 1 := by
      rw [hdd, List.length_take]; omega
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf b8
    have hww : writesWithin w411.S1 [] = true := by simp only [writesWithin, b8, List.all_nil]
    refine .done _ (.inr (.inl ⟨j + 2, hpc1, hA.lt, hA.hl, hl2, by omega, by omega,
      (reg_of hm1 b4).trans (eval_ptr rfl 16),
      (keepR hm1 b1 (by simp)).trans (hA.rcx.trans (by rw [show 40 * j + 80 = 40 * (j + 2) by omega])), ?_,
      (keepR hm1 b1 (by simp)).trans (hA.rax.trans (by rw [show dN m p - 2 - j = dN m p - (j + 2) by omega])),
      (keepR hm1 b1 (by simp)).trans hA.r12,
      ⟨(reg_of hm1 b6).trans (eval_ptr rfl 64), (reg_of hm1 b7).trans (eval_ptr rfl 120)⟩,
      Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hA.dv,
      ⟨hd ▸ hbf, by omega, by omega, fun t ht => by
        rw [hd, hdd, lgetD_take (by omega)]; exact hnb.el t (by omega),
        fun t h1 h2 => by rw [hd]; exact hnb.el t (by omega)⟩, hA.apQ⟩))
    rw [reg_of hm1 b2]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BitVec.ofNat 64 1) = _
    rw [hA.rdi, addN, hlen]
  · -- no repeat: the next pair
    have hne : ((esOf m p l).getD (j + 1) (0, [])).1 ≠ ((esOf m p l).getD j (0, [])).1 := fun h =>
      absurd ((heq _ hc1.2.1).mp h) (by decide)
    have hl2 : j + 2 < dN m p := by
      have : ¬dN m p - 1 = j + 1 := fun h => absurd ((hpen _ hc1.1).mp h) (by decide)
      omega
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf c10
    have hww : writesWithin w411.S2 [] = true := by simp only [writesWithin, c10, List.all_nil]
    refine .done _ (.inl ⟨hpc1, hA.lt, hA.hl, by omega, fun t ht => ?_, (reg_of hm1 c5).trans (eval_ptr rfl 16),
      ?_, ?_, ?_, ?_, (keepR hm1 c1 (by simp)).trans hA.rdx, (keepR hm1 c1 (by simp)).trans hA.rsi,
      (keepR hm1 c1 (by simp)).trans hA.r12,
      ⟨(reg_of hm1 c8).trans (eval_ptr rfl 64), (reg_of hm1 c9).trans (eval_ptr rfl 120)⟩,
      Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hA.dv, hd ▸ hnb, hA.apQ⟩)
    · rcases Nat.lt_or_ge t j with h | h
      · exact hA.nd t h
      · rw [show t = j by omega]; exact hne
    · rw [reg_of hm1 c6]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 40) (st.data.regs.get64 .r8) = _
      rw [hA.r8, ladd40, show 40 * j + 40 = 40 * (j + 1) by omega]
    · rw [reg_of hm1 c4]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BitVec.ofNat 64 1) = _
      rw [hA.rdi, addN]
    · rw [reg_of hm1 c2]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1) = _
      rw [hA.rax, subN (by omega), show dN m p - 2 - j - 1 = dN m p - 2 - (j + 1) by omega]
    · rw [reg_of hm1 c3]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 40) (st.data.regs.get64 .rcx) = _
      rw [hA.rcx, ladd40, show 40 * j + 80 + 40 = 40 * (j + 1) + 80 by omega]
  · -- the level's end: a zero count, refuted
    exfalso
    have h0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rsi) (st.data.regs.get64 .rsi))
      (BitVec.ofNat 64 0) = true := hc1.1
    rw [tst0, hA.rsi] at h0
    have h1 : BitVec.ofNat 64 (dN m p) = BitVec.ofNat 64 0 := h0
    rw [lofNat_eq (by omega) (by decide)] at h1
    omega
  · -- no repeat at all
    have hne : ((esOf m p l).getD (j + 1) (0, [])).1 ≠ ((esOf m p l).getD j (0, [])).1 := fun h =>
      absurd ((heq _ hc1.2.2.1).mp h) (by decide)
    have hl2 : dN m p - 1 = j + 1 := (hpen _ hc1.2.1).mpr rfl
    have hdd : nodesOf m p l = esOf m p l := by
      rw [nodesOf_eq]
      refine ldedup_norep _ fun t ht => ?_
      rcases Nat.lt_or_ge t j with h | h
      · exact hA.nd t h
      · rw [show t = j by omega]; exact hne
    have hlen : (nodesOf m p l).length = dN m p := by rw [hdd, hes]
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf e13
    have hww : writesWithin w411.S4 [] = true := by simp only [writesWithin, e13, List.all_nil]
    refine .done _ (.inr (.inr ⟨hpc1, hA.lt, hA.hl, by omega, (reg_of hm1 e7).trans (eval_ptr rfl 16),
      ⟨(reg_of hm1 e6).trans (hA.r12.trans (BitVec.add_zero nb).symm), ?_,
        (reg_of hm1 e3).trans (hA.rsi.trans (by rw [hlen])), (keepR hm1 e1 (by simp)).trans hA.r12⟩,
      ⟨(reg_of hm1 e10).trans (eval_ptr rfl 64), (reg_of hm1 e11).trans (eval_ptr rfl 120)⟩,
      by rw [lb430_zero]; exact Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hA.dv,
      by rw [hdd, hd]; exact hnb, hA.apQ⟩))
    rw [reg_of hm1 e12]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
      (st.data.regs.get64 .rsi) (BinOp.apply .mul .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 4)))
      (BitVec.ofNat 64 8)) = _
    rw [hA.r12, hA.rsi, mulN, addN, mulN, hlen]
    simp only [BinOp.apply, low_W64, ext_W64]
    congr 2
    omega

end

end

end X86.Pilot.ToBytes
