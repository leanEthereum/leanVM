module

public import X86.Pilot.NodeAggSort3
import all X86.Pilot.NodeAggWalksSort
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: the sort check's byte loop (`wT198`)

`step198`: at byte `32 h + b` of pair `t` (never 64: the claims differ, `cmp_at`), the bytes equal: the next byte or
half; they differ: in order (`cmp_at`), so pair `t + 1` next. The error exits are stuck leaves refuted by `cmp_at`.
-/

namespace X86.Pilot.NodeAggSort

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc : Nat} {m : MachineData}

omit [XHost] [AllocModel] in
theorem addr_eq (P : BitVec 64) {a b c : Nat} (h : a + b = c) :
    P + BitVec.ofNat 64 a + BitVec.ofNat 64 b = P + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

/-- List `s`'s claims block: mapped, not wrapping, apart from the frame. -/
theorem claims_blk (hpre : Pre K Kc F m) {j : Nat} {d0 : MachineData} (hI : ISort m j d0) (hj : j < nCh m) {s : Nat}
    (hs : s = 0 ∨ s = 24) (h2 : 2 ≤ cN m d0 j s) :
    Mapped d0.dmem (cP m d0 j s) (64 * cN m d0 j s) ∧ NoWrap (cP m d0 j s) (64 * cN m d0 j s) ∧
      Apart (cP m d0 j s) (64 * cN m d0 j s) (R0 m) 1424 := by
  have hs' : s ∈ [0, 24] := by rcases hs with rfl | rfl <;> simp
  have hv : VecAt d0.dmem (lvA (Lp m d0) j s) 64 := (hI.2.2.ls.vec j hj s hs').1
  have hcl : capAt d0.dmem (lvA (Lp m d0) j s) = lenAt d0.dmem (lvA (Lp m d0) j s) := (hI.2.2.ls.vec j hj s hs').2
  have hc0 : capAt d0.dmem (lvA (Lp m d0) j s) ≠ 0 := by unfold cN at h2; omega
  obtain ⟨-, -, hmap, hnw, -, -⟩ := hv.own hc0
  have hfr0 := hI.2.2.ls.new (blkR d0.dmem (lvA (Lp m d0) j s) 64)
    (mem_lBlks.mpr ⟨j, hj, by rcases hs with rfl | rfl <;> first | exact .inl rfl | exact .inr rfl⟩)
  have he : capAt d0.dmem (lvA (Lp m d0) j s) * 64 = 64 * cN m d0 j s := by unfold cN; rw [hcl]; omega
  have hfr : ∀ t < 64 * cN m d0 j s, m.dmem.get? (cP m d0 j s + BitVec.ofNat 64 t) = none := fun t ht =>
    hfr0 t (by simp only [blkR, blkAt, hc0, ite_false]; omega)
  rw [he] at hmap hnw
  exact ⟨hmap, hnw, apart_fresh hfr (r0_map hpre (Kept.refl m.dmem)).1 hnw (by omega) (by decide)⟩

/-- **A byte of the compare** (`wT198`). -/
theorem step198 (hp : Placed code k) (hpre : Pre K Kc F m) {j : Nat} {d0 : MachineData} {s t h b : Nat}
    {st : MachineState} (hA : A198 k K m j d0 s t h b st) :
    Eventually stepX (fun st' => A198 k K m j d0 s t h (b + 1) st' ∨
      (h = 0 ∧ b = 32 ∧ A198 k K m j d0 s t 1 0 st') ∨ A187 k K m j d0 s (t + 1) st') st := by
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hbs := hA.bs
  have hB := hbs.bd
  have hj := hbs.lt
  have hI := hbs.inv
  have htl := hA.tl
  have hhl := hA.hl
  have hbl := hA.bl
  have hlt : 32 * h + b < 64 := by
    have := (cmp_at hpre hI hj hA.s2 htl (by omega_only [hhl, hbl]) hA.eq).1; omega_only [this]
  obtain ⟨cmap, cnw, cap⟩ := claims_blk hpre hI hj hA.s2 (by omega_only [htl])
  unfold NoWrap at cnw
  unfold Apart at cap
  have hR := r0_map hpre hB.ko
  have hal := hpre.al
  have hB1 : (cP m d0 j s + BitVec.ofNat 64 (64 * t + 32 * h + b)).toNat =
      (cP m d0 j s).toNat + (64 * t + 32 * h + b) :=
    toNat_add_ofNat _ _ (by omega_only [cnw, htl, hlt])
  have hL1 := part_ok (d := st.data.dmem) cmap (by unfold NoWrap; omega_only [cnw])
    (by rw [hbs.mem]; exact Kept.refl _) (b := cP m d0 j s + BitVec.ofNat 64 (64 * t + 32 * h + b)) (n := 65)
    (by omega_only [hB1]) (by omega_only [hB1, htl, hlt])
  let E := Env.ofMachine st.data [(R0 m, 1424), (cP m d0 j s + BitVec.ofNat 64 (64 * t + 32 * h + b), 65)]
    (fun _ => 0) (Host.addrOf (k + 198)).toBitVec
  have hwf : E.WF := by env_with [hR, hL1] [h1, h2, h3, hr, cap, cnw, hB1, htl, hlt]
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have hr9 := hA.r9
  have hr10 := hA.r10
  have hr11 := hA.r11
  have hm : Match E T198 st.data := by
    match_with using [T198] [hrsp] [hr, hal, h1, h2]
    rw [Env.base_eq (b := cP m d0 j s + BitVec.ofNat 64 (64 * t + 32 * h + b)) (n := 65) rfl]
    simp only [BitVec.ofInt_ofNat]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r9) (st.data.regs.get64 .r11) = _
    rw [hr9, hr11]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [addr_eq _ rfl, addr_eq _ (by omega_only [] : 64 * t + 32 * h + b + 64 = 64 * (t + 1) + 32 * h + b)]
  have hmem : st.data.dmem = d0.dmem := hbs.mem
  have hb0 : E.load 1 0 1 = BitVec.ofNat 64 (cB m d0 j s t (32 * h + b)).toNat := by
    have e := eval_load1 (m := st.data) (vars := fun _ => 0) (ret := (Host.addrOf (k + 198)).toBitVec)
      (R := [(R0 m, 1424), (cP m d0 j s + BitVec.ofNat 64 (64 * t + 32 * h + b), 65)]) (r := 1) rfl 0
    refine e.trans ?_
    rw [hmem, addr_eq _ (rfl : 64 * t + 32 * h + b + 0 = _), cB, addr_eq _ (by omega_only [] :
      64 * t + (32 * h + b) = 64 * t + 32 * h + b), Nat.add_zero]
  have hb64 : E.load 1 64 1 = BitVec.ofNat 64 (cB m d0 j s (t + 1) (32 * h + b)).toNat := by
    have e := eval_load1 (m := st.data) (vars := fun _ => 0) (ret := (Host.addrOf (k + 198)).toBitVec)
      (R := [(R0 m, 1424), (cP m d0 j s + BitVec.ofNat 64 (64 * t + 32 * h + b), 65)]) (r := 1) rfl 64
    refine e.trans ?_
    rw [hmem, addr_eq _ (rfl : 64 * t + 32 * h + b + 64 = _), cB, addr_eq _ (by omega_only [] :
      64 * (t + 1) + (32 * h + b) = 64 * t + 32 * h + b + 64)]
  ok_split wT198_ok with k1 r91 r101 r111 sp1 m1 k2 r112 sp2 m2 k3 di3 r113 sp3 m3
  walk_open hp wT198 hwf hA.pc hm [hr10, hr11] [hhl, hbl, hlt] as st1 hm1 hc1 hpc1
  · -- the half's end: the next half
    have hh0 : h = 0 ∧ b = 32 := by leaf_only hc1 [hr10, hr11] [hhl, hbl, hlt]
    obtain ⟨rfl, rfl⟩ := hh0
    have hsp1 : rspOf st1.data = rspOf st.data := (reg_of hm1 sp1).trans ((eval_ptr rfl 32).trans hrsp.symm)
    refine .done _ (.inr (.inl ⟨rfl, rfl, hpc1, hbs.next (hm1.dmem_eq hwf m1) hsp1 hm1.df fun q hq => reg_all hm1 k1
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp), hA.s2,
      (reg_all hm1 k1 (q := .rsi) (by simp)).trans hA.rsi, htl, (reg_all hm1 k1 (q := .r8) (by simp)).trans hA.r8,
      (reg_all hm1 k1 (q := .rdi) (by simp)).trans hA.rdi, by omega, by omega, ?_, ?_, ?_, hA.eq⟩))
    · rw [reg_of hm1 r91]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (st.data.regs.get64 .r9) = _
      rw [hr9]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, addr_eq _ rfl]
    · rw [reg_of hm1 r101]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r10) (BitVec.ofNat 64 1) = _
      rw [hr10, addN]
    · rw [reg_of hm1 r111]; rfl
  · -- equal bytes: the next byte
    have he : cB m d0 j s t (32 * h + b) = cB m d0 j s (t + 1) (32 * h + b) := by
      have a := hc1.1
      simp only [SBool.eval, Sym.eval] at a
      rw [hb0, hb64, beq8m, decide_eq_true_eq] at a
      exact a
    have hb32 : b ≠ 32 := by
      have c := hc1.2.1
      simp only [SBool.eval, Sym.eval, eqN, decide_eq_false_iff_not] at c
      rw [show E.regs .r11 = st.data.regs.get64 .r11 from rfl, hr11, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at c
      omega_only [c, hbl]
    have hsp1 : rspOf st1.data = rspOf st.data := (reg_of hm1 sp2).trans ((eval_ptr rfl 32).trans hrsp.symm)
    refine .done _ (.inl ⟨hpc1, hbs.next (hm1.dmem_eq hwf m2) hsp1 hm1.df fun q hq => reg_all hm1 k2
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp), hA.s2,
      (reg_all hm1 k2 (q := .rsi) (by simp)).trans hA.rsi, htl, (reg_all hm1 k2 (q := .r8) (by simp)).trans hA.r8,
      (reg_all hm1 k2 (q := .rdi) (by simp)).trans hA.rdi, hhl, by omega,
      (reg_all hm1 k2 (q := .r9) (by simp)).trans hr9, (reg_all hm1 k2 (q := .r10) (by simp)).trans hr10, ?_,
      fun i hi => ?_⟩)
    · rw [reg_of hm1 r112]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r11) (BitVec.ofNat 64 1) = _
      rw [hr11, addN]
    · rcases Nat.lt_or_ge i (32 * h + b) with hi' | hi'
      · exact hA.eq i hi'
      · rw [show i = 32 * h + b by omega]; exact he
  · -- differing bytes in order: the next pair
    have hsp1 : rspOf st1.data = rspOf st.data := (reg_of hm1 sp3).trans ((eval_ptr rfl 32).trans hrsp.symm)
    refine .done _ (.inr (.inr ⟨hpc1, hbs.next (hm1.dmem_eq hwf m3) hsp1 hm1.df fun q hq => reg_all hm1 k3
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp), hA.s2,
      (reg_all hm1 k3 (q := .rsi) (by simp)).trans hA.rsi, ?_, ?_, .inl htl⟩))
    · rw [reg_of hm1 di3]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (st.data.regs.get64 .rdi) = _
      rw [hA.rdi]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, addr_eq _ (by omega_only [] : 64 * (t + 1) + 64 = 64 * (t + 1 + 1))]
    · rw [(reg_all hm1 k3 (q := .r8) (by simp)).trans hA.r8, Nat.sub_sub]
  · -- differing bytes out of order: refuted
    exfalso
    have a := hc1.1
    have c := hc1.2.1
    simp only [SBool.eval, Sym.eval] at a c
    rw [hb0, hb64, bult8m, decide_eq_false_iff_not] at a
    rw [hb0, hb64, beq8m, decide_eq_false_iff_not] at c
    exact a ((cmp_at hpre hI hj hA.s2 htl (by omega_only [hlt]) hA.eq).2 c)

end

end X86.Pilot.NodeAggSort
