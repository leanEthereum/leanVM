module

public import X86.Pilot.LeafBalanceL779c

/-!
# `prove_balance`: the tops popped (779 to 835, `L779`)

Walk `wL` (both inner loops unrolled) in the frame and the three tops, its six traps refuted (no level is empty, no
top is `None`), then `memcpy(frame 400, frame 672, 144)`; `popped` gives `A835`.
-/

namespace X86.Pilot.LeafBalanceLayer

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLW X86.Code.F.Leaf_prove_balance
open X86.Pilot.StackOpenDefs (at' psOf PsBytes)

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat}

/-- **The tops popped.** -/
theorem l779 (hK : 656 ≤ K) : L779 C I k K Kc Kg D := by
  intro hp hc m hpre al be point ls st a
  have hbd := a.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega) hbd
  have hB32 : (B m).toNat % 32 = 0 := by rw [g1]; omega
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  obtain ⟨n0, hn0, hl0, hc0, hk0, et0, tM0, tN0, tS0⟩ := topFacts a (t := 0) (by decide)
  obtain ⟨n1, hn1, hl1, hc1, hk1, et1, tM1, tN1, tS1⟩ := topFacts a (t := 1) (by decide)
  obtain ⟨n2, hn2, hl2, hc2, hk2, et2, tM2, tN2, tS2⟩ := topFacts a (t := 2) (by decide)
  have a01 := tops_apart a (t := 0) (t' := 1) (by decide) (by decide)
  have a02 := tops_apart a (t := 0) (t' := 2) (by decide) (by decide)
  have a12 := tops_apart a (t := 1) (t' := 2) (by decide) (by decide)
  have fS : (Stack K m).1.toNat ≤ (b0 m).toNat ∧ (b0 m).toNat + 2400 ≤ (Stack K m).1.toNat + (Stack K m).2 := by
    rw [e0, g4, g5]; omega
  have f0 := apart_in tS0 fS.1 fS.2
  have f1 := apart_in tS1 fS.1 fS.2
  have f2 := apart_in tS2 fS.1 fS.2
  let E := Env.ofMachine st.data [(b0 m, 2400), (topA st.data.dmem m 0, 48), (topA st.data.dmem m 1, 48),
    (topA st.data.dmem m 2, 48)] (fun _ => 0) (Host.addrOf (k + 835)).toBitVec
  have hwf : E.WF := by
    refine Env.wf_of ?_ ?_
    · exact ⟨⟨fM, fN⟩, ⟨tM0, tN0⟩, ⟨tM1, tN1⟩, ⟨tM2, tN2⟩, trivial⟩
    · exact List.pairwise_cons.mpr ⟨fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact f0.symm
        · exact f1.symm
        · exact f2.symm, List.pairwise_cons.mpr ⟨fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact a01
        · exact a02, List.pairwise_cons.mpr ⟨fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl
        exact a12, List.pairwise_singleton _ _⟩⟩⟩
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have e704 : b0 m + BitVec.ofNat 64 704 = fa m 672 := b0_off m (o := 704) (by decide)
  have hrsi : st.data.regs.get64 .rsi = b0 m + BitVec.ofNat 64 704 := a.rsi.trans e704.symm
  have ldF : ∀ o, 32 ≤ o → o + 8 ≤ 2400 → E.load 0 o 8 = word st.data.dmem (fa m (o - 32)) :=
      fun o h1 h2 => by
    rw [load_eq (r := 0) rfl fM h2, b0_off m h1]
  have hP : ∀ t < 3, E.load 0 (1768 + 24 * t) 8 = ptrAt st.data.dmem (fa m (1728 + 24 * t)) := fun t ht => by
    rw [ldF _ (by omega) (by omega)]; unfold ptrAt; rw [fa_add]; congr 2; omega
  have hL : ∀ t < 3, ∀ n, lenAt st.data.dmem (fa m (1728 + 24 * t)) = n + 1 →
      E.load 0 (1776 + 24 * t) 8 = BitVec.ofNat 64 (n + 1) := fun t ht n hn => by
    rw [ldF _ (by omega) (by omega)]
    have e : fa m (1776 + 24 * t - 32) = fa m (1728 + 24 * t) + BitVec.ofNat 64 16 := by
      rw [fa_add]; congr 1; omega
    rw [e]
    unfold lenAt at hn
    have := (word st.data.dmem (fa m (1728 + 24 * t) + BitVec.ofNat 64 16)).isLt
    apply BitVec.eq_of_toNat_eq
    rw [hn, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hb0 : ∀ r (hr : r < 3), E.base (r + 1) = topA st.data.dmem m r := fun r hr => by
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> exact Env.base_eq rfl
  have hel : ∀ t (ht : t < 3) n, lenAt st.data.dmem (fa m (1728 + 24 * t)) = n + 1 →
      n + 1 ≤ capAt st.data.dmem (fa m (1728 + 24 * t)) →
      capAt st.data.dmem (fa m (1728 + 24 * t)) * 48 < 2 ^ 63 →
      (elA t).eval E = E.base (t + 1) + BitVec.ofInt 64 0 ∧ (elB t).eval E = E.base (t + 1) + BitVec.ofInt 64 0 :=
    fun t ht n hn hc hk' => by
      have h := el_eval E t (hP t ht) (hL t ht n hn) (by omega) (by omega)
      rw [hb0 t ht, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      unfold topA
      rw [hn]
      exact h
  have hm : Match E SL st.data := by
    match_with using [SL] [hrsp, hrsi] [hal]
    · exact (hel 0 (by decide) n0 hl0 hc0 hk0).1
    · exact (hel 0 (by decide) n0 hl0 hc0 hk0).2
    · exact (hel 1 (by decide) n1 hl1 hc1 hk1).1
    · exact (hel 1 (by decide) n1 hl1 hc1 hk1).2
    · exact (hel 2 (by decide) n2 hl2 hc2 hk2).1
    · exact (hel 2 (by decide) n2 hl2 hc2 hk2).2
  -- the traps
  have hlen0 : ∀ t (ht : t < 3) n, lenAt st.data.dmem (fa m (1728 + 24 * t)) = n + 1 →
      (lenS t).eval E ≠ 0 := fun t ht n hn h0 => by
    have h := (hL t ht n hn)
    change E.load 0 (1776 + 24 * t) 8 = 0 at h0
    rw [h0] at h
    have := congrArg BitVec.toNat h
    have hw := (word st.data.dmem (fa m (1728 + 24 * t) + BitVec.ofNat 64 16)).isLt
    unfold lenAt at hn
    rw [BitVec.toNat_ofNat] at this
    simp at this
    omega
  have htopC : ∀ t (ht : t < 3) n, lenAt st.data.dmem (fa m (1728 + 24 * t)) = n + 1 →
      E.load (t + 1) 0 8 ≠ BitVec.ofNat 64 18446744073709551615 := fun t ht n hn h => by
    have hT := (a.lvs t ht).2.2 n (by have := (a.lvs t ht).2.1; omega)
    have htop : topA st.data.dmem m t = at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n) := by
      unfold topA; rw [hn, Nat.add_sub_cancel]
    rw [← htop] at hT
    have hcap := hT.1.capOk
    obtain ⟨-, -, -, -, -, -, tM, -⟩ := topFacts a ht
    have hld : E.load (t + 1) 0 8 = word st.data.dmem (topA st.data.dmem m t) := by
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;>
        exact (load_eq (r := _) rfl tM (by decide)).trans (by rw [BitVec.add_zero])
    rw [hld] at h
    unfold capAt at hcap
    rw [h] at hcap
    simp at hcap
  ok_split wL_ok with kp si dx di sp l24 l120 l160 l168 cp l1776 l1800 l1824 ww rg
  walk_open hp wL hwf a.pc hm [] [] as st1 hm1 hc1 hpc1
  · exact absurd (zeroS_of hc1.1) (hlen0 0 (by decide) n0 hl0)
  · exact absurd (negS_of hc1.1) (htopC 0 (by decide) n0 hl0)
  · exact absurd (zeroS_of hc1.1) (hlen0 1 (by decide) n1 hl1)
  · exact absurd (negS_of hc1.1) (htopC 1 (by decide) n1 hl1)
  · exact absurd (zeroS_of hc1.1) (hlen0 2 (by decide) n2 hl2)
  · exact absurd (negS_of hc1.1) (htopC 2 (by decide) n2 hl2)
  -- `memcpy(frame 400, frame 672, 144)`
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 24, 32), (0, 120, 128), (0, 160, 176), (0, 192, 216),
      (0, 704, 848), (0, 1776, 1784), (0, 1800, 1808), (0, 1824, 1832)]) := frR hm1 hwf ww (r := 0) rfl rfl
  have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24 := by reg_fast [] []
  have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
    rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
  have hdst : Memcpy.dst st1.data = fa m 400 := by
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 di]
    exact (eval_ptr (env := E) (r := 0) rfl 432).trans (b0_off m (by decide))
  have hsrc : Memcpy.src st1.data = fa m 672 := by
    show st1.data.regs.get64 .rsi = _
    rw [reg_of hm1 si]
    exact (eval_ptr (env := E) (r := 0) rfl 704).trans e704
  have hlen : Memcpy.len st1.data = 144 := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [reg_of hm1 dx]; rfl
  have hz : (Memcpy.zone st1.data).toNat = (B m).toNat - 48 := by
    unfold Memcpy.zone; rw [toNat_below (by omega), hs1]; omega
  have f400 := fa_toNat hpre (m := m) (o := 400) (by decide)
  have f672 := fa_toNat hpre (m := m) (o := 672) (by decide)
  obtain ⟨dM, dN⟩ := part_ok fM fN hk1 (b := fa m 400) (n := 144) (by omega) (by omega)
  obtain ⟨sM, sN⟩ := part_ok fM fN hk1 (b := fa m 672) (n := 144) (by omega) (by omega)
  obtain ⟨zM, zN⟩ := part_ok (stack_mapped hpre hbd) (LeafBalanceStepKit.stack_ok hpre).1 hk1
    (b := Memcpy.zone st1.data) (n := 48) (by rw [hz, g4]; omega) (by rw [hz, g4, g5]; omega)
  have hP : Memcpy.Pre st1.data := by
    refine ⟨by rw [hdst, hlen]; exact dM, by rw [hdst, hlen]; exact dN, by rw [hsrc, hlen]; exact sM,
      by rw [hsrc, hlen]; exact sN, by rw [hdst, hsrc, hlen]; unfold Apart; omega, zM, zN,
      by rw [hdst, hlen]; unfold Apart; rw [hz]; omega, by rw [hsrc, hlen]; unfold Apart; rw [hz]; omega,
      by omega, hm1.df.trans (hbd.df.trans hpre.stk.df)⟩
  -- what the walk leaves, as the entry's words
  have wS : ∀ o, 32 ≤ o → o + 8 ≤ 2400 →
      word st1.data.dmem (fa m (o - 32)) = (loadSym wL.S6.mem 0 o 8).eval E := fun o h1 h2 => by
    rw [← b0_off m h1]; exact hm1.word hwf (r := 0) (sz := 2400) (by rw [rg]; rfl) rfl h2
  have v88 : word st1.data.dmem (fa m 88) = word st.data.dmem (fa m 16) := by
    have := wS 120 (by decide) (by decide); rw [l120] at this; exact this.trans (ldF 48 (by decide) (by decide))
  have v128 : word st1.data.dmem (fa m 128) = reg st.data .r13 := by
    have := wS 160 (by decide) (by decide); rw [l160] at this; exact this
  obtain ⟨p1, -, -, -⟩ := a.pt
  have hlt : point.length < 2 ^ 64 := by have := (reg st.data .r12).isLt; omega
  have v136 : word st1.data.dmem (fa m 136) = BitVec.ofNat 64 (stepOf (muP I al be) point) := by
    have := wS 168 (by decide) (by decide)
    rw [l168] at this
    rw [this]
    have h12 : E.regs .r12 = BitVec.ofNat 64 point.length := by
      show st.data.regs.get64 .r12 = _
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, ← p1]
      exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
    have hw80 : word st.data.dmem (fa m 80) = BitVec.ofNat 64 (muP I al be % 2 ^ 64) := by
      refine (a.ws (80, BitVec.ofNat 64 (muP I al be)) (by simp)).trans ?_
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      omega
    obtain ⟨m80, -⟩ := part_ok fM fN (Kept.refl _) (b := fa m 80) (n := 8)
      (by rw [fa_toNat hpre (by decide)]; omega) (by rw [fa_toNat hpre (by decide)]; omega)
    have hmu : E.load 0 112 1 = BitVec.ofNat 64 ((muP I al be % 2 ^ 64) % 256) := by
      rw [load_eqN (r := 0) rfl fM (by decide), b0_off m (by decide)]
      exact wordN1_mod m80 (Nat.mod_lt _ (by decide)) hw80
    rw [stepS_eval E h12 hlt hmu]
    have hcd : (point.length = 0 ∧ muP I al be % 2 ^ 64 % 2 = 1) ↔ (point = [] ∧ muP I al be % 2 = 1) := by
      rw [List.length_eq_zero_iff]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    unfold stepOf
    simp only [hcd]
  have hsub : ∀ t < 3, (Sym.bin .sub .W64 (lenS t) (.lit 1)).eval E =
      word st.data.dmem (fa m (1744 + 24 * t)) - 1#64 := fun t ht => by
    show BinOp.apply .sub .W64 (E.load 0 (1776 + 24 * t) 8) (BitVec.ofNat 64 1) = _
    rw [ldF _ (by omega) (by omega), show 1776 + 24 * t - 32 = 1744 + 24 * t by omega]
    simp only [BinOp.apply, low_W64, ext_W64]
  have vlen : ∀ t < 3, word st1.data.dmem (fa m (1744 + 24 * t)) =
      word st.data.dmem (fa m (1744 + 24 * t)) - 1#64 := fun t ht => by
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
    · have := wS 1776 (by decide) (by decide); rw [l1776] at this; exact this.trans (hsub 0 (by decide))
    · have := wS 1800 (by decide) (by decide); rw [l1800] at this; exact this.trans (hsub 1 (by decide))
    · have := wS 1824 (by decide) (by decide); rw [l1824] at this; exact this.trans (hsub 2 (by decide))
  have hld : ∀ t < 3, ∀ o < 6, E.load (t + 1) (8 * o) 8 =
      word st.data.dmem (at' (topA st.data.dmem m t) (8 * o)) := fun t ht o ho => by
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
    · exact load_eq (r := 1) rfl tM0 (by omega)
    · exact load_eq (r := 2) rfl tM1 (by omega)
    · exact load_eq (r := 3) rfl tM2 (by omega)
  have vrow : ∀ t < 3, ∀ o < 6, word st1.data.dmem (fa m (672 + 48 * t + 8 * o)) =
      word st.data.dmem (at' (topA st.data.dmem m t) (8 * o)) := fun t ht o ho => by
    have h1 := List.all_eq_true.mp cp t (List.mem_range.mpr ht)
    have h2 := beq_iff_eq.mp (List.all_eq_true.mp h1 o (List.mem_range.mpr ho))
    have := wS (704 + 48 * t + 8 * o) (by omega) (by omega)
    rw [h2, show 704 + 48 * t + 8 * o - 32 = 672 + 48 * t + 8 * o by omega] at this
    exact this.trans (hld t ht o ho)
  refine call_leaf hpc1 hc.mc hP fun st2 hpc2 hsp2 hq => ?_
  exact .done _ (copyDone hpre hK a hf1 hk1 hs1 hsp1 (reg_all hm1 kp (q := .rbp) (by simp))
    (reg_all hm1 kp (q := .r12) (by simp)) (reg_all hm1 kp (q := .r14) (by simp)) hm1.df hdst hsrc hlen hpc2 hsp2 hq
    v88 v128 v136 vlen vrow)

end

end

end X86.Pilot.LeafBalanceLayer
