module

public import X86.Pilot.EqSumsExitKit
public meta import X86.Code.F.Multilinear_eq_sums
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: `free(slots)` and `free(lo)`

`s184Ok`: walk `w184` (the slots' capacity `blocks`, not zero: the skip refuted) to `free(a)`, then `A189`.
`s199Ok`: walk `w199` (`lo`'s capacity not zero) to `free(lo)`, then `A204`.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums

@[expose] public section

section
variable [AllocModel]

/-- A block's bytes were not data memory at the entry. -/
theorem pinB {m : MachineData} {d : DataMem} {p : BitVec 64} {n : Nat} (hb : Bk m d p n) :
    ∀ q, InRange p n q → m.dmem.get? q = none := fun q h => by
  obtain ⟨j, hj, rfl⟩ := X86.Pilot.DispatchAlloc.inRange_rep h
  exact hb.none hj

omit [AllocModel] in
/-- The output's header through a change that misses it. -/
theorem Out.keep {m : MachineData} {d d' : DataMem} {s : BitVec 64} (h : Out m d s) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hx : ∀ j < 24, ¬X (outOf m + BitVec.ofNat 64 j)) : Out m d' s := by
  have h0 := word_keep hf hx (o := 0) (by decide)
  rw [add0] at h0
  exact ⟨h0.trans h.1, (word_keep hf hx (o := 8) (by decide)).trans h.2.1,
    (word_keep hf hx (o := 16) (by decide)).trans h.2.2⟩

end

section
variable [XHost] [AllocModel]

/-- **`free(slots)`**: walk `w184` and the call. -/
theorem s184Ok {D k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) :
    S184 D k := by
  intro m hpre lo hi a s st hA
  have hF := hA.fin
  have hs := hpre.stk
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have hBm := frameM hs hF.fm.cf.kept
  have hal := hpre.al
  have e := fr_eq D
  let E := Env.ofMachine st.data [(B m, 336)] (fun _ => 0) (Host.addrOf (k + 189)).toBitVec
  have hwf : E.WF := by env_with [hBm] [hB, hW, hsp, hr8, e]
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 16 := hA.rsp
  have hm : Match E EqSumsWalks.S184 st.data := by match_with using [EqSumsWalks.S184] [hrsp] [hB, hal, hsp, e]
  have l40 : E.load 0 40 8 = n64 (bk m) :=
    (load_eq (r := 0) rfl hBm.1 (by decide)).trans (hA.w (40, n64 (bk m)) (by simp [L88]))
  have l16 : E.load 0 16 8 = a := (load_eq (r := 0) rfl hBm.1 (by decide)).trans (hA.w (16, a) (by simp [L134]))
  ok_split w184_ok with hcs0 hk0 hsp0 hmem0 hrg0 hcs1 hk1 hdi1 hsp1 hra1 hww1 hrg1
  walk_open hp w184 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h : CmpOp.apply .eq .W64 (E.load 0 40 8) (BitVec.ofNat 64 0) = true := hc1.1
    rw [l40, n64, cmp0 (bk_pos m) (by have := bk_le m; omega)] at h
    exact absurd h (by decide)
  · have hfm1 := fm_walk hs hF.fm hm1 hwf hww1 rfl (by simp [wordsAvoid, ws]) (by decide) (by decide)
    obtain ⟨hf1, hlv1⟩ := walk_fr hs hm1 hwf hww1 rfl (by decide) (by decide)
    have hkm1 := hm1.kept hwf
    have ht1 := hF.tabs.keepX hf1 hkm1 (fun q _ => hlv1 q) (fun i hi => hF.tabs.lB.notW hs hi)
      (fun i hi => hF.tabs.hB.notW hs hi)
    have hab1 := hA.ab.keepX hkm1 (fun q _ => hlv1 q)
    have hsb1 : 0 < cN m → Bk m st1.data.dmem s (16 * cN m) := fun h => (hF.sblk h).keep hkm1 (hlv1 s)
    have hw1 := WordsAt.walk1 hA.w hm1 hwf hww1 (r := 0) (sz := 336) rfl
      (by simp [wordsAvoid, L88, L0, L28, L66, Lcl, L134]) (by decide)
    have hsum1 : ∀ t < cN m, word128 st1.data.dmem (s + n64 (16 * t)) = sumV m t := fun t ht =>
      (w128_keep hf1 (fun i hi => (hF.sblk (by omega)).notW hs hi) (by omega)).trans (hF.sum t ht)
    have hn : 0 < 24 * bk m := by have := bk_pos m; omega
    have aN := hab1.blk.fresh.1
    refine freeCall hfree hpre hpc1 hfm1 ((reg_of hm1 hsp1).trans (eval_ptr rfl 8)) ((reg_of hm1 hdi1).trans l16)
      hab1.blk hn fun st2 hpc2 hsp2 hfm2 hcs2 hfr2 hlv2 hso2 => ?_
    have hc : Ch D m st1.data.dmem st2.data.dmem a (24 * bk m) := ⟨hfr2, hso2, hlv2⟩
    refine .done _ ⟨hpc2, hsp2, ⟨hfm2, (hcs2 .r13 rfl).trans ((reg_cs hm1 hcs1 rfl).trans hF.r13),
      (hcs2 .r15 rfl).trans ((reg_cs hm1 hcs1 rfl).trans hF.r15),
      ht1.keepC hs hn aN hab1.apLo.symm hab1.apHi.symm hc, fun h => (hsb1 h).keepC (by omega) hn (hA.sA h) aN hc,
      hF.sLo, hF.sHi, fun t ht => (w128_keep hfr2 (a := s) (n := 16 * cN m) (o := 16 * t)
        ((hsb1 (by omega)).notAp hs (hA.sA (by omega)) aN) (by omega)).trans (hsum1 t ht)⟩, ?_⟩
    refine frame_keep3 hs hfm1.cf.kept (X := InRange a (24 * bk m)) hfr2 (by simp [L0, L28])
      (fresh_offL hab1.blk.fresh (frameM hs (Kept.refl _)).1 (by simp [L0, L28])) (WordsAt.sub hw1 fun p hp => ?_)
    simp only [List.mem_append, List.mem_singleton] at hp
    simp only [L88, L134, List.mem_append, List.mem_cons, List.not_mem_nil]
    rcases hp with (h | h) | h <;> simp [h]

/-- **`free(lo)`**: walk `w199` and the call. -/
theorem s199Ok {D k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) :
    S199 D k := by
  intro m hpre lo s st hA
  have hs := hpre.stk
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have hBm := frameM hs hA.cf.kept
  have hal := hpre.al
  have e := fr_eq D
  have w0 := hs.wNw
  let E := Env.ofMachine st.data [(B m, 336)] (fun _ => 0) (Host.addrOf (k + 204)).toBitVec
  have hwf : E.WF := by env_with [hBm] [hB, hW, hsp, hr8, e]
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 16 := hA.rsp
  have hm : Match E EqSumsWalks.S199 st.data := by match_with using [EqSumsWalks.S199] [hrsp] [hB, hal, hsp, e]
  have hpw : 2 ^ lb m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by unfold lb; omega)
  have l160 : E.load 0 160 8 = n64 (2 ^ lb m) :=
    (load_eq (r := 0) rfl hBm.1 (by decide)).trans (hA.w (160, n64 (2 ^ lb m)) (by simp))
  have l168 : E.load 0 168 8 = lo := (load_eq (r := 0) rfl hBm.1 (by decide)).trans (hA.w (168, lo) (by simp))
  ok_split w199_ok with hcs0 hk0 hsp0 hmem0 hrg0 hcs1 hk1 hdi1 hsp1 hra1 hww1 hrg1
  walk_open hp w199 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h : CmpOp.apply .eq .W64 (E.load 0 160 8) (BitVec.ofNat 64 0) = true := hc1.1
    rw [l160, n64, cmp0 (Nat.two_pow_pos _) hpw] at h
    exact absurd h (by decide)
  · have hcf1 := CallFrame.walk1 hA.cf hm1 hwf hww1 (r := 0) (sz := 336) rfl (by simp [wordsAvoid, ws]) (by decide)
    obtain ⟨hf1, hlv1⟩ := walk_fr hs hm1 hwf hww1 rfl (by decide) (by decide)
    have hkm1 := hm1.kept hwf
    have hlB1 : Bk m st1.data.dmem lo (16 * 2 ^ lb m) := hA.lB.keep hkm1 (hlv1 lo)
    have hsb1 : 0 < cN m → Bk m st1.data.dmem s (16 * cN m) := fun h => (hA.sblk h).keep hkm1 (hlv1 s)
    have hsum1 : ∀ t < cN m, word128 st1.data.dmem (s + n64 (16 * t)) = sumV m t := fun t ht =>
      (w128_keep hf1 (fun i hi => (hA.sblk (by omega)).notW hs hi) (by omega)).trans (hA.sum t ht)
    have hout1 : Out m st1.data.dmem s := hA.out.keep hf1 fun j hj =>
      not_inRange_of_apart (hpre.oW.mono (Nat.le_refl _) (by omega)) hpre.oN (w0.mono (by omega)) hj
    have hn : 0 < 16 * 2 ^ lb m := by have := Nat.two_pow_pos (lb m); omega
    have lN := hlB1.fresh.1
    refine freeCallC hfree hpre hpc1 hcf1 ((reg_of hm1 hsp1).trans (eval_ptr rfl 8)) ((reg_of hm1 hdi1).trans l168)
      hlB1 hn fun st2 hpc2 hsp2 hcf2 hcs2 hc => ?_
    refine .done _ ⟨hpc2, hsp2, hcf2, ((hA.fr.trans hf1).trans hc.fr).mono fun q h => ?_,
      fun q hq => by rw [hc.lv q (ne_of_fresh hA.lB.fresh hn hq), hlv1 q]; exact hA.lvo q hq,
      fun h => (hsb1 h).keepC (by omega) hn (hA.sLo h) lN hc,
      fun t ht => (w128_keep hc.fr (a := s) (n := 16 * cN m) (o := 16 * t)
        ((hsb1 (by omega)).notAp hs (hA.sLo (by omega)) lN) (by omega)).trans (hsum1 t ht),
      hout1.keep hc.fr fun j hj h => h.elim (mapped_notIn hlB1 hpre.oM j hj) (out_notLG hpre j hj)⟩
    rcases h with (h | h) | h | h | h
    · exact h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (pinB hlB1 q h)))
    · exact .inr (.inl (lw_fx hs h))
    · exact .inr (.inr (.inl h))

end

end

end X86.Pilot.EqSums
