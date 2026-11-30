module

public import X86.Pilot.EqSumsS184
public meta import X86.Code.F.Multilinear_eq_sums
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: the output and `free(hi)`

`s189Ok`: walk `w189` writes the output `{cap: cols, ptr: s, len: cols}` (`hi`'s capacity not zero: the skip
refuted), then `free(hi)` and `A199`. Past the output's write only the frame is kept (`CallFrame`), the output joining
the change.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The output, `free(hi)`**: walk `w189` and the call. -/
theorem s189Ok {D k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) :
    S189 D k := by
  intro m hpre lo hi s st hA
  have hF := hA.fin
  have hs := hpre.stk
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have hk := hF.fm.cf.kept
  have hBm := frameM hs hk
  have hal := hpre.al
  have e := fr_eq D
  have oM := hpre.oM.of_kept hk
  have oN := hpre.oN
  have aOB : Apart (outOf m) 24 (B m) 336 :=
    win_apart hs hpre.oW (by omega_only [hW, hB, hsp, e]) (by omega_only [hB, hsp, e])
  have aOB' := aOB
  unfold Apart at aOB'
  let E := Env.ofMachine st.data [(B m, 336), (outOf m, 24)] (fun _ => 0) (Host.addrOf (k + 199)).toBitVec
  have hwf : E.WF := by env_with [hBm, ⟨oM, oN⟩] [hB, hW, hsp, hr8, e, aOB']
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 16 := hA.rsp
  have hm : Match E EqSumsWalks.S189 st.data := by
    match_with using [EqSumsWalks.S189] [hrsp] [hB, hal, hsp, e]
    show E.load 0 48 8 = _
    rw [Env.base_eq (b := outOf m) (n := 24) rfl, BitVec.ofInt_ofNat, add0]
    exact (load_eq (r := 0) rfl hBm.1 (by decide)).trans (hA.w (48, outOf m) (by simp [L0]))
  have hpw : 2 ^ nh m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by have := hpre.n58; unfold nh lb; omega)
  have l192 : E.load 0 192 8 = n64 (2 ^ nh m) :=
    (load_eq (r := 0) rfl hBm.1 (by decide)).trans (hA.w (192, n64 (2 ^ nh m)) (by simp [L28]))
  have l200 : E.load 0 200 8 = hi := (load_eq (r := 0) rfl hBm.1 (by decide)).trans (hA.w (200, hi) (by simp [L28]))
  have l24 : E.load 0 24 8 = reg m .r8 :=
    (load_eq (r := 0) rfl hBm.1 (by decide)).trans (hA.w (24, reg m .r8) (by simp))
  ok_split w189_ok with hcs0 hk0 hax0 hcx0 hsp0 ho160 ho80 ho00 hww0 hrg0 hcs1 hk1 hax1 hcx1 hdi1 hsp1 hra1 ho161
    ho81 ho01 hww1 hrg1
  walk_open hp w189 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h : CmpOp.apply .eq .W64 (E.load 0 192 8) (BitVec.ofNat 64 0) = true := hc1.1
    rw [l192, n64, cmp0 (Nat.two_pow_pos _) hpw] at h
    exact absurd h (by decide)
  · have hcf1 := CallFrame.walk hF.fm.cf hm1 hwf hww1 (r := 0) (sz := 336) rfl (by simp [wordsAvoid, ws])
      (fun q hq hne b' sz' hb' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact absurd rfl hne
        · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
          obtain ⟨rfl, rfl⟩ := hb'
          exact aOB)
    have hfo := out_fr hs hm1 hwf hww1 (by decide) oN
    have hkm1 := hm1.kept hwf
    have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_eq hfo fun i hi h => by
      rcases h with h | h
      · exact not_inRange_of_apart hpre.oG.symm base_nw oN hi h
      · have w0 := hs.wNw
        have bg := base_nw (self := ‹AllocModel›)
        have gw := hs.wG
        unfold NoWrap at w0 bg
        unfold Apart at gw
        unfold Lw at h
        rw [inRange_iff (by omega_only [w0]), toNat_add_ofNat _ _ (by omega_only [bg, hi])] at h
        omega_only [h, gw, hi]
    have hx : ∀ {q : BitVec 64} {n : Nat}, Bk m st.data.dmem q n →
        ∀ i < n, ¬(InRange (outOf m) 24 (q + BitVec.ofNat 64 i) ∨ Lw D m (q + BitVec.ofNat 64 i)) :=
      fun hq i hi h => h.elim (hq.notMapped hpre.oM i hi) fun h => hq.notCh hs hi (.inl h)
    have ht1 := hF.tabs.keepX hfo hkm1 (fun q _ => hlv1 q) (hx hF.tabs.lB) (hx hF.tabs.hB)
    have hsb1 : 0 < cN m → Bk m st1.data.dmem s (16 * cN m) := fun h => (hF.sblk h).keep hkm1 (hlv1 s)
    have hsum1 : ∀ t < cN m, word128 st1.data.dmem (s + n64 (16 * t)) = sumV m t := fun t ht =>
      (w128_keep hfo (hx (hF.sblk (by omega))) (by omega)).trans (hF.sum t ht)
    have hW1 : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym w189.S1.mem 1 o 8).eval E := fun o ho =>
      hm1.word hwf (r := 1) (sz := 24) (by rw [hrg1]; rfl) rfl ho
    have hout1 : Out m st1.data.dmem s := by
      refine ⟨?_, by unfold n64; rw [hW1 8 (by decide), ho81]; exact hF.r13,
        by unfold n64; rw [hW1 16 (by decide), ho161]; exact hF.r15⟩
      have h := hW1 0 (by decide)
      rw [add0, ho01] at h
      rw [h]
      exact l24
    have hw1 : WordsAt st1.data.dmem (B m) [(160, n64 (2 ^ lb m)), (168, lo)] :=
      frame_keep3 hs hk (X := InRange (outOf m) 24) (hfo.mono fun q h => h.elim .inl (.inr ∘ .inl))
        (by simp) (fun p hp j hj h => by
          have ho : p.1 + 8 ≤ 336 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> simp
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
          exact not_inRange_of_apart aOB.symm hBm.2 oN (by omega) h)
        (WordsAt.sub hA.w (by simp [L28]))
    have hn : 0 < 16 * 2 ^ nh m := by have := Nat.two_pow_pos (nh m); omega
    have hhB1 := ht1.hB
    have hN := hhB1.fresh.1
    refine freeCallC hfree hpre hpc1 hcf1 ((reg_of hm1 hsp1).trans (eval_ptr rfl 8)) ((reg_of hm1 hdi1).trans l200)
      hhB1 hn fun st2 hpc2 hsp2 hcf2 hcs2 hc => ?_
    refine .done _ ⟨hpc2, hsp2, hcf2, ((hF.fm.fr.trans hfo).trans hc.fr).mono fun q h => ?_,
      fun q hq => by rw [hc.lv q (ne_of_fresh hF.tabs.hB.fresh hn hq), hlv1 q]; exact hF.fm.lvo q hq,
      frame_keep3 hs hcf1.kept (X := InRange hi (16 * 2 ^ nh m)) hc.fr (by simp)
        (fresh_offL hhB1.fresh (frameM hs (Kept.refl _)).1 (by simp)) hw1,
      ht1.lB.keepC (by have := Nat.two_pow_pos (lb m); omega) hn ht1.lh hN hc,
      fun h => (hsb1 h).keepC (by omega) hn (hF.sHi h) hN hc, hF.sLo,
      fun t ht => (w128_keep hc.fr (a := s) (n := 16 * cN m) (o := 16 * t)
        ((hsb1 (by omega)).notAp hs (hF.sHi (by omega)) hN) (by omega)).trans (hsum1 t ht),
      hout1.keep hc.fr fun j hj h => h.elim (mapped_notIn hhB1 hpre.oM j hj) (out_notLG hpre j hj)⟩
    rcases h with (h | h | h) | h | h | h
    · exact .inr h
    · exact .inl h
    · exact .inr (.inl (lw_fx hs h))
    · exact .inr (.inr (.inr (pinB hhB1 q h)))
    · exact .inr (.inl (lw_fx hs h))
    · exact .inr (.inr (.inl h))

end

end

end X86.Pilot.EqSums
