module

public import X86.Pilot.EqSumsKeep
public meta import X86.Code.F.Multilinear_eq_sums
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: the sums' block

`s102Ok`: walk `w102` (the size check passes: its trap refuted) to `malloc(16 cols)`, then `A122`, or with no
column to 134 (`Z134`). `s122Ok`: walk `w122`, the null trap refuted, the sums' capacity stored, to 134.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums

@[expose] public section

theorem shl4N (a : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * a) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount Width.W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
  omega

theorem shr60N {a : Nat} (h : a < 2 ^ 60) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 60) = BitVec.ofNat 64 0 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount Width.W64 (BitVec.ofNat 64 60) = 60 from rfl]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 a >>> 60).toNat = (BitVec.ofNat 64 0).toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
  exact Nat.div_eq_of_lt h

section
variable [XHost] [AllocModel]

/-- **`malloc(16 cols)`**: walk `w102` and the call. -/
theorem s102Ok {D k : Nat} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) : S102 D k := by
  intro m hpre lo hi a ps st hA
  have hs := hpre.stk
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have hBm := frameM hs hA.fm.cf.kept
  have hal := hpre.al
  have e := fr_eq D
  let E := Env.ofMachine st.data [(B m, 336)] (fun _ => 0) (Host.addrOf (k + 122)).toBitVec
  have hwf : E.WF := by env_with [hBm] [hB, hW, hsp, hr8, e]
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 16 := hA.rsp
  have hm : Match E EqSumsWalks.S102 st.data := by match_with using [EqSumsWalks.S102] [hrsp] [hB, hal, hsp, e]
  have hc16 := hpre.c16
  have hl88 : E.load 0 88 8 = BitVec.ofNat 64 (cN m) :=
    (load_eq (r := 0) rfl hBm.1 (by decide)).trans ((hA.w (88, reg m .r8) (by simp [L88, L66])).trans (ofN _))
  have hsh : BinOp.apply .shl .W64 (E.load 0 88 8) (BitVec.ofNat 64 4) = n64 (16 * cN m) := by rw [hl88, shl4N]; rfl
  ok_split w102_ok with hk0 hax0 hcx0 hdx0 hbp0 hsp0 h130 h150 hl24 hl16 hl32 hww0 hrg0 hk1 hax1 hcx1 hdx1 hdi1 hbp1
    hsp1 hl8 hl16' hl32' hww1 hrg1 hk2 hax2 hcx2 hdx2 hbp2 hsp2 hmem2 hrg2
  have l88 : E.load 0 88 8 = reg m .r8 :=
    (load_eq (r := 0) rfl hBm.1 (by decide)).trans (hA.w (88, reg m .r8) (by simp [L88, L66]))
  walk_open hp w102 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- No column: no `malloc`, the dangling vector, to 134.
    have hz : cN m = 0 := by
      have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .shl .W64 (E.load 0 88 8)
        (BitVec.ofNat 64 4)) (BinOp.apply .shl .W64 (E.load 0 88 8) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 0) = true :=
        hc1.1
      rw [hsh] at h
      simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq, n64] at h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      change 16 * cN m = 0 at this
      omega
    have hr8z : reg m .r8 = BitVec.ofNat 64 0 := (ofN _).trans (congrArg (BitVec.ofNat 64) hz)
    have hfm1 := fm_walk hs hA.fm hm1 hwf hww0 rfl (by simp [wordsAvoid, ws]) (by decide) (by decide)
    obtain ⟨hf1, hlv1⟩ := walk_fr hs hm1 hwf hww0 rfl (by decide) (by decide)
    have hkm1 := hm1.kept hwf
    have wd : ∀ o, o + 8 ≤ 336 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
        (loadSym w102.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 336) (by rw [hrg0]; rfl) rfl ho
    have hL : WordsAt st1.data.dmem (B m) (L88 m lo hi a ++ L134 m a) := by
      refine WordsAt.append (WordsAt.walk1 hA.w hm1 hwf hww0 (r := 0) (sz := 336) rfl
        (by simp [wordsAvoid, L88, L0, L28, L66, Lcl]) (by decide)) fun p hp' => ?_
      simp only [L134, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      · exact (wd 16 (by decide)).trans (by rw [hl16]; exact hA.r15)
      · exact (wd 24 (by decide)).trans (by rw [hl24]; exact hr8z.symm)
      · exact (wd 32 (by decide)).trans (by rw [hl32]; exact l88)
    have kr : ∀ q ∈ [Reg64.rbx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14], reg st1.data q = reg st.data q :=
      fun q hq => reg_all hm1 hk0 hq
    exact .done _ (.inr ⟨hpc1, hz, (reg_of hm1 hsp0).trans (eval_ptr rfl 16), hfm1, hL,
      (reg_of hm1 hax0).trans hA.r15, (kr .rbx (by simp)).trans hA.rbx, (kr .r12 (by simp)).trans hA.r12,
      (reg_of hm1 h130).trans rfl, (kr .r14 (by simp)).trans hA.r14, (reg_of hm1 h150).trans l88,
      hA.tabs.keepX hf1 hkm1 (fun q _ => hlv1 q) (fun i hi => hA.tabs.lB.notW hs hi)
        (fun i hi => hA.tabs.hB.notW hs hi),
      hA.ab.keepX hkm1 (fun q _ => hlv1 q), hA.caps.keepX hf1 (fun i hi => hA.ab.blk.notW hs hi)⟩)
  · have hc0 : 0 < cN m := by
      refine Nat.pos_of_ne_zero fun hz => ?_
      have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .shl .W64 (E.load 0 88 8)
        (BitVec.ofNat 64 4)) (BinOp.apply .shl .W64 (E.load 0 88 8) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 0) = false :=
        hc1.1
      rw [hsh, hz] at h
      exact absurd h (by decide)
    have hfm1 := fm_walk hs hA.fm hm1 hwf hww1 rfl (by simp [wordsAvoid, ws]) (by decide) (by decide)
    obtain ⟨hf1, hlv1⟩ := walk_fr hs hm1 hwf hww1 rfl (by decide) (by decide)
    have hkm1 := hm1.kept hwf
    have hk1m := hfm1.cf.kept
    have wd : ∀ o, o + 8 ≤ 336 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
        (loadSym w102.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 336) (by rw [hrg1]; rfl) rfl ho
    have hL : WordsAt st1.data.dmem (B m) (L88 m lo hi a ++ [(16, a), (32, reg m .r8)]) := by
      refine WordsAt.append (WordsAt.walk1 hA.w hm1 hwf hww1 (r := 0) (sz := 336) rfl
        (by simp [wordsAvoid, L88, L0, L28, L66, Lcl]) (by decide)) fun p hp' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact (wd 16 (by decide)).trans (by rw [hl16']; exact hA.r15)
      · exact (wd 32 (by decide)).trans (by
          rw [hl32']
          exact (load_eq (r := 0) rfl hBm.1 (by decide)).trans (hA.w (88, reg m .r8) (by simp [L88, L66])))
    have hdi : (reg st1.data .rdi).toNat = 16 * cN m := by
      rw [show reg st1.data .rdi = _ from reg_of hm1 hdi1]
      show (BinOp.apply .shl .W64 (E.load 0 88 8) (BitVec.ofNat 64 4)).toNat = _
      rw [hsh, n64, BitVec.toNat_ofNat]
      omega
    have ht1 := hA.tabs.keepX hf1 hkm1 (fun q _ => hlv1 q) (fun i hi => hA.tabs.lB.notW hs hi)
      (fun i hi => hA.tabs.hB.notW hs hi)
    have hab1 := hA.ab.keepX hkm1 (fun q _ => hlv1 q)
    have hsl1 := (hA.slots hc0).keepX hf1 hkm1 (fun q _ => hlv1 q) (fun i hi => hA.ab.blk.notW hs hi)
      (fun b _ hb i hi => ((hA.slots hc0).blk b (Nat.zero_le _) hb).notW hs hi) hc0
    have hn : 0 < 16 * cN m := by omega
    refine mallocCall hmal hpre hpc1 hfm1 ((reg_of hm1 hsp1).trans (eval_ptr rfl 8)) hdi hn
      fun st2 s hpc2 hsp2 hfm2 hcs2 hrax hs0 hal2 hF hX hlv hlvo hk2 => ?_
    have hl' : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q :=
      fun q hq => hlvo q (ne_of_fresh hF hn hq)
    refine .done _ (.inl ⟨hc0, s, hpc2, hsp2, hfm2, frame_keep3 hs hk1m hX
      (by simp [L88, L0, L28, L66, Lcl]) (fresh_offL hF (frameM hs hk1m).1 (by simp [L88, L0, L28, L66, Lcl])) hL,
      hrax, ?_, ?_, ?_, ?_, ht1.keepX hX hk2 hl' (ht1.lB.notNew hs hF) (ht1.hB.notNew hs hF),
      hab1.keepX hk2 hl', hsl1.keepX hX hk2 hl' (hab1.blk.notNew hs hF)
        (fun b _ hb => (hsl1.blk b (Nat.zero_le _) hb).notNew hs hF) hc0,
      ⟨⟨hs0, hal2, ⟨hF.1, fun j hj => none_of_kept hk1m (hF.2.1 j hj), hF.2.2.1, hF.2.2.2⟩, hlv⟩,
        Bk.apart hF hn ht1.lB (by have := Nat.two_pow_pos (lb m); omega),
        Bk.apart hF hn ht1.hB (by have := Nat.two_pow_pos (nh m); omega),
        Bk.apart hF hn hab1.blk (by have := bk_pos m; omega),
        fun b _ hb => Bk.apart hF hn (hsl1.blk b (Nat.zero_le _) hb) hn⟩⟩)
    · exact (hcs2 .rbx rfl).trans ((reg_all hm1 hk1 (q := .rbx) (by simp)).trans hA.rbx)
    · exact (hcs2 .rbp rfl).trans ((reg_of hm1 hbp1).trans hsh)
    · exact (hcs2 .r12 rfl).trans ((reg_all hm1 hk1 (q := .r12) (by simp)).trans hA.r12)
    · exact (hcs2 .r14 rfl).trans ((reg_all hm1 hk1 (q := .r14) (by simp)).trans hA.r14)
  · exfalso
    have hcN : cN m < 2 ^ 60 := by omega
    have hu : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (16 * cN m)) (BitVec.ofNat 64 9223372036854775801) = true := by
      rw [ultN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [Nat.reducePow, Nat.reduceMod, decide_eq_true_eq]
      omega
    have h : (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8
        (BinOp.apply .shr .W64 (E.load 0 88 8) (BitVec.ofNat 64 60))
        (if CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (E.load 0 88 8) (BitVec.ofNat 64 60)) (BitVec.ofNat 64 0) = true
          then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
        (BinOp.apply .merge .W8 (BitVec.ofNat 64 9223372036854775801)
          (if CmpOp.apply .ult .W64 (BinOp.apply .shl .W64 (E.load 0 88 8) (BitVec.ofNat 64 4))
            (BitVec.ofNat 64 9223372036854775801) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
        (BitVec.ofNat 64 0))) = false := hc1.1
    rw [hl88, shr60N hcN, shl4N, hu] at h
    exact absurd h (by decide)

end

end

end X86.Pilot.EqSums
