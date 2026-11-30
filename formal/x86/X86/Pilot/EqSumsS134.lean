module

public import X86.Pilot.EqSumsS122
public meta import X86.Code.F.Multilinear_eq_sums
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: `memset`, to the combine loop

`s134Ok`: walk `w134` (`cols ≠ 0`: the free-only path refuted) to `memset(s, 0, 16 cols)`, then `A142`, the sums zero.
`s142Ok`: walk `w142` (`rows ≤ hi.len()`) to the combine loop's head, block 0.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums
open X86.Pilot.NC39Model (xv)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **`memset`**: walk `w134` and the call. -/
theorem s134Ok {D k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post) :
    S134 D k := by
  intro m hpre lo hi a s ps st hA
  have hs := hpre.stk
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have hBm := frameM hs hA.fm.cf.kept
  have hal := hpre.al
  have e := fr_eq D
  have hc0 := hpre.c0
  have hc16 := hpre.c16
  let E := Env.ofMachine st.data [(B m, 336)] (fun _ => 0) (Host.addrOf (k + 142)).toBitVec
  have hwf : E.WF := by env_with [hBm] [hB, hW, hsp, hr8, e]
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 16 := hA.rsp
  have hm : Match E EqSumsWalks.S134 st.data := by match_with using [EqSumsWalks.S134] [hrsp] [hB, hal, hsp, e]
  ok_split w134_ok with hk0 hsp0 h140 hmem0 hrg0 hk1 hdx1 hsi1 hdi1 hsp1 h141 hl8 hww1 hrg1
  walk_open hp w134 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .r15))
      (BitVec.ofNat 64 0) = true := hc1.1
    rw [show st.data.regs.get64 .r15 = reg m .r8 from hA.r15] at h
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    have : cN m = 0 := by unfold cN; rw [h]; rfl
    omega
  · have hfm1 := fm_walk hs hA.fm hm1 hwf hww1 rfl (by simp [wordsAvoid, ws]) (by decide) (by decide)
    obtain ⟨hf1, hlv1⟩ := walk_fr hs hm1 hwf hww1 rfl (by decide) (by decide)
    have hkm1 := hm1.kept hwf
    have hk1m := hfm1.cf.kept
    have hL1 := WordsAt.walk1 hA.w hm1 hwf hww1 (r := 0) (sz := 336) rfl
      (by simp [wordsAvoid, L88, L0, L28, L66, Lcl, L134]) (by decide)
    have ht1 := hA.tabs.keepX hf1 hkm1 (fun q _ => hlv1 q) (fun i hi => hA.tabs.lB.notW hs hi)
      (fun i hi => hA.tabs.hB.notW hs hi)
    have hab1 := hA.ab.keepX hkm1 (fun q _ => hlv1 q)
    have hsl1 := hA.slots.keepX hf1 hkm1 (fun q _ => hlv1 q) (fun i hi => hA.ab.blk.notW hs hi)
      (fun b _ hb i hi => (hA.slots.blk b (Nat.zero_le _) hb).notW hs hi) hc0
    have hsb1 := hA.sb.keepX hkm1 (fun q _ => hlv1 q) hc0
    have hsp1' : rspOf st1.data = B m + n64 8 := (reg_of hm1 hsp1).trans (eval_ptr rfl 8)
    have hdi : Memset.dst st1.data = s := (reg_of hm1 hdi1).trans hA.r13
    have hlen : Memset.len st1.data = 16 * cN m := by
      unfold Memset.len
      rw [show reg st1.data .rdx = _ from reg_of hm1 hdx1]
      show (st.data.regs.get64 .rbp).toNat = _
      rw [show st.data.regs.get64 .rbp = n64 (16 * cN m) from hA.rbp, n64, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 16 * cN m < 2 ^ 64)]
    have hbyte : Memset.byte st1.data = 0 := by
      unfold Memset.byte
      rw [show reg st1.data .rsi = _ from reg_of hm1 hsi1]
      show byteOf (BitVec.ofNat 64 0) 0 = 0
      decide
    have w0 := hs.wNw
    unfold NoWrap at w0
    have hB8 : (B m + n64 8).toNat = (B m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
    have hz : (Memset.zone st1.data).toNat = (B m).toNat + 8 - 40 := by
      unfold Memset.zone
      rw [hsp1', toNat_below (by rw [hB8]; omega_only [hsp, hB, e]), hB8]
    obtain ⟨zM, zN⟩ := win_part hs hk1m (b := Memset.zone st1.data) (n := 48)
      (by rw [hz]; omega_only [hsp, hW, hB, e]) (by rw [hz]; omega_only [hsp, hB, e])
    have zLw : ∀ q, InRange (Memset.zone st1.data) 40 q → Lw D m q := fun q h => by
      unfold Lw
      rw [inRange_iff (by rw [hz]; omega_only [hsp, hB, e, hr8]), hz] at h
      rw [inRange_iff (by omega_only [w0])]
      omega_only [h, hW, hB, hsp, e]
    have sB := hsb1.blk
    have hn : 0 < 16 * cN m := by omega
    have sW : Apart s (16 * cN m) (W (fr D) m) (stack + fr D + 8) :=
      AllocZeroed.fresh_apart sB.fresh hn hs.wMap (by omega) hs.wNw
    have hP : Memset.Pre st1.data := by
      refine ⟨by rw [hdi, hlen]; exact sB.fresh.2.2.1, by rw [hdi, hlen]; exact sB.fresh.1, zM, zN, ?_,
        by rw [hsp1', hB8]; omega_only [hal, hB], hm1.df.trans (hA.fm.cf.df.trans hs.df)⟩
      rw [hdi, hlen]
      unfold Apart at sW ⊢
      rw [hz]
      omega_only [sW, hsp, hW, hB, e]
    refine call_leaf hpc1 hms hP fun st2 hpc2 hsp2 hq => ?_
    obtain ⟨hby, -, hfr, hsv⟩ := hq
    rw [hdi, hlen, hbyte] at hby
    rw [hdi, hlen] at hfr
    have hX : SameOutside st1.data.dmem st2.data.dmem (fun q => InRange s (16 * cN m) q ∨ Lw D m q ∨
        InRange base size q) := hfr.mono fun q h => h.elim .inl fun h => .inr (.inl (zLw q h))
    have bg := base_nw (self := ‹AllocModel›)
    have gw := hs.wG
    unfold NoWrap at bg
    unfold Apart at gw
    have hl2 : ∀ q, live st2.data.dmem q = live st1.data.dmem q := live_eq hfr fun i hi h => by
      rcases h with h | h
      · exact not_both sB.fresh.2.2.2 sB.fresh.1 base_nw h (inRange_add base_nw hi)
      · have := zLw _ h
        unfold Lw at this
        rw [inRange_iff (by omega_only [w0]), toNat_add_ofNat _ _ (by omega_only [bg, hi])] at this
        omega_only [this, gw, hi]
    have hk2 := hsv.2.1
    have nS : ∀ {x : BitVec 64} {n' : Nat}, Bk m st1.data.dmem x n' → 0 < n' → Apart s (16 * cN m) x n' →
        ∀ i < n', ¬(InRange s (16 * cN m) (x + BitVec.ofNat 64 i) ∨ Lw D m (x + BitVec.ofNat 64 i) ∨
          InRange base size (x + BitVec.ofNat 64 i)) := fun {x n'} hb _ hap i hi h => by
      rcases h with h | h
      · exact not_both hap.symm hb.fresh.1 sB.fresh.1 (inRange_add hb.fresh.1 hi) h
      · exact hb.notCh hs hi (h.elim .inl (.inr ∘ .inl))
    have hpos : ∀ j, 0 < 16 * 2 ^ j := fun j => by have := Nat.two_pow_pos j; omega
    have pin : ∀ q, InRange s (16 * cN m) q → m.dmem.get? q = none := fun q h => by
      obtain ⟨j, hj, rfl⟩ := X86.Pilot.DispatchAlloc.inRange_rep h
      exact sB.none hj
    have hfm2 : Fm D m st2.data := fm_call hs hfm1 (fun j hj => sB.none hj) hn hX (fun q hq => hk2 q (hk1m q hq))
      hsv.2.2 (fun q _ _ => hl2 q)
    have hM2 : Mapped st2.data.dmem s (16 * cN m) := sB.fresh.2.2.1.of_kept hk2
    refine .done _ ⟨hpc2, rsp_back hsp1' hsp2, hfm2, frame_keep3 hs hk1m hX (by simp [L88, L0, L28, L66, Lcl, L134])
      (fresh_offL sB.fresh (frameM hs (Kept.refl m.dmem)).1 (by simp [L88, L0, L28, L66, Lcl, L134])) hL1,
      ?_, ?_, ?_, ?_, ?_, ?_,
      ht1.keepX hX hk2 (fun q _ => hl2 q) (nS ht1.lB (hpos _) hsb1.apLo) (nS ht1.hB (hpos _) hsb1.apHi),
      hab1.keepX hk2 (fun q _ => hl2 q),
      hsl1.keepX hX hk2 (fun q _ => hl2 q) (nS hab1.blk (by have := bk_pos m; omega) hsb1.apA)
        (fun b _ hb => nS (hsl1.blk b (Nat.zero_le _) hb) hn (hsb1.apS b (Nat.zero_le _) hb)) hc0,
      hsb1.keepX hk2 (fun q _ => hl2 q) hc0, fun t ht => ?_⟩
    · exact (hsv.1 .rbx rfl).trans ((reg_all hm1 hk1 (q := .rbx) (by simp)).trans hA.rbx)
    · exact (hsv.1 .rbp rfl).trans ((reg_all hm1 hk1 (q := .rbp) (by simp)).trans hA.rbp)
    · exact (hsv.1 .r12 rfl).trans ((reg_all hm1 hk1 (q := .r12) (by simp)).trans hA.r12)
    · exact (hsv.1 .r13 rfl).trans ((reg_all hm1 hk1 (q := .r13) (by simp)).trans hA.r13)
    · refine (hsv.1 .r14 rfl).trans ((reg_of hm1 h141).trans ?_)
      show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .r14) = _
      rw [show st.data.regs.get64 .rax = a from hA.rax, show st.data.regs.get64 .r14 = n64 (24 * bk m) from hA.r14]
      simp only [BinOp.apply, low_W64, ext_W64]
    · exact (hsv.1 .r15 rfl).trans ((reg_all hm1 hk1 (q := .r15) (by simp)).trans hA.r15)
    · unfold word128
      rw [n64, BitVec.add_assoc, ← BitVec.ofNat_add, NC39A.word_zero_of hby hM2 (o := 16 * t + 8) (by omega),
        NC39A.word_zero_of hby hM2 (o := 16 * t) (by omega)]
      rfl

end

end

end X86.Pilot.EqSums
