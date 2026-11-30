module

public import X86.Pilot.EqSumsStart
public meta import X86.Code.F.Multilinear_eq_sums
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: `eq_table(hi)`

`s21Ok`: walk `w21` (`r[lo_bits..]` in RSI:RDX) to `eq_table` into the slot at 128, then `A28`: `lo` kept, `hi` a
block apart from it.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **`eq_table(hi)`**: walk `w21`, the contract, `A28`. -/
theorem s21Ok {D k : Nat} (hp : Placed code k) (heq : Spec (Labels.label eqL) (EqTab.Pre D) (EqTab.Post D)) :
    S21 D k := by
  intro m hpre lo st hA
  have hs := hpre.stk
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have hk0 := hA.fm.cf.kept
  have hBm := frameM hs hk0
  have hal := hpre.al
  have e := fr_eq D
  have hn58 := hpre.n58
  let E := Env.ofMachine st.data [(B m, 336)] (fun _ => 0) (Host.addrOf (k + 28)).toBitVec
  have hwf : E.WF := by env_with [hBm] [hB, hW, hsp, hr8, e]
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 16 := hA.rsp
  have hm : Match E EqSumsWalks.S21 st.data := by match_with using [EqSumsWalks.S21] [hrsp] [hB, hal, hsp, e]
  ok_split w21_ok with hkp hdx hsi hdi hsp1 h12 hl8 hww hrg
  walk_open hp w21 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hfm1 := fm_walk hs hA.fm hm1 hwf hww rfl (by simp [wordsAvoid, ws]) (by decide) (by decide)
  obtain ⟨hf1, hlv1⟩ := walk_fr hs hm1 hwf hww rfl (by decide) (by decide)
  have hW1 : WordsAt st1.data.dmem (B m) (L0 m ++ Llo m lo) :=
    WordsAt.walk1 hA.w hm1 hwf hww (r := 0) (sz := 336) rfl (by simp [wordsAvoid, L0, Llo]) (by decide)
  have hk1 : Kept m.dmem st1.data.dmem := hfm1.cf.kept
  have hBm1 := frameM hs hk1
  have hsp1' : rspOf st1.data = B m + n64 8 := (reg_of hm1 hsp1).trans (eval_ptr rfl 8)
  have hdi1 : reg st1.data .rdi = B m + n64 128 := (reg_of hm1 hdi).trans (eval_ptr rfl 128)
  have hlb : lb m ≤ 10 := by unfold lb; omega
  have hsi1 : reg st1.data .rsi = pP m + n64 (16 * lb m) := by
    refine (reg_of hm1 hsi).trans ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (BinOp.apply .shl .W32
      (UnOp.apply .trunc .W32 (st.data.regs.get64 .r13)) (BitVec.ofNat 64 4)) = _
    rw [show st.data.regs.get64 .rbp = pP m from hA.rbp, show st.data.regs.get64 .r13 = n64 (lb m) from hA.r13]
    exact shl32 _ hlb
  have hdx1 : reg st1.data .rdx = n64 (nh m) := by
    refine (reg_of hm1 hdx).trans ?_
    show BinOp.apply .sub .W64 (st.data.regs.get64 .r12) (st.data.regs.get64 .r13) = _
    rw [show st.data.regs.get64 .r12 = n64 (nOf m) from hA.r12.trans (ofN _),
      show st.data.regs.get64 .r13 = n64 (lb m) from hA.r13, n64, n64, subN (by unfold lb; omega)]
    rfl
  have hlB1 : Bk m st1.data.dmem lo (16 * 2 ^ lb m) := hA.lB.keep (hm1.kept hwf) (hlv1 lo)
  have hlT1 : TblAt st1.data.dmem lo (loT m) (2 ^ lb m) := tbl_keep hf1 (fun i hi => hA.lB.notW hs hi) hA.lT
  refine eqCall heq hpre hpc1 hfm1 hsp1' (o := 128) (off := lb m) (n' := nh m) (by decide) (by decide) hdi1 hsi1
    hdx1 (by unfold nh lb; omega) (by unfold nh lb; omega)
    fun st2 hi hpc2 hsp2 hfm2 hcs2 hw2 hhB hhF hhT hX2 hlv2 hk2 => ?_
  have hpos : ∀ j, 0 < 16 * 2 ^ j := fun j => by have := Nat.two_pow_pos j; omega
  have hlh : Apart lo (16 * 2 ^ lb m) hi (16 * 2 ^ nh m) := (Bk.apart hhF (hpos _) hlB1 (hpos _)).symm
  have hne : lo ≠ hi := fun h => by
    have := hhF.2.1 0 (hpos _)
    rw [BitVec.add_zero, ← h] at this
    have h2 := hlB1.fresh.2.2.1 0 (hpos _)
    rw [BitVec.add_zero, this] at h2
    exact absurd h2 (by decide)
  have hlo0 : (st1.data.dmem.get? lo).isSome := by
    have := hlB1.fresh.2.2.1 0 (hpos _)
    rwa [BitVec.add_zero] at this
  refine .done _ ⟨hi, hpc2, hsp2, hfm2, WordsAt.append (frame_keep hs hk1 hX2 (by simp [L0, Llo])
    (words_off hBm1.2 (by simp [wordsOff, L0, Llo]) (by decide)) hW1) hw2, ?_, ?_, ?_,
    ⟨hlB1.keep hk2 (hlv2 lo hne hlo0), hhB, hlh, tbl_keep hX2 (fun i hi' hx => ?_) hlT1, hhT⟩⟩
  · exact (hcs2 .r13 rfl).trans ((reg_all hm1 hkp (q := .r13) (by simp)).trans hA.r13)
  · exact (hcs2 .r14 rfl).trans ((reg_all hm1 hkp (q := .r14) (by simp)).trans hA.r14)
  · exact (hcs2 .r15 rfl).trans ((reg_all hm1 hkp (q := .r15) (by simp)).trans hA.r15)
  · rcases hx with h | h
    · exact hlB1.notFrame hs (o := 128) (by decide) hi' h
    · exact hlB1.notCh hs hi' h

end

end

end X86.Pilot.EqSums
