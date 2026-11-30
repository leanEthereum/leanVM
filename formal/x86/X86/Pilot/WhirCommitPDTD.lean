module

public import X86.Pilot.WhirCommitPDTKit6
public import X86.Pilot.WhirCommitPDTB2
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: the slabs' fill loop's entry

`tlD`: from `S636 b sb`, `z636` (a null block refuted, a slab past the block refuted), to `F657 b sb 0`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDTWalks

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The fill loop's entry**: `z636`. -/
theorem tlD {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) {m : MachineData} (hpre : Pre SX m)
    {p q : BitVec 64} {b : Nat} {sb : BitVec 64} {st : MachineState} (hS : S636 SX k m p q b sb st) :
    Eventually stepX (F657 SX k m p q b sb 0) st := by
  have g := geo hpre (by omega)
  have hl := hS.lb
  have hb := hl.tb
  have hk := hb.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hl.rsp.trans (G_B0 m)
  have tn := tnum hpre hb.sl
  obtain ⟨hsl57, hbl57, hcw57⟩ := slab_lt hpre hb.sl
  have hsb : (argsOf m).slab ≤ (argsOf m).blk := by rw [← tn.blk]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hlen := tn.lenB hl.lt tn.nr1 (Nat.zero_le _)
  rw [Nat.add_zero, Nat.add_zero] at hlen
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) (Host.addrOf (k + 730)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E U0 st.data := by match_with using [U0] [hrsp] [hz0]
  have raxE : E.regs .rax = sb := hS.rax
  have l64 : E.load 0 64 8 = BitVec.ofNat 64 (argsOf m).slab := tbl_load rfl hBm hb.tt (by simp [tT, tT0]) (by omega)
  have l264 : E.load 0 264 8 = BitVec.ofNat 64 (argsOf m).blk := tbl_load rfl hBm hl.tl (by simp [tL]) (by omega)
  have l168 : E.load 0 168 8 = BitVec.ofNat 64 (2 ^ (argsOf m).tg) := tbl_load rfl hBm hl.tl (by simp [tL]) (by omega)
  have l96 : E.load 0 96 8 = p + BitVec.ofNat 64 (8 * ((argsOf m).blk * b)) :=
    tbl_load rfl hBm hl.tl (by simp [tL]) (by omega)
  have l232 : E.load 0 232 8 = BitVec.ofNat 64 (8 * (argsOf m).slab) :=
    tbl_load rfl hBm hl.tl (by simp [tL]) (by omega)
  ok_split z636_ok with a1 a2 a3 a4 a5 a6 a7 cs1 k1 rcx1 rdx1 rsi1 rdi1 rsp1 r81 r91 r101 m240 ww1 rg1 y1 y2 y3 y4
    y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34
    y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 y46 y47 y48 y49 y50 y51 y52 y53 y54 y55 y56 y57 y58 y59 y60 y61 y62
    y63 y64 y65 y66
  wc_open hp z636 hwf hS.pc hm [] as st1 hm1 hc1 hpc1
  · -- a null block: refuted
    exfalso
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval E = true := hc1.1
    simp only [SBool.eval, Sym.eval, raxE] at h
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    exact hS.sk.bk.ne h
  · -- the fill loop
    obtain ⟨hl1, hf1⟩ := LB.walk hpre (by omega) hl hm1 hwf ww1 rfl rfl rfl (by decide)
      ((reg_of hm1 rsp1).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)) hlen
    have hk1 := hm1.kept hwf
    have hcs : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
      reg_cs hm1 cs1 hr
    have hkp : ∀ r, r ∈ [Reg64.rax, .r11] → st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
      reg_all hm1 k1 hr
    refine .done _ ⟨hpc1, hl1, ⟨?_, ?_, ?_⟩, hS.sk.keep hpre (by omega) hf1 hk1
      (fun x _ => live_lim hpre (by omega) (l := tqW ++ lbW) (by decide) hf1 x)
      (fun x hx => (notTQ_lim hpre (by omega) hb.mf (l := tqW) (by decide) hx).2), Nat.two_pow_pos _, ?_,
      fun s hs => absurd hs (Nat.not_lt_zero _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcs .r15 rfl]; exact hS.rk.r15
    · rw [hcs .r12 rfl]; exact hS.rk.r12
    · rw [hcs .rbp rfl]; exact hS.rk.rbp
    · rw [fwB, hm1.word hwf (r := 0) (sz := 1168) (by rw [rg1]; rfl) rfl (by omega), m240]; exact l168
    · rw [hkp .rax (by simp)]; exact raxE
    · rw [reg_of hm1 r81]; exact hS.rbx
    · rw [hcs .r13 rfl]; exact hS.r13
    · rw [hcs .r14 rfl]; exact hS.r14
    · rw [reg_of hm1 rdx1, Nat.zero_mul, Nat.sub_zero]; exact l264
    · rw [reg_of hm1 r101, Nat.mul_zero, Nat.zero_add]
      show BinOp.apply .add .W64 (E.regs .rax) (BitVec.ofNat 64 16) = _
      rw [raxE]; simp only [BinOp.apply, low_W64, ext_W64]
    · rw [reg_of hm1 rcx1, Nat.zero_mul, Nat.add_zero, Nat.mul_comm b]; exact l96
    · rw [reg_of hm1 r91]; rfl
    · rw [reg_of hm1 rsi1]; exact l64
    · rw [reg_of hm1 rdi1]; exact l232
  · -- a slab past the block: refuted
    exfalso
    have h : (SBool.or (.cmp .ult .W64 (.load 0 64 8) (.load 0 264 8)) (.cmp .eq .W64 (.load 0 64 8)
      (.load 0 264 8))).eval E = false := hc1.2.2.2.1
    simp only [SBool.eval, Sym.eval, l64, l264] at h
    rw [ule_or (by omega) (by omega)] at h
    simp only [decide_eq_false_iff_not] at h
    exact h hsb
  · -- a slab past the block: refuted
    exfalso
    have h : (SBool.or (.cmp .ult .W64 (.load 0 64 8) (.load 0 264 8)) (.cmp .eq .W64 (.load 0 64 8)
      (.load 0 264 8))).eval E = false := hc1.2.2.2.1
    simp only [SBool.eval, Sym.eval, l64, l264] at h
    rw [ule_or (by omega) (by omega)] at h
    simp only [decide_eq_false_iff_not] at h
    exact h hsb
  · -- a slab past the block: refuted
    exfalso
    have h : (SBool.or (.cmp .ult .W64 (.load 0 64 8) (.load 0 264 8)) (.cmp .eq .W64 (.load 0 64 8)
      (.load 0 264 8))).eval E = false := hc1.2.2.1
    simp only [SBool.eval, Sym.eval, l64, l264] at h
    rw [ule_or (by omega) (by omega)] at h
    simp only [decide_eq_false_iff_not] at h
    exact h hsb
  · -- a slab past the block: refuted
    exfalso
    have h : (SBool.or (.cmp .ult .W64 (.load 0 64 8) (.load 0 264 8)) (.cmp .eq .W64 (.load 0 64 8)
      (.load 0 264 8))).eval E = false := hc1.2.1
    simp only [SBool.eval, Sym.eval, l64, l264] at h
    rw [ule_or (by omega) (by omega)] at h
    simp only [decide_eq_false_iff_not] at h
    exact h hsb

/-- **`TopD`**: `tlD`. -/
theorem topD {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) : TopD SX k :=
  fun _ _ _ _ _ hpre _ hS => tlD hp hSX hpre hS

end

end

end X86.Pilot.WhirCommit
