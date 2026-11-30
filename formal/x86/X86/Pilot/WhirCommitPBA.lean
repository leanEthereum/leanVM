module

public import X86.Pilot.WhirCommitPBKit
public import X86.Pilot.AllocZeroed
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: the leaves' block

`pbAlloc`: from the hasher's copy (`H50`), `w50` stores the hasher's sizes, zeroes `filled`'s value at `G + 336`,
passes the overflow test of `32 << log_domain` (`ovf50`) and calls `__rust_alloc(32 << ld, 1)` (its window below
`G - 8`), to `P70`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitWalks

@[expose] public section

/-- The overflow test of `32 << ld` passes for `ld ≤ 56`. -/
theorem ovf50 [Labels] (E : Env) (a : Sym) {ld : Nat} (ha : a.eval E = BitVec.ofNat 64 ld) (hld : ld ≤ 56) :
    (SBool.not (.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.reg .rcx) (.ite (.msb .W64 (.bin .and .W64
      (.bin .shl .W64 (.lit 32) a) (.bin .shl .W64 (.lit 32) a))) (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.lit 32) (.ite (.not (.cmp .ult .W64 a (.lit 59))) (.lit 1) (.lit 0)))) (.lit 0))).eval E =
      false := by
  have hl : (BitVec.ofNat 64 ld).toNat = ld := by rw [BitVec.toNat_ofNat]; omega
  have hp : 32 * 2 ^ ld ≤ 32 * 2 ^ 56 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hld)
  have hs : BinOp.apply .shl .W64 (BitVec.ofNat 64 32) (BitVec.ofNat 64 ld) = BitVec.ofNat 64 (32 * 2 ^ ld) := by
    rw [shl_eval 32 _ (by omega) (by rw [hl]; omega), hl]
  have hm : (low .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 (32 * 2 ^ ld))
      (BitVec.ofNat 64 (32 * 2 ^ ld)))).msb = false := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, BitVec.msb_eq_decide, BitVec.toNat_ofNat,
      decide_eq_false_iff_not, Width.bits]
    omega
  have hu : CmpOp.apply .ult .W64 (BitVec.ofNat 64 ld) (BitVec.ofNat 64 59) = true := by
    simp only [CmpOp.apply, low_W64, BitVec.ult, hl, BitVec.toNat_ofNat, decide_eq_true_eq, Width.bits]
    omega
  simp only [SBool.eval, Sym.eval, ha, hs, hm, hu, Bool.not_true]
  rw [AllocZeroed.orflags]
  simp

/-- The image size as the binary computes it: `8 leaf_words - 136 zb`. -/
theorem img_eval {lw zb : Nat} (h1 : 136 * zb ≤ 8 * lw) (h2 : 8 * lw < 2 ^ 63) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 (8 * lw)) (BinOp.apply .mul .W64 (BitVec.ofNat 64 zb)
      (BitVec.ofNat 64 18446744073709551480)) = BitVec.ofNat 64 (8 * lw - 136 * zb) := by
  have e0 : BitVec.ofNat 64 18446744073709551480 = -BitVec.ofNat 64 136 := by decide
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [e0, BitVec.mul_neg, ← BitVec.sub_eq_add_neg, ← BitVec.ofNat_mul]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h3 : zb * 136 ≤ 8 * lw := by omega
  have h4 : 8 * lw < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h3 h4), Nat.mod_eq_of_lt h4,
    show 2 ^ 64 - zb * 136 + 8 * lw = (8 * lw - 136 * zb) + 2 ^ 64 by omega, Nat.add_mod_right]

section
variable [XHost] [AllocModel]

/-- `log_domain` from the frame. -/
theorem ld_load {SX : Nat} {m : MachineData} (hpre : Pre SX m) (h16 : 16 ≤ SX) {d : MachineData}
    (hfx : Fx SX m d) {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (Sym.load 0 24 8).eval (Env.ofMachine d [(B0 m, 1168)] vars ret) = BitVec.ofNat 64 (argsOf m).ld := by
  obtain ⟨hBm, -⟩ := frame_ok hpre h16 hfx.cf.kept
  have he : (8, reg m .r9) ∈ etbl m := by unfold etbl; exact .head _
  refine (load_eq rfl hBm (by omega)).trans ?_
  rw [show (24 : Nat) = 8 + 16 from rfl, ← G_off, hfx.ew _ he]
  apply BitVec.eq_of_toNat_eq
  simp only [argsOf, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm

/-- The walks' `log_domain & 63`. -/
def ld63 : Sym := .bin .and .W32 (.un .trunc .W32 (.load 0 24 8)) (.lit 63)

theorem ld63_eval {SX : Nat} {m : MachineData} (hpre : Pre SX m) (h16 : 16 ≤ SX) {d : MachineData}
    (hfx : Fx SX m d) {vars : Nat → BitVec 64} {ret : BitVec 64} :
    ld63.eval (Env.ofMachine d [(B0 m, 1168)] vars ret) = BitVec.ofNat 64 (argsOf m).ld := by
  have hld := (ld_le hpre).1
  show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 ((Sym.load 0 24 8).eval _)) (BitVec.ofNat 64 63) = _
  rw [ld_load hpre h16 hfx, and63_eval _ (by rw [BitVec.toNat_ofNat]; omega)]

/-- **The leaves' block**: `w50` and `__rust_alloc(32 << ld, 1)`. -/
theorem pbAlloc {SX k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post)) (hSX : 296 ≤ SX)
    (hS : stack + 304 ≤ SX) {m : MachineData} (hpre : Pre SX m) {st : MachineState} (hH : H50 SX k m st) :
    Eventually stepX (P70 SX k m) st := by
  have g := geo hpre (by omega)
  have hk := hH.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hH.kr.rsp.trans (G_B0 m)
  have hrbx : st.data.regs.get64 .rbx = B0 m + BitVec.ofNat 64 880 := by rw [hH.rbx, G_off]
  have hr12 : st.data.regs.get64 .r12 = B0 m + BitVec.ofNat 64 352 := by rw [hH.r12, G_off]
  have hld := (ld_le hpre).1
  have an := argN hpre
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) (Host.addrOf (k + 70)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E S50 st.data := by match_with using [S50] [hrsp, hrbx, hr12] [hz0]
  have ha : ld63.eval E = BitVec.ofNat 64 (argsOf m).ld := ld63_eval hpre (by omega) hH.fx
  ok_split w50_ok with k0 rax0 rbx0 rdi0 rsp0 r120 r150 n376 n368 n360 n352 n1088 n1080 ww0 rg0 k1 rax1 rbx1 rsi1
    rdi1 rsp1 r121 r151 ret1 m376 m368 m360 m352 m1088 m1080 ww1 rg1
  wc_open hp w50 hwf hH.pc hm [] as st1 hm1 hc1 hpc1
  · -- the overflow test: refuted
    exfalso
    exact absurd (hc1.1.symm.trans (ovf50 E ld63 ha hld)) (by decide)
  · -- the call
    obtain ⟨hfx1, hf1⟩ := Fx.walk hpre (by omega) hH.fx hm1 hwf ww1 rfl rfl rfl rfl rfl
    have hk1 := hfx1.cf.kept
    have hW : ∀ o, o + 8 ≤ 1168 → word st1.data.dmem (B0 m + BitVec.ofNat 64 o) =
        (loadSym w50.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1168) (by rw [rg1]; rfl) rfl ho
    have hs1 : rspOf st1.data = B0 m + BitVec.ofNat 64 8 := (reg_of hm1 rsp1).trans (eval_ptr (sz := 1168) rfl 8)
    have e8 : (B0 m + BitVec.ofNat 64 8).toNat = (B0 m).toNat + 8 := frame_nat hBn (by decide)
    have hwa : (B0 m + BitVec.ofNat 64 8 - BitVec.ofNat 64 (stack + 32)).toNat = (B0 m).toNat + 8 - (stack + 32) := by
      rw [toNat_below (by rw [e8]; omega_only [g.hB, g.sp, hS]), e8]
    have eWA : RustAlloc.W st1.data = B0 m + BitVec.ofNat 64 8 - BitVec.ofNat 64 (stack + 32) := by
      unfold RustAlloc.W; rw [hs1]
    obtain ⟨wM, wN⟩ := part_ok hpre.wMap hpre.wNw hk1 (b := B0 m + BitVec.ofNat 64 8 - BitVec.ofNat 64 (stack + 32))
      (n := stack + 40) (by omega_only [hwa, g.hB, g.hW, g.sp, hS]) (by omega_only [hwa, g.hB, g.hW, g.sp, hS])
    have hP : RustAlloc.Pre st1.data := by
      refine ⟨?_, by rw [hs1, e8]; omega_only [g.hB, g.sp, hS], by rw [eWA]; exact wM, by rw [eWA]; exact wN, ?_,
        hfx1.cf.df.trans hpre.df⟩
      · unfold RustAlloc.alignOf; rw [reg, reg_of hm1 rsi1]; rfl
      · rw [eWA]; unfold Apart; rw [hwa]; omega_only [g.wG, g.hW, g.hB, g.sp, g.w0, hS]
    have hsz : RustAlloc.sizeOf st1.data = 32 * 2 ^ (argsOf m).ld := by
      unfold RustAlloc.sizeOf
      rw [reg, reg_of hm1 rdi1]
      show (BinOp.apply .shl .W64 (BitVec.ofNat 64 32) (ld63.eval E)).toNat = _
      have hp : 32 * 2 ^ (argsOf m).ld ≤ 32 * 2 ^ 56 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hld)
      have hl : (BitVec.ofNat 64 (argsOf m).ld).toNat = (argsOf m).ld := by rw [BitVec.toNat_ofNat]; omega
      rw [ha, shl_eval 32 _ (by omega) (by rw [hl]; omega), hl, BitVec.toNat_ofNat]
      omega
    have hXq : ∀ d' : MachineData, RustAlloc.Post st1.data d' → reg d' .rax ≠ 0 →
        SameOutside st1.data.dmem d'.dmem (LoW SX m st1.data.dmem) := by
      intro d' hq h0
      obtain ⟨-, hok, -⟩ := hq
      obtain ⟨hF, -, -, hfr⟩ := hok h0
      refine hfr.mono fun q hq => ?_
      rcases hq with hq | hq | hq
      · left
        cases hs : st1.data.dmem.get? q with
        | none => rfl
        | some x => exact absurd hq (RustAlloc.not_fresh hF (by rw [hs]; rfl))
      · exact .inr (.inl hq)
      · rw [eWA, inRange_iff (by omega_only [hwa, g.hB, g.sp, hS, g.w0, g.hW]), hwa] at hq
        exact .inr (.inr ⟨by omega_only [hq, g.hB, g.hW, g.sp, hS], by omega_only [hq, g.hB, g.hG, g.sp, hS]⟩)
    refine CallFrame.step hfx1.cf hpc1 hra hP (X := LoW SX m st1.data.dmem)
      (fun d' hq => ⟨hXq d' hq.1 hq.2, hq.1.2.2⟩) (lo_ws hpre (by omega) hk1 fun _ h => h)
      fun st' hpc' hsp' hq hcf' hcs => .done _ ?_
    have hf' := hXq _ hq.1 hq.2
    obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
    obtain ⟨hF, -, hadd, -⟩ := hok h0
    rw [hsz] at hF hadd
    have hlv : ∀ q, (m.dmem.get? q).isSome → live st'.data.dmem q = live st1.data.dmem q := fun q hq' =>
      hadd.2 q fun e => by
        have h1 := hk1 q hq'
        rw [e, ← BitVec.add_zero (reg st'.data .rax), hF.2.1 0 (by have := Nat.two_pow_pos (argsOf m).ld; omega)]
          at h1
        exact absurd h1 (by decide)
    obtain ⟨hfx', kw2⟩ := loKeep hpre (by omega) hfx1 hcf' hf' (fun _ h => h) hlv
      fun r => Reg0Alloc.regInv_adds r hsv.2.1 (by have := Nat.two_pow_pos (argsOf m).ld; omega) hF hadd
    have hkp : ∀ r, r ∈ [Reg64.rdx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k1 hr
    refine ⟨hpc', hfx', ?_, fun l hl => ?_, ?_, ?_, fun j hj => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsp', hs1, G_B0, BitVec.add_assoc]; rfl
    · rw [kw2 _ (by omega), fw_lim hBn hf1 (by omega) (by simp only [List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; omega)]
      exact hH.st l hl
    · rw [kw2 _ (by omega), fwB, hW 1080 (by omega), m1080]
      exact hH.kr.r14
    · rw [kw2 _ (by omega), fwB, hW 1088 (by omega), m1088]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BinOp.apply .mul .W64 (st.data.regs.get64 .r13)
        (BitVec.ofNat 64 18446744073709551480)) = _
      have h1 := Nat.div_mul_le_self (8 * (argsOf m).lw - 8 * (argsOf m).rw) 136
      have h2 : 136 * (argsOf m).zb ≤ 8 * (argsOf m).lw := by unfold Args.zb; omega
      have h3 := an.lw8
      rw [hH.kr.r15, hH.kr.r13, img_eval h2 (by omega)]
      rfl
    · rw [kw2 _ (by omega), fwB]
      obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      · rw [hW 352 (by omega), m352]; rfl
      · rw [hW 360 (by omega), m360]; rfl
      · rw [hW 368 (by omega), m368]; rfl
      · rw [hW 376 (by omega), m376]; rfl
    · refine ⟨h0, hF.1, hF.2.2.1, hF.2.2.2, fun i hi => ?_, hadd.1⟩
      cases hq : m.dmem.get? (reg st'.data .rax + BitVec.ofNat 64 i) with
      | none => rfl
      | some x =>
        have := hk1 _ (by rw [hq]; rfl)
        rw [hF.2.1 i hi] at this
        exact absurd this (by decide)
    · rw [hcs .rbx rfl]
      exact (reg_of hm1 rbx1).trans ((eval_ptr (sz := 1168) rfl 880).trans (G_off m 864).symm)
    · rw [hcs .r12 rfl]
      exact (reg_of hm1 r121).trans ((eval_ptr (sz := 1168) rfl 352).trans (G_off m 336).symm)
    · rw [hcs .rbp rfl, hkp .rbp (by simp)]; exact hH.kr.rbp
    · rw [hcs .r15 rfl, reg_of hm1 r151]; exact ha

end

end

end X86.Pilot.WhirCommit
