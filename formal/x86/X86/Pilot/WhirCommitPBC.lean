module

public import X86.Pilot.WhirCommitPBB
public import X86.Pilot.WhirCommitPCB
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: the rows' vector

`pbElem`: from `P81`, `w81` stores the hasher's address, `log_domain`, the leaves' pointer and `leaf_words` in the
frame, passes `log_domain < 64` and calls `from_elem(&rows, nRows)` (`FromElemF64.PostLv`: the registry kept but at
the new buffer), to `P96`, where `NFix` holds.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitWalks
open X86.Pilot.ExtKit (capW ptrW)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The rows' vector**: `w81` and `from_elem(nRows)`. -/
theorem pbElem {SX k : Nat} (hp : Placed code k) (hfe : Spec (Labels.label feL) FromElemF64.Pre FE64Rg)
    (hSX : 296 ≤ SX) (hS : stack + 304 ≤ SX) {m : MachineData} (hpre : Pre SX m) {st : MachineState}
    (hP : P81 SX k m st) : Eventually stepX (P96 SX k m) st := by
  have g := geo hpre (by omega)
  have hk := hP.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hP.rsp.trans (G_B0 m)
  have hrbx : st.data.regs.get64 .rbx = B0 m + BitVec.ofNat 64 880 := by rw [hP.rbx, G_off]
  have hr12 : st.data.regs.get64 .r12 = B0 m + BitVec.ofNat 64 352 := by rw [hP.r12, G_off]
  have hld := (ld_le hpre).1
  have hnr : nRows (argsOf m).ld ≤ 56 * 56 := by
    unfold nRows
    have : (argsOf m).ld * ((argsOf m).ld - 1) ≤ 56 * 56 := Nat.mul_le_mul (by omega) (by omega)
    omega
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) (Host.addrOf (k + 96)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E S81 st.data := by match_with using [S81] [hrsp, hrbx, hr12] [hz0]
  have hL24 : (Sym.load 0 24 8).eval E = BitVec.ofNat 64 (argsOf m).ld := ld_load hpre (by omega) hP.fx
  ok_split w81_ok with k0 rax0 rbx0 rsp0 r120 n304 ww0 rg0 k1 rax1 rbx1 rsi1 rdi1 rsp1 r121 ret1 m288 m192 m80 m304
    ww1 rg1
  wc_open hp w81 hwf hP.pc hm [] as st1 hm1 hc1 hpc1
  · -- `log_domain < 64` fails: refuted
    exfalso
    have h1 : (SBool.not (.cmp .ult .W64 (.load 0 24 8) (.lit 64))).eval E = true := hc1.1
    rw [SBool.eval, ultN_eval E hL24 (y := 64) rfl (by omega) (by omega)] at h1
    simp at h1
    omega
  · -- the call
    obtain ⟨hfx1, hf1⟩ := Fx.walk hpre (by omega) hP.fx hm1 hwf ww1 rfl rfl rfl rfl rfl
    have hk1 := hfx1.cf.kept
    have hks : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    obtain ⟨hBm1, -⟩ := frame_ok hpre (by omega) hk1
    have hW : ∀ o, o + 8 ≤ 1168 → word st1.data.dmem (B0 m + BitVec.ofNat 64 o) =
        (loadSym w81.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1168) (by rw [rg1]; rfl) rfl ho
    have kw1 : ∀ o, o + 8 ≤ 1152 → (o + 24 ≤ 80 ∨ 88 ≤ o + 16) → (o + 24 ≤ 192 ∨ 200 ≤ o + 16) →
        (o + 24 ≤ 288 ∨ 312 ≤ o + 16) → 8 ≤ o → fw m st1.data.dmem o = fw m st.data.dmem o := fun o h1 h2 h3 h4 h5 =>
      fw_lim hBn hf1 h1 (by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq]; omega)
    have hs1 : rspOf st1.data = B0 m + BitVec.ofNat 64 8 := (reg_of hm1 rsp1).trans (eval_ptr (sz := 1168) rfl 8)
    have e8 : (B0 m + BitVec.ofNat 64 8).toNat = (B0 m).toNat + 8 := frame_nat hBn (by decide)
    have hkr : ∀ r, r ∈ [Reg64.rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k1 hr
    -- the leaves at the call
    have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf1 fun i hi hx => by
      have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [g.b0, hi])
      obtain ⟨pr, hpr, h1, h2⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rw [e] at h1 h2
      rcases hpr with rfl | rfl | rfl | rfl | rfl <;> (dsimp only at h1 h2; omega_only [h1, h2, hi, g.w0, g.wG, g.hB,
        g.hW, g.sp, hSX])
    have hlb : Blk m.dmem st1.data.dmem (st.data.regs.get64 .r14) (32 * 2 ^ (argsOf m).ld) :=
      ⟨hP.lb.ne, hP.lb.nw, hP.lb.map.of_kept hks, hP.lb.rg, hP.lb.fresh, (hlv1 _).trans hP.lb.lv⟩
    have hnw := hlb.nw
    unfold NoWrap at hnw
    have hout := blk_out hpre hlb (by have := Nat.two_pow_pos (argsOf m).ld; omega)
    have hlz : ∀ t < 2 ^ (argsOf m).ld, ∀ j < 4,
        word st1.data.dmem (st.data.regs.get64 .r14 + BitVec.ofNat 64 (32 * t + 8 * j)) = 0 := fun t ht j hj => by
      rw [← hP.lz t ht j hj]
      refine hf1.word fun i hi hx => ?_
      obtain ⟨pr, hpr, h1, h2⟩ := hx
      have hle : 32 * t + 32 ≤ 32 * 2 ^ (argsOf m).ld := by omega
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at h1 h2
      have := List.all_eq_true.mp (show [(0, 8, 16), (0, 80, 88), (0, 192, 200), (0, 288, 296), (0, 304, 312)].all
        (fun p => decide (p.2.2 ≤ 1144)) = true from rfl) pr hpr
      simp only [decide_eq_true_eq] at this
      omega_only [h1, h2, this, hout, hi, hj, hle, g.hB, g.hW, g.sp, hSX]
    -- `from_elem`'s precondition
    have hn1 : FromElemF64.nOf st1.data = nRows (argsOf m).ld := by
      unfold FromElemF64.nOf
      rw [reg, reg_of hm1 rsi1]
      show (BinOp.apply .shr .W64 (BinOp.apply .mul .W64 (if CmpOp.apply .ult .W64 ((Sym.load 0 24 8).eval E)
        (BitVec.ofNat 64 1) = true then BitVec.ofNat 64 0 else BinOp.apply .sub .W64 ((Sym.load 0 24 8).eval E)
        (BitVec.ofNat 64 1)) ((Sym.load 0 24 8).eval E)) (BitVec.ofNat 64 1)).toNat = _
      have hl : (BitVec.ofNat 64 (argsOf m).ld).toNat = (argsOf m).ld := by rw [BitVec.toNat_ofNat]; omega
      rw [hL24, nrows_eval _ (by rw [hl]; omega), hl, BitVec.toNat_ofNat]
      omega
    have ho1 : FromElemF64.outOf st1.data = G m + BitVec.ofNat 64 16 := by
      unfold FromElemF64.outOf; rw [reg]
      exact (reg_of hm1 rdi1).trans ((eval_ptr (sz := 1168) rfl 32).trans (G_off m 16).symm)
    have hwf1 : (FromElemF64.W st1.data).toNat = (B0 m).toNat + 8 - (stack + 296) := by
      unfold FromElemF64.W; rw [hs1, toNat_below (by rw [e8]; omega_only [g.hB, g.sp, hS]), e8]
    have hoN : (G m + BitVec.ofNat 64 16).toNat = (B0 m).toNat + 32 := by rw [G_off, frame_nat hBn (by omega)]
    obtain ⟨oM, oN⟩ : Mapped st1.data.dmem (G m + BitVec.ofNat 64 16) 24 ∧ NoWrap (G m + BitVec.ofNat 64 16) 24 := by
      rw [G_off]; exact frame_part hBm1 hBn (Kept.refl _) (by omega) (by omega)
    obtain ⟨wM, wN⟩ := part_ok hpre.wMap hpre.wNw hk1 (b := FromElemF64.W st1.data) (n := stack + 304)
      (by omega_only [hwf1, g.hB, g.hW, g.sp, hS]) (by omega_only [hwf1, g.hB, g.hW, g.sp, hS])
    have hPre : FromElemF64.Pre st1.data := by
      refine ⟨by rw [hs1, e8]; omega_only [g.hB, g.sp, hS], by rw [hs1, e8]; omega_only [hz0], wM, wN, ?_, ?_, ?_, ?_,
        ?_, by rw [hn1]; omega, hfx1.cf.df.trans hpre.df⟩
      · unfold Apart; rw [hwf1]; omega_only [g.wG, g.hB, g.hW, g.sp, g.w0, hS]
      · rw [ho1]; exact oM
      · rw [ho1]; exact oN
      · rw [ho1]; unfold Apart; rw [hoN, hwf1]; omega_only [g.hB, g.sp, hS]
      · rw [ho1]; unfold Apart; rw [hoN]; omega_only [g.wG, g.hB, g.hW, g.sp, g.w0, hSX]
    -- what it writes
    let X : BitVec 64 → Prop := fun q => InRange (G m + BitVec.ofNat 64 16) 24 q ∨ LoW SX m st1.data.dmem q
    have hXf : ∀ d', FromElemF64.PostLv st1.data d' → SameOutside st1.data.dmem d'.dmem X := fun d' hq =>
      hq.1.2.2.2.2.2.2.1.mono fun q h => by
        rcases h with h | h | h | h
        · rw [ho1] at h; exact .inl h
        · exact .inr (.inr (.inl h))
        · rw [inRange_iff (by omega_only [hwf1, g.hB, g.w0, g.hW, g.sp, hS]), hwf1] at h
          exact .inr (.inr (.inr ⟨by omega_only [h, g.hB, g.hW, g.sp, hS], by omega_only [h, g.hB, g.hG, g.sp, hS]⟩))
        · exact .inr (.inl h)
    have hXo : ∀ o, o + 8 ≤ 1152 → (o + 8 ≤ 16 ∨ 40 ≤ o) → ∀ j < 8, ¬X (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
      fun o ho h2 j hj hx => by
        rcases hx with hx | hx
        · have e := frame_word_nat hBn ho hj
          rw [inRange_iff (by omega_only [hoN, hBn']), hoN, e] at hx
          omega_only [hx, h2, hj]
        · exact lo_fw hpre (by omega) hk1 ho j hj hx
    refine CallFrame.step hfx1.cf hpc1 hfe hPre (X := X) (fun d' hq => ⟨hXf d' hq.1, hq.1.1.2.2.2.2.2.2.2⟩)
      (fun w hw j hj hx => ?_) fun st' hpc' hsp' hq hcf' hcs => .done _ ?_
    · have ho : w.1 + 8 ≤ 1152 ∧ 40 ≤ w.1 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact hXo _ ho.1 (.inr ho.2) j hj hx
    have hf' := hXf _ hq.1
    have hlvC := FromElemF64.PostLv.lvC hq.1
    obtain ⟨⟨⟨hlen, hcap, hcb, hfr, -, -, -, hsv⟩, -⟩, hrg⟩ := hq
    rw [hn1] at hcap
    -- the registry: kept but at the new buffer
    have hpq : ∀ q, (st1.data.dmem.get? q).isSome → FromElemF64.capO st1.data st'.data ≠ 0 →
        q ≠ FromElemF64.ptrO st1.data st'.data := fun q hq hc e => by
      obtain ⟨-, hF, -⟩ := hfr hc
      have := hF.2.1 0 (by omega)
      rw [BitVec.add_zero, ← e] at this
      rw [this] at hq
      exact absurd hq (by decide)
    have hlvq : ∀ q, (st1.data.dmem.get? q).isSome → live st'.data.dmem q = live st1.data.dmem q := fun q hq =>
      hlvC q (hpq q hq) hq
    have hfx' : Fx SX m st'.data := by
      refine hfx1.call hcf' hf' (fun q h => ?_) (fun w hw j hj hx => ?_) (fun q hq => hlvq q (hk1 q hq)) hrg
      · rcases h with h | h
        · rw [inRange_iff (by omega_only [hoN, hBn']), hoN] at h
          exact .inl ((inW hpre (by omega)).mpr (by omega_only [h, g.hB, g.hW, g.sp, hSX]))
        · exact lo_xf hpre (by omega) hk1 h
      · have ho : w.1 + 8 ≤ 1152 ∧ (w.1 + 8 ≤ 16 ∨ 40 ≤ w.1) := by
          simp only [etbl, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp
        exact hXo _ ho.1 ho.2 j hj hx
    have kw2 : ∀ o, o + 8 ≤ 1152 → (o + 8 ≤ 16 ∨ 40 ≤ o) → fw m st'.data.dmem o = fw m st1.data.dmem o :=
      fun o ho h2 => fw_keep hf' (hXo o ho h2)
    have eO : ∀ o, G m + BitVec.ofNat 64 (16 + o) = FromElemF64.outOf st1.data + BitVec.ofNat 64 o := fun o => by
      rw [ho1, BitVec.add_assoc, ← BitVec.ofNat_add]
    have f16 : (fw m st'.data.dmem 16).toNat = FromElemF64.capO st1.data st'.data := by
      unfold fw FromElemF64.capO capW; rw [ho1]
    have f24 : fw m st'.data.dmem 24 = FromElemF64.ptrO st1.data st'.data := by
      unfold fw FromElemF64.ptrO ptrW; rw [show (24 : Nat) = 16 + 8 from rfl, eO]
    have hn0 : 0 < 32 * 2 ^ (argsOf m).ld := by have := Nat.two_pow_pos (argsOf m).ld; omega
    have hp1 : (st1.data.dmem.get? (st.data.regs.get64 .r14)).isSome := by
      have := hlb.map 0 hn0
      rwa [BitVec.add_zero] at this
    have hlb' : Blk m.dmem st'.data.dmem (st.data.regs.get64 .r14) (32 * 2 ^ (argsOf m).ld) :=
      ⟨hlb.ne, hlb.nw, hlb.map.of_kept hsv.2.1, hlb.rg, hlb.fresh, (hlvq _ hp1).trans hlb.lv⟩
    have f176 : fw m st'.data.dmem 176 = st.data.regs.get64 .r14 := by
      rw [kw2 _ (by omega) (by omega), fwB, hW 192 (by omega), m192]; rfl
    have hNF : NFix m st'.data.dmem := by
      refine ⟨fun l hl => ?_, ?_, ?_, ?_, fun t ht j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hc => ?_, fun hc => ?_⟩
      · rw [kw2 _ (by omega) (by omega), kw1 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hP.hs l hl
      · rw [kw2 _ (by omega) (by omega), kw1 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hP.rb
      · rw [kw2 _ (by omega) (by omega), kw1 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hP.im
      · rw [f176]; exact hlb'
      · rw [f176, ← hlz t ht j hj]
        refine hf'.word fun i hi hx => ?_
        have hle : 32 * t + 32 ≤ 32 * 2 ^ (argsOf m).ld := by omega
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        rcases hx with hx | hx
        · have e : (st.data.regs.get64 .r14 + BitVec.ofNat 64 (32 * t + 8 * j + i)).toNat =
              (st.data.regs.get64 .r14).toNat + (32 * t + 8 * j + i) := toNat_add_ofNat _ _ (by omega)
          rw [inRange_iff (by omega_only [hoN, hBn']), hoN, e] at hx
          omega_only [hx, hout, hi, hj, hle, g.hB, g.hW, g.sp, hSX]
        · exact lo_blk hpre (by omega) hlb hn0 (32 * t + 8 * j + i) (by omega) hx
      · rw [kw2 _ (by omega) (by omega), kw1 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hP.ln
      · rw [kw2 _ (by omega) (by omega), fwB, hW 80 (by omega), m80]; exact hP.r15
      · rw [kw2 _ (by omega) (by omega), fwB, hW 288 (by omega), m288]; exact hP.rbp
      · rw [kw2 _ (by omega) (by omega), fwB, hW 304 (by omega), m304]
        exact (eval_ptr (sz := 1168) rfl 880).trans (G_off m 864).symm
      · rw [f16]; exact hcap
      · rw [f16]; omega
      · unfold fw
        rw [show (32 : Nat) = 16 + 16 from rfl, eO, hlen]
        apply BitVec.eq_of_toNat_eq
        rw [← FromElemF64.nOf, hn1, BitVec.toNat_ofNat]
        omega
      · rw [f16] at hc ⊢
        rw [f24]
        obtain ⟨hne, hF, hl⟩ := hfr hc
        rw [Nat.mul_comm] at hF hl
        refine ⟨hne, hF.1, hF.2.2.1, hF.2.2.2, fun i hi => ?_, hl⟩
        cases hq : m.dmem.get? (FromElemF64.ptrO st1.data st'.data + BitVec.ofNat 64 i) with
        | none => rfl
        | some x =>
          have := hk1 _ (by rw [hq]; rfl)
          rw [hF.2.1 i hi] at this
          exact absurd this (by decide)
      · rw [f16] at hc ⊢
        rw [f24, f176]
        obtain ⟨-, hF, -⟩ := hfr hc
        rw [Nat.mul_comm] at hF
        exact AllocZeroed.fresh_apart hF (by omega) hlb.map hn0 hlb.nw
    refine ⟨hpc', hfx', hNF, ?_, ?_, ?_⟩
    · rw [hsp', hs1, G_B0, BitVec.add_assoc]; rfl
    · rw [hcs .rbx rfl, reg_of hm1 rbx1]; rfl
    · rw [hcs .r12 rfl]
      exact (reg_of hm1 r121).trans ((eval_ptr (sz := 1168) rfl 352).trans (G_off m 336).symm)

end

end

end X86.Pilot.WhirCommit
