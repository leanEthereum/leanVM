module

public import X86.Pilot.WhirCommitPBD
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: `s`'s powers

`pbPow`: from `P101`, `u101` writes `s[j] = 1 << j` for `j < 63` and tests `log_domain`: `standard`'s outer head
with no step done (`T120 0`), or for `log_domain = 0` `encode`'s division (`D206`, as `pcClose`'s last step).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPBWalks
open X86.Pilot.WhirCommitPCWalks (bS)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **`s`'s powers**, then the outer head or the division. -/
theorem pbPow {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) {m : MachineData} (hpre : Pre SX m)
    {st : MachineState} (hP : P101 SX k m st) :
    Eventually stepX (fun st' => T120 SX k m 0 st' ∨ D206 SX k m st') st := by
  have g := geo hpre (by omega)
  have hk := hP.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hP.rsp.trans (G_B0 m)
  have hr12 : st.data.regs.get64 .r12 = B0 m + BitVec.ofNat 64 352 := by rw [hP.r12, G_off]
  have hrbx := hP.rbx
  have hr14 := hP.r14
  have hld := (ld_le hpre).1
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E S101 st.data := by match_with using [S101] [hrsp, hr12, hrbx, hr14] [hz0]
  have hL : ∀ o, o + 8 ≤ 1168 → (Sym.load 0 o 8).eval E = word st.data.dmem (B0 m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl hBm ho
  have hL24 : (Sym.load 0 24 8).eval E = BitVec.ofNat 64 (argsOf m).ld := ld_load hpre (by omega) hP.fx
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 24 8) (.load 0 24 8)) (.lit 0)).eval E =
      decide ((argsOf m).ld = 0) :=
    eqN_eval E (a := .bin .and .W64 (.load 0 24 8) (.load 0 24 8)) (b := .lit 0)
      (by show BinOp.apply .and .W64 ((Sym.load 0 24 8).eval E) ((Sym.load 0 24 8).eval E) = _
          rw [hL24]; simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]) rfl (by omega) (by decide)
  ok_split u101_ok with pw0 pw1 k0 rax0 rdx0 rsi0 rsp0 r80 rdi0 w216 w152 w136 w128 w144 ww0 rg0 rsp1 r121 r131 r151
    rbp1 r141 w120 w56 ww1 rg1
  have pwj : ∀ (S : SState), pw S = true → ∀ j < 63, loadSym S.mem 0 (352 + 8 * j) 8 = .lit (2 ^ j) :=
    fun S h j hj => by
      unfold pw at h
      exact beq_iff_eq.mp (List.all_eq_true.mp h j (List.mem_range.mpr hj))
  wc_open hp u101 hwf hP.pc hm [] as st1 hm1 hc1 hpc1
  · -- `log_domain = 0`: the division
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 24 8) (.load 0 24 8)) (.lit 0)).eval E = true := hc1.1
    rw [hz] at h1
    have h0 : (argsOf m).ld = 0 := by simpa using h1
    obtain ⟨hfx1, hf1⟩ := Fx.walk hpre (by omega) hP.fx hm1 hwf ww0 rfl rfl rfl rfl rfl
    obtain ⟨hn1, -, -⟩ := frameKeep hpre (by omega) hP.nf hf1 (hm1.kept hwf) rfl
    have hW : ∀ o, o + 8 ≤ 1168 → word st1.data.dmem (B0 m + BitVec.ofNat 64 o) =
        (loadSym u101.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1168) (by rw [rg0]; rfl) rfl ho
    have e72 : word st.data.dmem (B0 m + BitVec.ofNat 64 88) = reg m .rdx := by
      rw [show (88 : Nat) = 72 + 16 from rfl, ← G_off]
      exact hP.fx.ew (72, _) (by unfold etbl; exact .tail _ (.tail _ (.head _)))
    have e192 : word st.data.dmem (B0 m + BitVec.ofNat 64 208) = reg m .rcx := by
      rw [show (208 : Nat) = 192 + 16 from rfl, ← G_off]
      exact hP.fx.ew (192, _) (by unfold etbl; exact .tail _ (.tail _ (.tail _ (.head _))))
    have kw : ∀ o, 8 ≤ o → o + 24 ≤ 128 → fw m st1.data.dmem o = fw m st.data.dmem o := fun o h1 h2 =>
      fw_lim hBn hf1 (by omega) (by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Bool.or_eq_true, decide_eq_true_eq]; omega)
    obtain ⟨eq1, eq2, eq3⟩ := lmByte hpre hSX hP.fx.fr
    have hb := hm1.bytesAt_write (r := 0) (o := 23) (n := 1) (b := B0 m) (sz := 1168) rfl (by omega) (v := bS)
      fun i hi => by rw [show i = 0 by omega]; exact u101_b23
    have hbv : byteOf (bS.eval E) 0 = (m.dmem.get? (rspOf m + BitVec.ofNat 64 16)).getD 0 := by
      show byteOf (UnOp.apply .trunc .W8 (BinOp.apply .merge .W8 (E.regs .rdi)
        (UnOp.apply .trunc .W8 ((Sym.load 0 1160 1).eval E)))) 0 = _
      rw [byte_lm, Env.base_eq rfl]
      show (st.data.dmem.get? _).getD 0 = _
      rw [eq1, eq2]
    refine .done _ (.inr ⟨hpc1, hfx1, hn1, ?_, fun i hi => absurd hi (by omega), ⟨?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · exact (reg_of hm1 rsp0).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)
    · rw [kw 16 (by omega) (by omega), fwB, fwB]
      show word st1.data.dmem (B0 m + BitVec.ofNat 64 128) = word st.data.dmem (B0 m + BitVec.ofNat 64 32)
      rw [hW 128 (by omega), w128]; exact hL 32 (by omega)
    · rw [kw 24 (by omega) (by omega), fwB, fwB]
      show word st1.data.dmem (B0 m + BitVec.ofNat 64 136) = word st.data.dmem (B0 m + BitVec.ofNat 64 40)
      rw [hW 136 (by omega), w136]; exact hL 40 (by omega)
    · rw [kw 32 (by omega) (by omega), fwB, fwB]
      show word st1.data.dmem (B0 m + BitVec.ofNat 64 144) = word st.data.dmem (B0 m + BitVec.ofNat 64 48)
      rw [hW 144 (by omega), w144]; exact hL 48 (by omega)
    · rw [fwB]
      show word st1.data.dmem (B0 m + BitVec.ofNat 64 152) = _
      rw [hW 152 (by omega), w152]; exact hL24
    · rw [fwB]
      show word st1.data.dmem (B0 m + BitVec.ofNat 64 216) = _
      rw [hW 216 (by omega), w216, hL 208 (by omega)]; exact e192
    · rw [G_off]
      show st1.data.dmem.get? (B0 m + BitVec.ofNat 64 23) = _
      have h0 := hb 0 (by simp)
      rw [BitVec.add_zero] at h0
      rw [h0]
      simp only [List.getElem_map, List.getElem_range]
      rw [hbv]
      revert eq3
      cases m.dmem.get? (rspOf m + BitVec.ofNat 64 16) <;> simp
    · exact (reg_of hm1 rax0).trans ((hL 88 (by omega)).trans e72)
    · exact (reg_of hm1 rdx0).trans rfl
    · exact (reg_of hm1 rsi0).trans ((hL 208 (by omega)).trans e192)
    · exact (reg_of hm1 r80).trans ((hL 88 (by omega)).trans e72)
    · rw [reg_of hm1 rdi0, ← byte_trunc]
      exact hbv
  · -- the outer head, no step done
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 24 8) (.load 0 24 8)) (.lit 0)).eval E = false :=
      hc1.1
    rw [hz] at h1
    have h0 : (argsOf m).ld ≠ 0 := by simpa using h1
    obtain ⟨hfx1, hf1⟩ := Fx.walk hpre (by omega) hP.fx hm1 hwf ww1 rfl rfl rfl rfl rfl
    obtain ⟨hn1, -, -⟩ := frameKeep hpre (by omega) hP.nf hf1 (hm1.kept hwf) rfl
    have hW : ∀ o, o + 8 ≤ 1168 → word st1.data.dmem (B0 m + BitVec.ofNat 64 o) =
        (loadSym u101.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1168) (by rw [rg1]; rfl) rfl ho
    refine .done _ (.inl ⟨hpc1, hfx1, hn1, by omega, ?_, ?_, ?_, fun j hj => ?_,
      fun i' hi' => absurd hi' (Nat.not_lt_zero _), (reg_of hm1 r131).trans rfl, ?_, ?_, ?_, ?_⟩)
    · exact (reg_of hm1 rsp1).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)
    · rw [fw_lim hBn hf1 (o := 24) (by omega) rfl, fwB, fwB]
      show word st1.data.dmem (B0 m + BitVec.ofNat 64 56) = word st.data.dmem (B0 m + BitVec.ofNat 64 40)
      rw [hW 56 (by omega), w56]; exact hL 40 (by omega)
    · rw [fwB]
      show word st1.data.dmem (B0 m + BitVec.ofNat 64 120) = _
      rw [hW 120 (by omega), w120, hL 48 (by omega)]
      exact (fwB m _ 32).symm.trans hP.nf.rl
    · rw [fwB, show 336 + 8 * j + 16 = 352 + 8 * j by omega, hW _ (by omega), pwj _ pw1 j hj]
      simp only [sSt, hj, ite_true]
      rfl
    · exact (reg_of hm1 r121).trans ((eval_ptr (sz := 1168) rfl 360).trans (G_off m (344 + 8 * 0)).symm)
    · rw [reg_of hm1 rbp1]
      show BinOp.apply .add .W64 ((Sym.load 0 24 8).eval E) (BitVec.ofNat 64 18446744073709551614) = _
      have e : BitVec.ofNat 64 18446744073709551614 = -BitVec.ofNat 64 2 := by decide
      rw [hL24, e]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.sub_eq_add_neg]
    · rw [reg_of hm1 r141]
      show BinOp.apply .add .W64 ((Sym.load 0 24 8).eval E) (BitVec.ofNat 64 18446744073709551615) = _
      have e : BitVec.ofNat 64 18446744073709551615 = -BitVec.ofNat 64 1 := by decide
      rw [hL24, e]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.sub_eq_add_neg, ofNat_sub1 (by omega) (by omega), Nat.sub_zero]
    · rw [reg_of hm1 r151]
      show BitVec.ofNat 64 0 = BitVec.ofNat 64 (rowAt _ 0)
      unfold rowAt
      simp

/-- **`PBOk`**: the leaves' block, the zero leaves, the rows' vector, `s` cleared, `s`'s powers. -/
theorem pbOk {SX k D : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post)) (hd : DispatchKit.DispatchSpec D)
    (h34 : Spec (Labels.label WhirCommitWalks.t34L) Filled32.Pre Filled32.Post)
    (hz : (Labels.label WhirCommitWalks.t34L).toBitVec.toNat < 2 ^ 32)
    (hfe : Spec (Labels.label feL) FromElemF64.Pre FromElemF64.PostLv)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post) (hSX : 296 ≤ SX) (hS : stack + 304 ≤ SX)
    (hD : D + 8 ≤ SX) : PBOk SX k := fun _ hpre _ hH =>
  (pbAlloc hp hra hSX hS hpre hH).bind fun _ h1 => (pbDisp hp hd h34 hz hSX hD hpre h1).bind fun _ h2 =>
    (pbElem hp hfe hSX hS hpre h2).bind fun _ h3 => (pbSet hp hms hSX hpre h3).bind fun _ h4 => pbPow hp hSX hpre h4

end

end

end X86.Pilot.WhirCommit
