module

public import X86.Pilot.NC35TurnRingTDefs
public import X86.Pilot.NC35TurnRingTWT
public import X86.Pilot.NC35FinRingKit
import all X86.Pilot.NC35TurnRingTW
import all X86.Pilot.NC35TurnRingTWT

/-!
# `Terms::project`'s pool task (`New_call_35`): the transpose

From past the tag test (490, `R490`): `transpose_bits` of `words` into the eight columns at frame 4768 (each bit
decided, `NC35TurnRingTWT.col_all`), then `memset(G + 1696, 0, 1024)`, to the fold's start (537). The walk keeps the
inner loop's flag (`movb $1, %sil`) symbolic on the first turn; its exit there is refuted from the flag's bit.
-/

namespace X86.Pilot.NC35TurnRingT490

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnWalks X86.Pilot.NC35TurnRingTDefs
open X86.Pilot.NC35TurnRingTW X86.Pilot.NC35TurnRingTWT X86.Pilot.VecBytes X86.Pilot.NC35TurnRingTNF
open X86.Pilot.NC35FinRingKit (InWin win_app walk_win ms_pre call_win win_stk win_fr fwd_winP)

@[expose] public section

/-- `bsum` over equal bits. -/
theorem bsum_congr {f g : Nat → Bool} : ∀ n, (∀ k < n, f k = g k) → bsum f n = bsum g n
  | 0, _ => rfl
  | n + 1, h => by
    unfold bsum
    rw [bsum_congr n fun k hk => h k (by omega), h n (by omega)]

theorem byte_bsum : ∀ x < 256, (BitVec.ofNat 8 x).toNat = bsum (fun k => (BitVec.ofNat 8 x).getLsbD k) 8 := by
  decide +kernel

/-- A byte is the sum of its bits. -/
theorem toNat_bsum (x : BitVec 8) : x.toNat = bsum (fun k => x.getLsbD k) 8 := by
  have := byte_bsum x.toNat x.isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- The inner loop's flag on the first turn: `movb $1, %sil` sets its bit. -/
theorem flag_rsi [Labels] (E : Env) : (SBool.cmp .eq .W8 (.bin .and .W8 (.un .trunc .W32 (.bin .merge .W8 (.reg .rsi)
    (.lit 1))) (.lit 1)) (.lit 0)).not.eval E = true := by
  show (!(low .W8 (BinOp.apply .and .W8 (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (E.regs .rsi)
    (BitVec.ofNat 64 1))) (BitVec.ofNat 64 1)) == low .W8 (BitVec.ofNat 64 0))) = true
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  intro h
  have := congrArg (fun v => v.getLsbD 0) h
  simp [BinOp.apply, UnOp.apply, low, ext, BitVec.replaceLow, Width.bits] at this
  rw [BitVec.getElem_append] at this
  simp at this

variable [AllocModel] [XHost]

/-- **The transpose** (490 to 537). -/
theorem step490 {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem} {A : Alc} {b : Nat} (st : MachineState)
    (hR : R490 k m t h d0 A b st) : Eventually (stepX) (R537 k m t h d0 A b) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hG := hR.rg
  have hF := hG.fx
  have hB := hF.bd
  have hk := hB.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) (Host.addrOf (k + 537)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have h11 : st.data.regs.get64 .r11 = F m + BitVec.ofNat 64 224 := hR.vk.r11.trans (f_g m 192).symm
  have h15 : st.data.regs.get64 .r15 = F m + BitVec.ofNat 64 576 := hB.r15.trans (f_g m 544).symm
  have hm : Match E S490 st.data := by
    unfold S490 NC35TurnRingTW.vkS
    refine ((((?_ : Match E _ st.data).withVReg .mm4 ?_).withVReg .mm5 ?_).withVReg .mm6 ?_).withVReg .mm7 ?_
    · match_with [hrsp, h11, h15] [hal]
    · exact hR.vk.v4
    · exact hR.vk.v5
    · exact hR.vk.v6
    · exact hR.vk.v7
  ok_split w490_ok with adi adx asp a15 akp aww arg
  walk_open hp w490 hwf hR.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hk1 := hm1.kept hwf
    have hf1 := walk_win hpre (frR hm1 hwf aww (r := 0) rfl (by decide)) (by decide)
    have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 asp).trans (eval_ptr rfl 24)
    have hsp1n : (rspOf st1.data).toNat + 8 = (G m).toNat := by
      rw [hsp1, f_add hpre (by decide)]; omega_only [f0, g3]
    have hdst : Memset.dst st1.data = G m + BitVec.ofNat 64 1696 :=
      (reg_of hm1 adi).trans ((eval_ptr rfl 1728).trans (f_g m 1696))
    have hlen : Memset.len st1.data = 1024 := by
      show (st1.data.regs.get64 .rdx).toNat = _
      rw [reg_of hm1 adx]; rfl
    have hdf1 : st1.data.df = false := hm1.df.trans (hB.cf.df.trans hpre.df)
    have hP1 := ms_pre hpre (hk.trans hk1) (o := 1696) (n := 1024) (by decide) hdst hlen hsp1n hdf1
    refine call_leaf hpc1 hms hP1 fun st2 hpc2 hsp2 hQ => ?_
    obtain ⟨-, -, hf2, hsv2⟩ := hQ
    have hf2' : SameOutside st1.data.dmem st2.data.dmem (InWin m [(1696, 1696 + 1024)]) :=
      hf2.mono fun q h => call_win hpre (by decide) hsp1n q (by rw [hdst, hlen] at h; exact h)
    have hsp2' : rspOf st2.data = G m := (rsp_back hsp1 hsp2).trans (f32 m)
    have hf := win_app hf1 hf2'
    have hr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14], st2.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => by
        have hcq : calleeSaved q = true := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [hsv2.1 q hcq]; exact reg_all hm1 akp hq
    have hD2 := fd_stk hpre (hF.fd hR.r12) hf (fun q h => win_stk hpre h) _ (fun q h => win_fr h)
      (by decide +kernel) (by decide +kernel) (hk1.trans hsv2.2.1) (hsv2.2.2.trans hm1.df) hsp2'
      ((hr .rbp (by simp)).trans hB.rbp)
      ((hsv2.1 .r15 rfl).trans ((reg_of hm1 a15).trans ((eval_ptr rfl 576).trans (f_g m 544))))
      ((hr .r12 (by simp)).trans hR.r12)
    refine .done _ ⟨hpc2, ⟨Fd.fdR hD2, hG.lt, (hr .rbx (by simp)).trans hG.rbx,
      (fwd_winP hpre hf (o := 96) (by decide) (by decide +kernel)).trans hG.w96,
      (fwd_winP hpre hf (o := 128) (by decide) (by decide +kernel)).trans hG.w128,
      (fwd_winP hpre hf (o := 176) (by decide) (by decide +kernel)).trans hG.w176⟩,
      (hr .r12 (by simp)).trans hR.r12, (hr .r13 (by simp)).trans hR.r13, (hr .r14 (by simp)).trans hR.r14, hR.nz,
      hR.untag, ps_stk hpre hB.k0 hB.heap hf (fun q h => win_stk hpre h) hR.ps, fun j hj n hn => ?_⟩
    have hcol := col_all j hj
    unfold colOk at hcol
    have hsrc : ∀ kk < 8, symBitT 40 (loadSym w490.S0.mem 0 (4800 + 64 * j + n) 1) kk =
        some ⟨false, [.bit 0 (1216 + 64 * j + 8 * kk + n / 8) (n % 8)]⟩ := fun kk hkk =>
      beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hcol n (List.mem_range.mpr hn)) kk
        (List.mem_range.mpr hkk))
    have hb := region_bits hm1 hwf (r := 0) (sz := 5920) (by rw [arg]; rfl) (by omega_only [hj, hn])
      (src := fun kk => (0, 1216 + 64 * j + 8 * kk + n / 8, n % 8)) hsrc
    have hw : ∀ kk < 8, (VecBytes.memByte E.mem0 (E.base 0 + BitVec.ofNat 64 (1216 + 64 * j + 8 * kk + n / 8))).getLsbD
        (n % 8) = (blk m t h (8 * j + kk)).getLsbD n := fun kk hkk => by
      have hl := load_bit E (r := 0) (o := 1216 + 64 * j + 8 * kk) (n := 8) hn
      simp only [show decide (n < 8 * 8) = true from decide_eq_true (by omega_only [hn]), Bool.true_and] at hl
      rw [← hl, load_eq (r := 0) rfl hmF (by omega_only [hj, hkk]),
        show 1216 + 64 * j + 8 * kk = (1184 + 8 * (8 * j + kk)) + 32 by omega_only [], f_g]
      exact congrArg (fun v => v.getLsbD n) (hF.wd (8 * j + kk) (by omega_only [hj, hkk]))
    have e := g_add hpre (o := 4768 + 64 * j + n) (by omega_only [hj, hn])
    have e2 : VecBytes.memByte st2.data.dmem (G m + BitVec.ofNat 64 (4768 + 64 * j + n)) =
        VecBytes.memByte st1.data.dmem (G m + BitVec.ofNat 64 (4768 + 64 * j + n)) := by
      unfold VecBytes.memByte
      rw [hf2' _ fun hx => ?_]
      rcases hx.2 with ⟨w, hw', _, c, _⟩ | c
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        subst hw'
        rw [e] at c
        omega_only [c]
      · rw [e] at c; omega_only [c]
    rw [e2, show G m + BitVec.ofNat 64 (4768 + 64 * j + n) = E.base 0 + BitVec.ofNat 64 (4800 + 64 * j + n) by
      rw [Env.base_eq rfl, show 4800 + 64 * j + n = (4768 + 64 * j + n) + 32 by omega_only [], f_g], toNat_bsum]
    unfold colByte
    exact bsum_congr 8 fun kk hkk => (hb kk hkk).trans (hw kk hkk)
  · exfalso
    have hc := hc1
    simp only [CondsOk, AllOf] at hc
    exact absurd ((flag_rsi E).symm.trans hc.1) (by decide)

end

end X86.Pilot.NC35TurnRingT490
