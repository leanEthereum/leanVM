module

public import X86.Pilot.OSWLoopKit
public meta import X86.Code.F.Open_slot_weights_a7fa06b0
public meta import X86.Sym

/-!
# `slot_weights`: from `calloc` to the loop

`step54`: walk `v54` (the null check, the output's `Vec` written) to the outer head with `segment = 0` (`H78`), or,
`count = 0`, the tail jump to `free(segments)` and the caller (`tailFree`).
-/

namespace X86.Pilot.OSW

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.OSWWalks X86.Pilot.OSWWalksL X86.Code.F.Open_slot_weights_a7fa06b0

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [AllocModel] in
/-- The output's `Vec` as a walk writes it at region 1. -/
theorem out_of {E : Env} {S : SState} {d : MachineData} {m : MachineData} {p : BitVec 64} (hm : Match E S d)
    (hwf : E.WF) (hr : S.regions[1]? = some 24) (hb : E.regions[1]? = some (outOf m, 24))
    (hs : symsAt S 1 24 outW = true) (hbx : E.regs .rbx = BitVec.ofNat 64 (L m)) (hax : E.regs .rax = p) :
    Out m p d.dmem := by
  have hW := words_walk hm hwf hr hb hs
  have h0 := hW (0, (Sym.reg .rbx).eval E) (List.mem_map.mpr ⟨(0, .reg .rbx), by simp [outW], rfl⟩)
  rw [BitVec.add_zero] at h0
  exact ⟨h0.trans hbx,
    (hW (8, (Sym.reg .rax).eval E) (List.mem_map.mpr ⟨(8, .reg .rax), by simp [outW], rfl⟩)).trans hax,
    (hW (16, (Sym.reg .rbx).eval E) (List.mem_map.mpr ⟨(16, .reg .rbx), by simp [outW], rfl⟩)).trans hbx⟩

omit [XHostV] [AllocModel] in
/-- `c16 m 0`'s entries are the zero output's. -/
theorem valB_c0 (m : MachineData) (j : Nat) : valB m 0 j = valB m (c16 m 0) j := by
  rw [show c16 m 0 = 1600 * fOf m by simp [c16], valB_f]

/-- **From `calloc` to the loop**: walk `v54`. -/
theorem step54 {k D : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre D m) {blk p : BitVec 64} {st : MachineState} (hA : A54 k D m blk p st) :
    Eventually stepX (fun st' => H78 k D m blk p 0 st' ∨ Ret D m st') st := by
  have hs := hpre.stk
  obtain ⟨hsp0, hW, hB, hr8⟩ := geo hs
  have e := fr_eq D
  have hM := hA.mem
  have hk0 : Kept m.dmem st.data.dmem := hM.cf.kept
  have hBm := win_part hs hk0 (b := B m) (n := 152) (by omega_only [hW, hB, hsp0, e]) (by omega_only [hB, hsp0, e])
  have oM : Mapped st.data.dmem (outOf m) 24 := hpre.oM.of_kept hk0
  have cM : Mapped st.data.dmem (clOf m) 48 := hpre.cM.of_kept hk0
  have oW := hpre.oW
  have cW := hpre.cW
  have oC := hpre.oC
  have oN := hpre.oN
  have cN := hpre.cN
  unfold Apart at oW cW oC
  unfold NoWrap at oN cN
  let E := Env.ofMachine st.data [(B m, 152), (outOf m, 24), (clOf m, 48)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [hBm, ⟨oM, hpre.oN⟩, ⟨cM, hpre.cN⟩] [hB, hW, hsp0, hr8, oW, cW, oC, oN, cN, e]
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 8 := hA.rsp
  have hm : Match E T54 st.data := by
    match_with using [T54] [hrsp] []
    all_goals first
      | (show st.data.regs.get64 .r13 = (Sym.ptr 1 0).eval E; rw [hA.r13]; exact (ptr0 rfl).symm)
      | (show st.data.regs.get64 .rbp = (Sym.ptr 2 0).eval E; rw [hA.rbp]; exact (ptr0 rfl).symm)
  have hcf := hM.cf.words
  have hl : ∀ o, o + 8 ≤ 152 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl hBm.1 ho
  have hl8 : E.load 0 8 8 = BitVec.ofNat 64 (cOf m) :=
    (hl 8 (by decide)).trans ((hcf (8, reg m .r9) (by simp [lwA])).trans (ofN _))
  have hl72 : E.load 0 72 8 = BitVec.ofNat 64 (2 ^ nE m) :=
    (hl 72 (by decide)).trans (hcf (72, BitVec.ofNat 64 (2 ^ nE m)) (by simp [lwA]))
  have hl80 : E.load 0 80 8 = blk := (hl 80 (by decide)).trans (hcf (80, blk) (by simp [lwA]))
  have hl88 : E.load 0 88 8 = BitVec.ofNat 64 (2 ^ nE m) :=
    (hl 88 (by decide)).trans (hcf (88, BitVec.ofNat 64 (2 ^ nE m)) (by simp [lwA]))
  have hcl : ∀ o, o + 8 ≤ 48 → E.load 2 o 8 = word m.dmem (clOf m + BitVec.ofNat 64 o) := fun o ho =>
    (load_eq (r := 2) rfl cM ho).trans (keep_at hpre hM hpre.cM hpre.cN hpre.cW hpre.cG hpre.oC.symm ho)
  have hn58 := hpre.n58
  have h2n : 2 ^ nE m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hc64 : cOf m < 2 ^ 64 := BitVec.isLt _
  have hax : E.regs .rax = p := hA.rax
  have hbx : E.regs .rbx = BitVec.ofNat 64 (L m) := hA.rbx
  have hL : L m ≤ 2 ^ 46 := by
    have := log_le hpre.s40
    have : 2 ^ slotLog m ≤ 2 ^ 40 := Nat.pow_le_pow_right (by decide) this
    unfold L
    omega
  have hsz := hpre.sz
  ok_split v54_free with fdi fsp fpops fsy fww frg
  ok_split v54_go with gcx gdx gbp g12 g14 gkp gsp gsy gsy1 gww grg
  walk_open hp v54 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have hc := hc1.1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .rax) (E.regs .rax)) (BitVec.ofNat 64 0) = true at hc
    rw [hax] at hc
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at hc
    exact hM.pNz hc
  · exfalso
    have hc := hc1.1
    change CmpOp.apply .eq .W64 (E.load 0 72 8) (BitVec.ofNat 64 0) = true at hc
    rw [hl72, eqN64 h2n (by decide)] at hc
    simp only [decide_eq_true_eq] at hc
    exact absurd hc (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))
  · have hc := hc1.2.1
    change CmpOp.apply .eq .W64 (E.load 0 8 8) (BitVec.ofNat 64 0) = true at hc
    rw [hl8, eqN64 hc64 (by decide)] at hc
    simp only [decide_eq_true_eq] at hc
    cases st1 with
    | mk d1 pc1 =>
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hf1 : SameOutside st.data.dmem d1.dmem (InRange (outOf m) 24) := by
      have h := hm1.sameOutside_range hwf fww (r := 1) (sz := 24) (lo := 0) (hi := 24) rfl hpre.oN (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hT : TblAt d1.dmem p (valB m (c16 m (cOf m))) (L m) := by
      rw [hc]
      exact tbl_congr (valB_c0 m) (tbl_keep hM.pT hM.pF.1 hf1 fun a ha hin =>
        RustAlloc.not_fresh hM.pF (mapped_in hpre.oM ha) hin)
    have hM1 := Mem.upd hpre hM (lo := 0) (hi := 0) (.inl (by decide)) hf1 (fun q h => .inr (.inl h)) hm1.df
      (hm1.kept hwf) hT
    refine Eventually.mono (tailFree hfree hpre ⟨?_, ?_, exit_cs hM hm1 rfl hBm.1 fpops, hM1,
      out_of hm1 hwf (by rw [frg]; rfl) rfl fsy hbx hax⟩) fun _ h => .inr h
    · exact (reg_of hm1 fsp).trans ((eval_ptr rfl 144).trans (r_add 144 m))
    · exact (reg_of hm1 fdi).trans hl80
  · have hc := hc1.1
    change CmpOp.apply .eq .W64 (E.load 0 8 8) (BitVec.ofNat 64 0) = false at hc
    rw [hl8, eqN64 hc64 (by decide)] at hc
    simp only [decide_eq_false_iff_not] at hc
    have hf1 : SameOutside st.data.dmem st1.data.dmem
        (fun q => InRange (B m + BitVec.ofNat 64 16) (48 - 16) q ∨ InRange (outOf m) 24 q) := by
      refine (hm1.sameOutside_within hwf gww).mono fun q ⟨w, hw, b, sz, hb, h1, h2⟩ => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · have hb' : (B m, 152) = (b, sz) := Option.some.inj hb
        cases hb'
        dsimp only at h1 h2
        have h16 : (B m + BitVec.ofNat 64 16).toNat = (B m).toNat + 16 := toNat_add_ofNat _ _ (by omega)
        refine .inl ?_
        rw [inRange_iff (by omega), h16]
        omega
      · have hb' : (outOf m, 24) = (b, sz) := Option.some.inj hb
        cases hb'
        dsimp only at h1 h2
        refine .inr ?_
        rw [inRange_iff hpre.oN]
        omega
    have hT : TblAt st1.data.dmem p (valB m (c16 m 0)) (L m) :=
      tbl_congr (valB_c0 m) (tbl_keep hM.pT hM.pF.1 hf1 fun a ha hin => by
        rcases ha with h | h
        · exact RustAlloc.not_fresh hM.pF (win_some hs (fr_win hs (by decide) h)) hin
        · exact RustAlloc.not_fresh hM.pF (mapped_in hpre.oM h) hin)
    have hM1 := Mem.upd hpre hM (lo := 16) (hi := 48) (.inr ⟨Nat.le_refl _, by decide⟩) hf1
      (fun q h => h.elim (fun h => .inl h) (fun h => .inr (.inl h))) hm1.df (hm1.kept hwf) hT
    have hr15 : E.regs .r15 = BitVec.ofNat 64 (fOf m) := hA.r15.trans (ofN _)
    have hWA := words_walk hm1 hwf (r := 0) (sz' := 152) (by rw [grg]; rfl) rfl gsy
    have hw : ∀ o (v : Sym), (o, v) ∈ [(16, Sym.load 2 40 8), (24, .reg .rbx), (32, .load 0 80 8),
        (40, .load 0 88 8)] → word st1.data.dmem (B m + BitVec.ofNat 64 o) = v.eval E :=
      fun o v h => hWA (o, v.eval E) (List.mem_map.mpr ⟨_, h, rfl⟩)
    have hf16 : 1600 * fOf m < 2 ^ 64 := by omega_only [hsz, hL]
    have e1 : fOf m * 1600 = c16 m 0 := by simp only [c16]; omega_only []
    have e2 : 1600 * fOf m = c16 m 0 := by simp only [c16]; omega_only []
    have e3 : fOf m * 25600 = 16 * c16 m 0 := by simp only [c16]; omega_only []
    refine .done _ (.inl ⟨hpc1, (reg_of hm1 gsp).trans (eval_ptr rfl 8), hM1,
      out_of hm1 hwf (by rw [grg]; rfl) rfl gsy1 hbx hax, fun w hw' => ?_, reg_of hm1 gbp,
      (reg_all hm1 gkp (q := .rbx) (by simp)).trans hbx, (reg_of hm1 gcx).trans ?_, (reg_of hm1 gdx).trans ?_,
      (reg_of hm1 g12).trans (hcl 32 (by decide)), (reg_of hm1 g14).trans ?_, Nat.pos_of_ne_zero hc⟩)
    · simp only [lw78, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl
      · exact (hw 16 (.load 2 40 8) (by simp)).trans ((hcl 40 (by decide)).trans (wl_eq m).symm)
      · exact (hw 24 (.reg .rbx) (by simp)).trans hbx
      · exact (hw 32 (.load 0 80 8) (by simp)).trans hl80
      · exact (hw 40 (.load 0 88 8) (by simp)).trans hl88
    · rw [ev_bin, ev_reg, hr15, ev_lit, mulN64, e1]
    · rw [ev_bin, ev_reg, hr15, ev_lit, mulN64, negN _ hf16, e2]
    · rw [ev_bin, ev_bin, ev_reg, hr15, ev_lit, mulN64, ev_reg, hax, e3]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _

end

end

end X86.Pilot.OSW
