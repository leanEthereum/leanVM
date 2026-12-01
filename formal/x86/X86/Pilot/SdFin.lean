module

public import X86.Pilot.SdTail2
public meta import X86.Code.F.Statement_statement_digest_33f03de4
public meta import X86.Sym

/-!
# `statement_digest`: the end and the contract

`t103`: from `E103`, `free(bytes)` (its capacity is nonzero), the pops and the return (`Ret`). `spec`: the stages in
order, the loop by `loop`.
-/

namespace X86.Pilot.Sd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Statement_statement_digest_33f03de4 X86.Pilot.SdWalks
open X86.Model.Keccak X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.PushKit
open X86.Pilot.HasherModel (keccak256L)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The end.** -/
theorem t103 {k : Nat} (hp : Placed code k) (hlibc : Alloc.Libc) {m : MachineData} (hpre : Pre m)
    {dw : Nat → BitVec 64} {p0 cv : BitVec 64} (st : MachineState) (hE : E103 k m dw p0 cv st) :
    Eventually stepX (Ret m) st := by
  have g := geo hpre.sp hpre.kNw
  have hZ := g.hZ; have hK := g.hK; have h0 := g.h0; have k0 := g.k0; have e0 := g.e0
  have hal := hpre.al
  have kG := hpre.kG
  have oK := hpre.oK
  have oG := hpre.oG
  have oN := hpre.oNw
  have b0 := base_nw (self := ‹AllocModel›)
  have bN := hE.bN
  unfold Apart at kG oK oG
  unfold NoWrap at b0 oN bN
  have aK := fresh_apart hE.bnone hE.bN hpre.kMap (Nat.pos_of_ne_zero hE.c0) (by omega)
  unfold Apart at aK
  obtain ⟨zM, zNw⟩ := kPart g hpre.kMap hE.cf.kept (b := Z m) (n := 288) (by omega_only [hZ, hK, h0])
    (by omega_only [hZ, hK, h0, k0])
  let E := Env.ofMachine st.data [(Z m, 288)] (fun _ => 0) (Host.addrOf (k + 107)).toBitVec
  have hwf : E.WF := by env_with [⟨zM, zNw⟩] []
  have hm : Match E S103 st.data := by match_with using [S103] [hE.rbx, hE.rsp, hE.rbp] [hZ, hal, h0]
  ok_split w103_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18
  walk_open hp w103 hwf hE.pc hm [] [] as st1 hm1 hc1 hpc1
  · exact absurd (by rw [← hE.r15]; exact andT hc1.1) (fun h : cv = 0 => hE.c0 (by rw [h]; rfl))
  have hsp1 : rspOf st1.data = Z m + BitVec.ofNat 64 8 := (reg_of hm1 a15).trans (eval_ptr rfl 8)
  have hrdi : reg st1.data .rdi = p0 := (reg_of hm1 a13).trans hE.r14
  have hf1 := frR hm1 hwf a17 (r := 0) rfl rfl
  have iv1 := ivWalk (m := m) (lo := 8) (hi := 16) (lim := [(0, 8, 16)]) (by decide)
  have cf1 : CallFrame m (Z m) (ws m) st1.data :=
    hE.cf.walk hm1 hwf a17 (r := 0) rfl (by simp [wordsAvoid, ws]) (by simp)
  have hgb1 : ∀ i < size, ¬(∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))],
      (Z m).toNat + p.2.1 ≤ (base + BitVec.ofNat 64 i).toNat ∧
        (base + BitVec.ofNat 64 i).toNat < (Z m).toNat + p.2.2) := fun i hi hx => by
    rcases iv1 _ hx with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> rw [toNat_add_ofNat _ _ (by omega)] at x1 x2 <;>
      omega_only [x1, x2, kG, hZ, hK, h0, hi]
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf1 hgb1
  have hbw : ∀ i < cv.toNat, ¬(∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))],
      (Z m).toNat + p.2.1 ≤ (p0 + BitVec.ofNat 64 i).toNat ∧
        (p0 + BitVec.ofNat 64 i).toNat < (Z m).toNat + p.2.2) := fun i hi hx => by
    rcases iv1 _ hx with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> rw [toNat_add_ofNat _ _ (by omega)] at x1 x2 <;>
      omega_only [x1, x2, aK, hZ, hK, h0, hi]
  have hk1 : Kept m.dmem st1.data.dmem := cf1.kept
  have hwin : (win st1.data).toNat = (Z m).toNat + 8 - stack := by
    unfold win; rw [hsp1, toNat_below (by rw [zN g (a := 8) (by omega_only [])]; omega_only [hZ, h0]),
      zN g (a := 8) (by omega_only [])]
  obtain ⟨wM, wN⟩ := kPart g hpre.kMap hk1 (b := win st1.data) (n := stack + 8) (by rw [hwin]; omega_only [hZ, hK, h0])
    (by rw [hwin]; omega_only [hZ, hK, h0, k0])
  have hlc1 : live st1.data.dmem p0 = some cv.toNat := by rw [hlv1]; exact hE.lv
  have hbM1 : Mapped st1.data.dmem p0 cv.toNat := fun i hi => by rw [hf1 _ (hbw i hi)]; exact hE.bM i hi
  have hP : FreePre st1.data := by
    refine ⟨⟨by rw [hsp1, zN g (a := 8) (by omega_only [])]; omega_only [hZ, h0], wM, wN,
      by unfold Apart; rw [hwin]; omega_only [kG, hZ, hK, h0], hm1.df.trans (hE.cf.df.trans hpre.df)⟩,
      .inr ⟨cv.toNat, by rw [hrdi]; exact hlc1, by rw [hrdi]; exact hbM1, by rw [hrdi]; exact hE.bN,
        by rw [hrdi]; exact hE.bG, ?_⟩⟩
    rw [hrdi]; unfold Apart; rw [hwin]; omega_only [aK, hZ, hK, h0]
  have hp00 : p0 ≠ 0 := hE.p0nz
  let X : BitVec 64 → Prop := fun q => InRange p0 cv.toNat q ∨ InRange base size q ∨ InRange (win st1.data) stack q
  refine CallFrame.free cf1 hpc1 hlibc.free hP (X := X) (Rf := InRange p0 cv.toNat) (fun d' hq => by
      have := hq.2 cv.toNat (by rw [hrdi]; exact hlc1) (by rw [hrdi]; exact hp00)
      rw [hrdi] at this
      exact ⟨this.2.2.2.1, this.2.2.2.2⟩) (fun p hp j hj hx => by
      have hp1 : 232 ≤ p.1 ∧ p.1 ≤ 280 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [← add_ofNat_add] at hx
      have e := zN g (a := p.1 + j) (by omega)
      rcases hx with hx | hx | hx
      · rw [inRange_iff bN, e] at hx; omega_only [hx, aK, hZ, hK, h0, hp1, hj]
      · rw [inRange_iff b0, e] at hx; omega_only [hx, kG, hZ, hK, h0, hp1, hj]
      · rw [inRange_iff (by rw [hwin]; omega_only [hZ, h0, e0]), hwin, e] at hx; omega_only [hx, hp1, hj, hZ, h0])
    fun st2 hpc2 hsp2 hq2 hcfo hcs2 => ?_
  have hfree := hq2.2 cv.toNat (by rw [hrdi]; exact hlc1) (by rw [hrdi]; exact hp00)
  rw [hrdi] at hfree
  obtain ⟨-, hlive2, hother2, hafr2, -⟩ := hfree
  have hp0m : ∀ q, InRange p0 cv.toNat q → m.dmem.get? q = none := fun q hr => by
    obtain ⟨j, hj, rfl⟩ := of_inRange hr
    exact hE.bnone j hj
  have hk2 : Kept m.dmem st2.data.dmem := fun q hq => by
    refine hcfo.kept q (fun hr => ?_) hq
    rw [hp0m q hr] at hq
    exact absurd hq (by decide)
  have cf2 : CallFrame m (Z m) (ws m) st2.data := CallFrame.rebase hcfo rfl hk2
  have hsp2' : rspOf st2.data = Z m + BitVec.ofNat 64 16 := rsp_back (o := 8) hsp1 hsp2
  have hbx2 : st2.data.regs.get64 .rbx = Z m + BitVec.ofNat 64 72 :=
    (hcs2 .rbx rfl).trans ((reg_of hm1 a12).trans (eval_ptr rfl 72))
  have hbp2 : st2.data.regs.get64 .rbp = Z m + BitVec.ofNat 64 48 :=
    (hcs2 .rbp rfl).trans ((reg_of hm1 a14).trans (eval_ptr rfl 48))
  obtain ⟨zM2, -⟩ := kPart g hpre.kMap hk2 (b := Z m) (n := 288) (by omega_only [hZ, hK, h0])
    (by omega_only [hZ, hK, h0, k0])
  let E2 := Env.ofMachine st2.data [(Z m, 288)] (fun _ => 0) 0
  have hwf2 : E2.WF := by env_with [⟨zM2, zNw⟩] []
  have hm2 : Match E2 S107 st2.data := by match_with using [S107] [hbx2, hsp2', hbp2] [hZ, hal, h0]
  ok_split w107_ok with b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
  have hww : writesWithin w107.S0 [] = true := by simp only [writesWithin, b9, List.all_nil]
  walk_open hp w107 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
  have hq3 : ∀ q, st3.data.dmem.get? q = st2.data.dmem.get? q := fun q =>
    hm3.sameOutside_within hwf2 hww q fun ⟨_, hp, _⟩ => by simp at hp
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (fun _ => False) := fun q _ => hq3 q
  have hX : ∀ q, X q → InRange (K m) (stack + 2424) q ∨ InRange base size q ∨ m.dmem.get? q = none := fun q hq => by
    rcases hq with hq | hq | hq
    · exact .inr (.inr (hp0m q hq))
    · exact .inr (.inl hq)
    · rw [inRange_iff (by rw [hwin]; omega_only [hZ, h0, e0]), hwin] at hq
      exact .inl (inK g (by omega_only [hq, hZ, h0]) (by omega_only [hq, hZ, h0]))
  -- the whole run's frame
  have hfr : SameOutside m.dmem st3.data.dmem (fun q => InRange (outOf m) 32 q ∨ Fr m q) :=
    (hE.fr.trans (hf1.trans (hafr2.trans hf3))).mono fun q hq => by
      rcases hq with hq | hq | hq | hq
      · exact hq
      · rcases iv1 q hq with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;>
          exact .inr (.inl (inK g (by omega_only [x1, hZ, h0]) (by omega_only [x2])))
      · exact .inr (hX q hq)
      · exact hq.elim
  refine .done _ ⟨exit_ret (r := 0) rfl zM2 (o := 280) (by decide)
    (cf2.words (280, word m.dmem (rspOf m)) (by simp [ws])) hpc3,
    exit_rsp hm3 rfl b4 (k := 288) (by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega_only [hZ, h0]), ⟨⟨dw, hE.dok, fun j hj => ?_⟩, fun q => ?_, hfr.mono fun q hq => ?_, ?_⟩⟩
  · rw [← hE.out j hj]
    refine (hf1.trans (hafr2.trans hf3)).word fun i hi hx => ?_
    rw [← add_ofNat_add] at hx
    have e : (outOf m + BitVec.ofNat 64 (8 * j + i)).toNat = (outOf m).toNat + (8 * j + i) :=
      toNat_add_ofNat _ _ (by omega)
    rcases hx with hx | hx | hx
    · rcases iv1 _ hx with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> rw [e] at x1 x2 <;> omega_only [x1, x2, oK, hZ, hK, h0, hj, hi]
    rotate_left
    · exact hx
    change InRange p0 cv.toNat _ ∨ InRange base size _ ∨ InRange (win st1.data) stack _ at hx
    rcases hx with hx | hx | hx
    · have h1 := hp0m _ hx
      have h2 := hpre.oMap (8 * j + i) (by omega)
      rw [h1] at h2
      exact absurd h2 (by decide)
    · rw [inRange_iff b0, e] at hx; omega_only [hx, oG, hj, hi]
    · rw [inRange_iff (by rw [hwin]; omega_only [hZ, h0, e0]), hwin, e] at hx
      omega_only [hx, oK, hZ, hK, h0, hj, hi]
  · rw [MallocKit.live_eq hf3 (fun _ _ h => h) q]
    by_cases hq : q = p0
    · subst hq; exact .inr hlive2
    · rw [hother2 q hq, hlv1]; exact hE.reg q hq
  · exact hq
  · refine ⟨exit_saved hm3 rfl zM2 w107_pops (fun p hp => ?_) (fun q hq hn => ?_), fun q hq => by
      rw [hq3 q]; exact hk2 q hq, hm3.df.trans cf2.df⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, cf2.words (232, m.regs.get64 .rbx) (by simp [ws])⟩
      · exact ⟨by decide, cf2.words (240, m.regs.get64 .r12) (by simp [ws])⟩
      · exact ⟨by decide, cf2.words (248, m.regs.get64 .r13) (by simp [ws])⟩
      · exact ⟨by decide, cf2.words (256, m.regs.get64 .r14) (by simp [ws])⟩
      · exact ⟨by decide, cf2.words (264, m.regs.get64 .r15) (by simp [ws])⟩
      · exact ⟨by decide, cf2.words (272, m.regs.get64 .rbp) (by simp [ws])⟩
    · exfalso
      have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hn

end

end

end X86.Pilot.Sd
