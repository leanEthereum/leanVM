module

public import X86.Pilot.WhirCommitPBA
public import X86.Pilot.WhirCommitPBFam
public import X86.Pilot.FromElemUsize
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: the zero leaves

`pbDisp`: from `P70`, `w70` passes the null test, stores `filled`'s closure `[&value, leaves]` at `G + 112` and the
count `2^ld` at `G + 184`, and calls `dispatch(2^ld, New_call_34, &closure)` (`DispatchSpec D`, the family
`FillFam.fam`, its window below `G - 8`), to `P81`. `hiKeep`: `Fx`, the frame's words and the registry through a
callee writing only a block allocated in this run and the window below `G`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitWalks
open X86.Pilot.DispatchKit
open X86.End (stackWin)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- A block of this run or the window below `G`. -/
def HiW (SX : Nat) (m : MachineData) (p : BitVec 64) (n : Nat) (q : BitVec 64) : Prop :=
  InRange p n q ∨ ((W SX m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat)

theorem hi_fw {SX : Nat} {m : MachineData} (hpre : Pre SX m) (h16 : 16 ≤ SX) {d : DataMem} {p : BitVec 64} {n : Nat}
    (hb : Blk m.dmem d p n) {o : Nat} (ho : o + 8 ≤ 1152) :
    ∀ j < 8, ¬HiW SX m p n (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  intro j hj hx
  have g := geo hpre h16
  obtain ⟨-, hBn⟩ := frame_ok hpre h16 (Kept.refl m.dmem)
  have e := frame_word_nat hBn ho hj
  have hnw := hb.nw
  unfold NoWrap at hnw
  rcases hx with hx | hx
  · rw [inRange_iff hnw, e] at hx
    have ho' := blk_out hpre hb (by omega)
    omega_only [hx, ho', g.hB, g.hW, g.sp, h16, ho, hj]
  · rw [e] at hx
    omega_only [hx, g.hB, g.hG, ho, hj]

/-- **Through a callee writing a block of this run and the window below `G`**: `Fx`, the frame's words, the
registry. -/
theorem hiKeep {SX : Nat} {m : MachineData} (hpre : Pre SX m) (h16 : 16 ≤ SX) {d d' : MachineData}
    (hI : Fx SX m d) (hcf : CallFrame m (G m) (ws m) d') {p : BitVec 64} {n : Nat} (hb : Blk m.dmem d.dmem p n)
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X) (hX : ∀ q, X q → HiW SX m p n q)
    (hk : Kept d.dmem d'.dmem) :
    Fx SX m d' ∧ (∀ o, o + 8 ≤ 1152 → fw m d'.dmem o = fw m d.dmem o) ∧ ∀ q, live d'.dmem q = live d.dmem q := by
  have g := geo hpre h16
  have hnw := hb.nw
  have hrg := hb.rg
  unfold NoWrap at hnw
  unfold Apart at hrg
  have hlv : ∀ q, live d'.dmem q = live d.dmem q := MallocKit.live_eq hf fun i hi hx => by
    have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [g.b0, hi])
    rcases hX _ hx with hx | hx
    · rw [inRange_iff hnw, e] at hx
      omega
    · rw [e] at hx
      omega_only [hx, hi, g.w0, g.wG, g.hG, g.hW, g.sp]
  refine ⟨hI.call hcf hf (fun q hq => ?_) (fun w hw j hj hx => ?_) (fun q _ => hlv q)
    (fun r => Reg0Alloc.regInv_same r hlv hk),
    fun o ho => fw_keep hf fun j hj hx => hi_fw hpre h16 hb ho j hj (hX _ hx), hlv⟩
  · rcases hX q hq with hx | hx
    · refine .inr (.inr ?_)
      cases hm : m.dmem.get? q with
      | none => rfl
      | some x => exact absurd hx (RustAlloc.not_fresh (d' := d.dmem) ⟨hb.nw, hb.fresh, hb.map, hb.rg⟩
          (by rw [hm]; rfl))
    · exact .inl ((inW hpre (by omega)).mpr (by omega_only [hx, g.hG, g.hW, g.sp]))
  · have ho : w.1 + 8 ≤ 1152 := by
      simp only [etbl, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp
    exact hi_fw hpre h16 hb ho j hj (hX _ hx)

/-- **The zero leaves**: `w70` and `dispatch` of `filled`'s task. -/
theorem pbDisp {SX k D : Nat} (hp : Placed code k) (hd : DispatchSpec D)
    (h34 : Spec (Labels.label t34L) Filled32.Pre Filled32.Post) (hz : (Labels.label t34L).toBitVec.toNat < 2 ^ 32)
    (hSX : 296 ≤ SX) (hD : D + 8 ≤ SX) {m : MachineData} (hpre : Pre SX m) {st : MachineState}
    (hP : P70 SX k m st) : Eventually stepX (P81 SX k m) st := by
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
  have hpw : 2 ^ (argsOf m).ld ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hld
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) (Host.addrOf (k + 81)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E S70 st.data := by match_with using [S70] [hrsp, hrbx, hr12] [hz0]
  ok_split w70_ok with k0 rbx0 rsp0 r120 mem0 rg0 k1 rax1 rbx1 rdx1 rsi1 rdi1 rsp1 r121 r141 ret1 m200 m136 m128
    ww1 rg1
  wc_open hp w70 hwf hP.pc hm [] as st1 hm1 hc1 hpc1
  · -- the null test: refuted
    exfalso
    exact hP.lb.ne ((FromElemUsize.zero_test .rax true hc1.1).mp rfl)
  · -- the call
    obtain ⟨hfx1, hf1⟩ := Fx.walk hpre (by omega) hP.fx hm1 hwf ww1 rfl rfl rfl rfl rfl
    have hk1 := hfx1.cf.kept
    have hks : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    obtain ⟨hBm1, -⟩ := frame_ok hpre (by omega) hk1
    have hW : ∀ o, o + 8 ≤ 1168 → word st1.data.dmem (B0 m + BitVec.ofNat 64 o) =
        (loadSym w70.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1168) (by rw [rg1]; rfl) rfl ho
    have kw1 : ∀ o, o + 8 ≤ 1152 → (o + 24 ≤ 128 ∨ 144 ≤ o + 16) → (o + 24 ≤ 200 ∨ 208 ≤ o + 16) → 8 ≤ o →
        fw m st1.data.dmem o = fw m st.data.dmem o := fun o h1 h2 h3 h4 =>
      fw_lim hBn hf1 h1 (by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq]; omega)
    have hs1 : rspOf st1.data = B0 m + BitVec.ofNat 64 8 := (reg_of hm1 rsp1).trans (eval_ptr (sz := 1168) rfl 8)
    have e8 : (B0 m + BitVec.ofNat 64 8).toNat = (B0 m).toNat + 8 := frame_nat hBn (by decide)
    -- the leaves' block at the call
    have hlb : Blk m.dmem st1.data.dmem (st.data.regs.get64 .rax) (32 * 2 ^ (argsOf m).ld) :=
      ⟨hP.lb.ne, hP.lb.nw, hP.lb.map.of_kept hks, hP.lb.rg, hP.lb.fresh,
        (MallocKit.live_eq hf1 fun i hi hx => by
          have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [g.b0, hi])
          obtain ⟨pr, hpr, h1, h2⟩ := hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
          rw [e] at h1 h2
          rcases hpr with rfl | rfl | rfl <;> (dsimp only at h1 h2; omega_only [h1, h2, hi, g.w0, g.wG, g.hB, g.hW,
            g.sp, hSX])) _ |>.trans hP.lb.lv⟩
    have hnw := hlb.nw
    unfold NoWrap at hnw
    have hout := blk_out hpre hlb (by have := Nat.two_pow_pos (argsOf m).ld; omega)
    -- the dispatch entry
    have hn1 : nOf st1.data = 2 ^ (argsOf m).ld := by
      unfold nOf
      rw [reg, reg_of hm1 rdi1]
      show (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (st.data.regs.get64 .r15)).toNat = _
      have hl : (BitVec.ofNat 64 (argsOf m).ld).toNat = (argsOf m).ld := by rw [BitVec.toNat_ofNat]; omega
      rw [hP.r15, shl_eval 1 _ (by omega) (by rw [hl]; omega), hl, BitVec.toNat_ofNat]
      omega
    have hd1 : dataOf st1.data = G m + BitVec.ofNat 64 112 := by
      unfold dataOf; rw [reg]
      exact (reg_of hm1 rdx1).trans ((eval_ptr (sz := 1168) rfl 128).trans (G_off m 112).symm)
    have hv1 : FillFam.vP st1.data = G m + BitVec.ofNat 64 336 := by
      unfold FillFam.vP; rw [hd1, G_off, hW 128 (by omega), m128]
      exact (eval_ptr (sz := 1168) rfl 352).trans (G_off m 336).symm
    have hl1 : FillFam.lP st1.data = st.data.regs.get64 .rax := by
      unfold FillFam.lP; rw [hd1, BitVec.add_assoc, ← BitVec.ofNat_add, G_off, hW 136 (by omega), m136]; rfl
    have hcall : callOf st1.data = Labels.label t34L := by
      unfold callOf
      rw [reg, reg_of hm1 rsi1]
      have e : (Sym.un .trunc .W32 (.label t34L)).eval E = (Labels.label t34L).toBitVec := by
        apply BitVec.eq_of_toNat_eq
        show (UnOp.apply .trunc .W32 (Labels.label t34L).toBitVec).toNat = _
        simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
        omega
      rw [e]
      rfl
    have fr : ∀ o n, o + n ≤ 1152 → 0 < n → Mapped st1.data.dmem (G m + BitVec.ofNat 64 o) n ∧
        NoWrap (G m + BitVec.ofNat 64 o) n := fun o n h1 h2 => by
      rw [G_off]; exact frame_part hBm1 hBn (Kept.refl _) (by omega) h2
    have frN : ∀ o, o < 1152 → (G m + BitVec.ofNat 64 o).toNat = (B0 m).toNat + 16 + o := fun o ho => by
      rw [G_off, frame_nat hBn (by omega)]; omega
    have hA : FillFam.At st1.data := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hd1]; exact (fr 112 16 (by omega) (by omega)).1
      · rw [hd1]; exact (fr 112 16 (by omega) (by omega)).2
      · rw [hv1]; exact (fr 336 32 (by omega) (by omega)).1
      · rw [hv1]; exact (fr 336 32 (by omega) (by omega)).2
      · rw [hl1, hn1]; exact hlb.map
      · rw [hl1, hn1]; exact hlb.nw
      · rw [hl1, hn1, hd1]; unfold Apart; rw [frN 112 (by omega)]
        omega_only [hout, g.hB, g.hW, g.sp, hSX]
      · rw [hl1, hn1, hv1]; unfold Apart; rw [frN 336 (by omega)]
        omega_only [hout, g.hB, g.hW, g.sp, hSX]
    -- `dispatch`'s precondition
    have hwin : (stackWin D st1.data).toNat = (B0 m).toNat + 8 - D := by
      unfold stackWin; rw [hs1, toNat_below (by rw [e8]; omega_only [g.hB, g.sp, hD]), e8]
    have hst : StackOk st1.data D := by
      refine ⟨by rw [hs1, e8]; omega_only [g.hB, g.sp, hD], by rw [hs1, e8]; omega_only [g.hB, g.w0, g.hW, g.sp], ?_⟩
      exact (part_ok hpre.wMap hpre.wNw hk1 (b := stackWin D st1.data) (n := D + 8)
        (by omega_only [hwin, g.hB, g.hW, g.sp, hD]) (by omega_only [hwin, g.hB, g.hW, g.sp, hD])).1
    have winN : ∀ q, InRange (stackWin D st1.data) (D + 8) q →
        (B0 m).toNat + 8 - D ≤ q.toNat ∧ q.toNat < (B0 m).toNat + 16 := fun q hq => by
      rw [inRange_iff (by omega_only [hwin, g.hB, g.w0, g.hW, g.sp, hD]), hwin] at hq
      omega_only [hq, g.hB, g.sp, hD]
    have hPre : DispatchKit.Pre D FillFam.fam st1.data := by
      refine FillFam.preF hA hst ?_ (hfx1.cf.df.trans hpre.df) (fun q hq hx => ?_)
        (FillFam.tasks h34 hcall hA)
      · rw [hs1, e8]; omega_only [hz0]
      · have hq' := winN q hq
        rcases hx with (hx | hx) | ⟨-, hx⟩
        · rw [hd1, inRange_iff (by have := (fr 112 16 (by omega) (by omega)).2; exact this), frN 112 (by omega)] at hx
          omega_only [hx, hq']
        · rw [hv1, inRange_iff (by have := (fr 336 32 (by omega) (by omega)).2; exact this),
            frN 336 (by omega)] at hx
          omega_only [hx, hq']
        · have := FillFam.slot_in hA (Nat.le_refl _) hx
          rw [hl1, hn1, inRange_iff hnw] at this
          omega_only [this, hq', hout, g.hB, g.hW, g.sp, hD]
    have hXd : ∀ q, (FillFam.fam.out st1.data 0 (nOf st1.data) q ∨ Win D FillFam.fam st1.data q) →
        HiW SX m (st.data.regs.get64 .rax) (32 * 2 ^ (argsOf m).ld) q := fun q hx => by
      rcases hx with ⟨-, hx⟩ | hx
      · have := FillFam.slot_in hA (Nat.le_refl _) hx
        rw [hl1, hn1] at this
        exact .inl this
      · change InRange (stackWin D st1.data) D q at hx
        rw [inRange_iff (by omega_only [hwin, g.hB, g.w0, g.hW, g.sp, hD]), hwin] at hx
        exact .inr ⟨by omega_only [hx, g.hB, g.hW, g.sp, hD], by omega_only [hx, g.hB, g.hG, g.sp, hSX, hD]⟩
    refine dispatch_step hd FillFam.fam hfx1.cf hpc1 hPre (fun w hw j hj hx => ?_)
      fun st' hpc' hsp' hq hcf' hcs => .done _ ?_
    · have ho : w.1 + 8 ≤ 1152 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact hi_fw hpre (by omega) hlb ho j hj (hXd _ hx)
    obtain ⟨hj, hf', hsv'⟩ := hq
    obtain ⟨hfx', kw2, hlv2⟩ := hiKeep hpre (by omega) hfx1 hcf' hlb hf' hXd hsv'.2.1
    have hkr : ∀ r, r ∈ [Reg64.rcx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k1 hr
    have h14 : st'.data.regs.get64 .r14 = st.data.regs.get64 .rax := by rw [hcs .r14 rfl, reg_of hm1 r141]; rfl
    refine ⟨hpc', hfx', ?_, fun l hl => ?_, ?_, ?_, ?_, fun t ht j hj' => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsp', hs1, G_B0, BitVec.add_assoc]; rfl
    · rw [kw2 _ (by omega), kw1 _ (by omega) (by omega) (by omega) (by omega)]; exact hP.hs l hl
    · rw [kw2 _ (by omega), kw1 _ (by omega) (by omega) (by omega) (by omega)]; exact hP.rb
    · rw [kw2 _ (by omega), kw1 _ (by omega) (by omega) (by omega) (by omega)]; exact hP.im
    · rw [h14]
      exact ⟨hlb.ne, hlb.nw, hlb.map.of_kept hsv'.2.1, hlb.rg, hlb.fresh, (hlv2 _).trans hlb.lv⟩
    · rw [h14, ← hl1, FillFam.slots hA hj t (by rw [hn1]; exact ht) j hj', hv1, BitVec.add_assoc, ← BitVec.ofNat_add,
        ← fw, kw1 _ (by omega) (by omega) (by omega) (by omega)]
      exact hP.z j hj'
    · rw [kw2 _ (by omega), fwB, hW 200 (by omega), m200]
      show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (st.data.regs.get64 .r15) = _
      have hl : (BitVec.ofNat 64 (argsOf m).ld).toNat = (argsOf m).ld := by rw [BitVec.toNat_ofNat]; omega
      rw [hP.r15, shl_eval 1 _ (by omega) (by rw [hl]; omega), hl, Nat.one_mul]
    · rw [hcs .rbx rfl]
      exact (reg_of hm1 rbx1).trans ((eval_ptr (sz := 1168) rfl 880).trans (G_off m 864).symm)
    · rw [hcs .r12 rfl]
      exact (reg_of hm1 r121).trans ((eval_ptr (sz := 1168) rfl 352).trans (G_off m 336).symm)
    · rw [hcs .rbp rfl, hkr .rbp (by simp)]; exact hP.rbp
    · rw [hcs .r15 rfl, hkr .r15 (by simp)]; exact hP.r15

end

end

end X86.Pilot.WhirCommit
