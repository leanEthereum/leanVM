module

public import X86.Pilot.EqSumsJoin2
public meta import X86.Code.F.Multilinear_eq_sums
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: `dispatch`

`s88Ok`: walk `w88` (the task's closure at 104) to `dispatch(blocks, New_call_39, &closure)`, its contract for
allocating families (`ADispatchSpec`) over `famE`, then `A102`: every slot's vector (`slotsE`), the frame, `lo`,
`hi` and the slots' block kept.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums
open X86.End (stackWin)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **`dispatch`**: walk `w88` and the call. -/
theorem s88Ok {D k : Nat} (hp : Placed code k) (hd : ADispatchSpec D)
    (h39 : Spec (Labels.label EqSumsWalks.taskL) NC39Model.Pre PostR39) : S88 D k := by
  intro m hpre lo hi a st hA
  have hs := hpre.stk
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have hBm := frameM hs hA.fm.cf.kept
  have hal := hpre.al
  have e := fr_eq D
  let E := Env.ofMachine st.data [(B m, 336)] (fun _ => 0) (Host.addrOf (k + 102)).toBitVec
  have hwf : E.WF := by env_with [hBm] [hB, hW, hsp, hr8, e]
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 16 := hA.rsp
  have hm : Match E EqSumsWalks.S88 st.data := by match_with using [EqSumsWalks.S88] [hrsp] [hB, hal, hsp, e]
  ok_split w88_ok with hcs hkp hcx hdx hsi hdi hsp1 hl8 hl136 hl128 hl120 hl112 hl104 hww hrg
  walk_open hp w88 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hfm1 := fm_walk hs hA.fm hm1 hwf hww rfl (by simp [wordsAvoid, ws]) (by decide) (by decide)
  obtain ⟨hf1, hlv1⟩ := walk_fr hs hm1 hwf hww rfl (by decide) (by decide)
  have hW1 : WordsAt st1.data.dmem (B m) (L0 m ++ L28 m lo hi ++ L66 m ++ [(40, n64 (bk m))]) :=
    WordsAt.walk1 hA.w hm1 hwf hww (r := 0) (sz := 336) rfl (by simp [wordsAvoid, L0, L28, L66]) (by decide)
  have wd : ∀ o, o + 8 ≤ 336 → word st1.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym w88.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 336) (by rw [hrg]; rfl) rfl ho
  have hcl : WordsAt st1.data.dmem (B m) (Lcl m a) := by
    intro p hp'
    simp only [Lcl, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    · exact (wd 104 (by decide)).trans (by rw [hl104]; exact eval_ptr rfl 80)
    · exact (wd 112 (by decide)).trans (by rw [hl112]; exact eval_ptr rfl 72)
    · exact (wd 120 (by decide)).trans (by rw [hl120]; exact eval_ptr rfl 96)
    · exact (wd 128 (by decide)).trans (by rw [hl128]; exact eval_ptr rfl 240)
    · exact (wd 136 (by decide)).trans (by rw [hl136]; exact hA.r15)
  have hL : WordsAt st1.data.dmem (B m) (L88 m lo hi a) := by
    have := WordsAt.append hW1 hcl
    simpa only [L88, List.append_assoc] using this
  have hk1 := hm1.kept hwf
  have ht1 : Tabs m st1.data.dmem lo hi := hA.tabs.keepW hs hf1 hk1 hlv1
  have hab1 : Ab m st1.data.dmem lo hi a := hA.ab.keepW hk1 hlv1
  have hAt : AtD D m lo hi a st1.data := ⟨hfm1, hL, ht1, hab1, (reg_of hm1 hsp1).trans (eval_ptr rfl 8),
    (reg_of hm1 hdi).trans hA.r13, (reg_of hm1 hdx).trans (eval_ptr rfl 104)⟩
  have hcall : DispatchKit.callOf st1.data = Labels.label EqSumsWalks.taskL := by
    unfold DispatchKit.callOf
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hsi]
    have hz := hpre.z39
    have e1 : (Sym.un .trunc .W32 (.label EqSumsWalks.taskL)).eval E = (Labels.label EqSumsWalks.taskL).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      show (UnOp.apply .trunc .W32 (Labels.label EqSumsWalks.taskL).toBitVec).toNat = _
      simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
      omega
    rw [e1]
    rfl
  have hPre := apreE hpre hAt h39 hcall
  have hk1m := hfm1.cf.kept
  have hBm1 := frameM hs hk1m
  have hG := frameG hs
  have w0 := hs.wNw
  have bg := base_nw (self := ‹AllocModel›)
  have anw := hab1.blk.fresh.1
  unfold NoWrap at w0 bg anw
  unfold Apart at hG
  have hsp1' : rspOf st1.data = B m + n64 8 := hAt.rsp
  have hB8 : (B m + n64 8).toNat = (B m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have hsw : (stackWin (D + (stack + 400)) st1.data).toNat = (B m).toNat + 8 - (D + (stack + 400)) := by
    unfold stackWin
    rw [hsp1', toNat_below (by rw [hB8]; omega_only [hsp, hB, e]), hB8]
  have hn : DispatchKit.nOf st1.data = bk m := by
    unfold DispatchKit.nOf
    rw [hAt.rdi, n64, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := bk_le m; omega)
  /- `dispatch`'s change, as `Fm`'s. -/
  have ax : ∀ q, AX D (famE m lo hi a) st1.data q →
      InRange a (24 * bk m) q ∨ Lw D m q ∨ InRange base size q ∨ st1.data.dmem.get? q = none := fun q h => by
    rcases h with ⟨he, h⟩ | h | h | h
    · rw [hn] at he
      refine .inl ?_
      rcases Nat.eq_zero_or_pos (bk m) with h0 | h0
      · have := bk_pos m; omega
      · have e1 : (sa a 0).toNat = a.toNat := by unfold sa n64; rw [toNat_add_ofNat _ _ (by omega)]; rfl
        rw [hn] at h
        rw [inRange_iff (by rw [e1]; omega), e1] at h
        rw [inRange_iff (by omega)]
        omega
    · refine .inr (.inl ?_)
      unfold DispatchKit.Win at h
      rw [show (famE m lo hi a).S = stack + 400 from rfl, inRange_iff (by rw [hsw]; omega_only [hsp, hB, e, hr8]),
        hsw] at h
      unfold Lw
      rw [inRange_iff (by omega_only [w0])]
      omega_only [h, hW, hB, hsp, e]
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  have nA : ∀ {x : BitVec 64} {n : Nat}, Mapped st1.data.dmem x n → NoWrap x n → 0 < n →
      Apart x n a (24 * bk m) → ∀ i < n, ¬(InRange a (24 * bk m) (x + BitVec.ofNat 64 i)) :=
    fun {x n} _ hn' _ hap i hi h => not_both hap hn' hab1.blk.fresh.1 (inRange_add hn' hi) h
  refine adispatch_step hd (famE m lo hi a) hfm1.cf hpc1 hPre (fun w hw j hj hx => ?_) (fun w hw j hj => ?_)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  · have ho : 280 ≤ w.1 ∧ w.1 + 8 ≤ 336 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hq' : (B m + BitVec.ofNat 64 w.1 + BitVec.ofNat 64 j).toNat = (B m).toNat + w.1 + j := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    have hx' : AX D (famE m lo hi a) st1.data (B m + BitVec.ofNat 64 w.1 + BitVec.ofNat 64 j) := by
      rcases hx with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    rcases ax _ hx' with c | c | c | c
    · exact fresh_off hab1.blk.fresh (frameM hs (Kept.refl _)).1 ho.2 hj c
    · unfold Lw at c
      rw [inRange_iff (by omega_only [w0]), hq'] at c
      omega_only [c, hW, hB, hsp, e, ho]
    · rw [inRange_iff bg, hq'] at c
      omega_only [c, hG, ho, hj]
    · have := hBm1.1 (w.1 + j) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, c] at this
      exact absurd this (by decide)
  · have ho : w.1 + 8 ≤ 336 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have := hBm1.1 (w.1 + j) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  obtain ⟨hj, hso, hrk, hsv⟩ := hq
  have hso' : SameOutside st1.data.dmem st2.data.dmem
      (fun q => InRange a (24 * bk m) q ∨ Lw D m q ∨ InRange base size q ∨ st1.data.dmem.get? q = none) :=
    hso.mono ax
  have hk2 := hsv.2.1
  have nX : ∀ {x : BitVec 64} {n : Nat}, Bk m st1.data.dmem x n → 0 < n → Apart x n a (24 * bk m) → ∀ i < n,
      ¬(InRange a (24 * bk m) (x + BitVec.ofNat 64 i) ∨ Lw D m (x + BitVec.ofNat 64 i) ∨
        InRange base size (x + BitVec.ofNat 64 i) ∨ st1.data.dmem.get? (x + BitVec.ofNat 64 i) = none) :=
    fun {x n} hb hn0 hap i hi h => by
      rcases h with h | h
      · exact nA hb.fresh.2.2.1 hb.fresh.1 hn0 hap i hi h
      · exact hb.notCh hs hi h
  have hpos : ∀ j, 0 < 16 * 2 ^ j := fun j => by have := Nat.two_pow_pos j; omega
  have lv : ∀ {x : BitVec 64} {n : Nat}, Bk m st1.data.dmem x n → 0 < n → live st2.data.dmem x = live st1.data.dmem x :=
    fun {x n} hb hn0 => hrk x (by have := hb.fresh.2.2.1 0 hn0; rwa [add0] at this)
  have hbk0 : 0 < 24 * bk m := by have := bk_pos m; omega
  refine .done _ ⟨psJ st2.data a, hpc2, rsp_back hsp1' hsp2,
    ⟨hcf2, (hfm1.fr.trans hso').mono fun q h => ?_, fun q hq => (hrk q (hk1m q hq)).trans (hfm1.lvo q hq)⟩,
    frame_keep hs hk1m hso' (by simp [L88, L0, L28, L66, Lcl]) (fresh_offL hab1.blk.fresh
      (frameM hs (Kept.refl _)).1 (by simp [L88, L0, L28, L66, Lcl])) hL,
    (hcs2 .rbx rfl).trans ((reg_cs hm1 hcs (q := .rbx) rfl).trans hA.rbx),
    (hcs2 .r12 rfl).trans ((reg_cs hm1 hcs (q := .r12) rfl).trans hA.r12),
    (hcs2 .r14 rfl).trans ((reg_cs hm1 hcs (q := .r14) rfl).trans hA.r14),
    (hcs2 .r15 rfl).trans ((reg_cs hm1 hcs (q := .r15) rfl).trans hA.r15),
    ⟨ht1.lB.keep hk2 (lv ht1.lB (hpos _)), ht1.hB.keep hk2 (lv ht1.hB (hpos _)), ht1.lh,
      tbl_keep hso' (nX ht1.lB (hpos _) hab1.apLo.symm) ht1.lT,
      tbl_keep hso' (nX ht1.hB (hpos _) hab1.apHi.symm) ht1.hT⟩,
    ⟨hab1.blk.keep hk2 (lv hab1.blk hbk0), hab1.apLo, hab1.apHi⟩, (slotsE hpre hAt hj).1, (slotsE hpre hAt hj).2⟩
  rcases h with h | h | h | h | h
  · exact h
  · exact .inr (.inr (EqTab.fresh_none hab1.blk.fresh h))
  · exact .inl (lw_fx hs h)
  · exact .inr (.inl h)
  · exact .inr (.inr (none_of_kept hk1m h))

end

end

end X86.Pilot.EqSums
