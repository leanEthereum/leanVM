module

public import X86.Pilot.LayoutOfTurnKit2
public import X86.Pilot.LayoutOfTurnS50b

/-!
# `cpu::layout::layout_of`: a turn's flushes set up

Back from `Table::padding` to the first flush's head (`stepT55`, to `HD 0`): the table's base column at 16 and 136,
the table at 24 and 64, the flushes' array (R14) and end (R15), both `Vec<Vec<Coord>>`s empty. For `KECCAK` R14 is
the array's label truncated to 32 bits, so its label lies below `2 ^ 32` (`hl32`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

theorem base_get (t : Nat) (ht : t < 6) :
    BitVec.ofNat 64 (Nat.ofBytes ((ColKappa.basesBytes.drop (8 * t)).take 8)) = baseT t := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

theorem nFl_pos {t : Nat} (ht : t < 6) : 0 < nFl t := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- A 32-bit truncation of a value below `2 ^ 32`. -/
theorem trunc32 {a : BitVec 64} (h : a.toNat < 2 ^ 32) : UnOp.apply .trunc .W32 a = a := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
  omega

variable [XHost] [AllocModel]

omit [AllocModel] in
/-- The first flush as the walk leaves it in R14. -/
theorem flS_eval (hl32 : (lab (flL 5)).toNat < 2 ^ 32) {t : Nat} (E : Env) : (flS t).eval E = flA t 0 := by
  unfold flS flA
  rw [Nat.mul_zero, BitVec.add_zero]
  by_cases h5 : t = 5
  · subst h5
    show UnOp.apply .trunc .W32 (lab (flL 5)) = _
    exact trunc32 hl32
  · simp only [h5, ite_false]
    rfl

/-- The table's base column, as the walk loads it. -/
theorem base_w {m : MachineData} (hpre : Pre m) {d : DataMem} (hfr : SameOutside m.dmem d (Wr m)) {t : Nat}
    (ht : t < 6) : word d (lab basesL + BitVec.ofNat 64 (8 * t)) = baseT t := by
  have hb : BytesAt d (lab basesL) ColKappa.basesBytes := ob_bytes hpre hfr (o := .bases) trivial rfl hpre.basesAt
  rw [ImageFacts.word_of_bytesAt (hb.drop (8 * t)) (by
    show 8 ≤ (ColKappa.basesBytes.drop (8 * t)).length
    rw [List.length_drop, show ColKappa.basesBytes.length = 48 by decide]; omega)]
  exact base_get t ht

omit [XHost] in
/-- An empty `Vec<Vec<Coord>>`. -/
theorem VVAt.nil {m : MachineData} {d0 d : DataMem} {hs : List (BitVec 64)} {h : BitVec 64}
    (h0 : word d h = 0#64) (h8 : word d (h + 8#64) = 8#64) (h16 : word d (h + 16#64) = 0#64) :
    VVAt m d0 d hs h [] := by
  have hc : capAt d h = 0 := by unfold capAt; rw [h0]; rfl
  refine ⟨by unfold lenAt; rw [h16]; rfl, by rw [hc]; exact Nat.le_refl _, by rw [hc]; decide, fun _ => h8,
    fun e => absurd hc e, fun i hi => absurd hi (Nat.not_lt_zero _)⟩

/-- **The flushes set up.** -/
theorem stepT55 {k : Nat} (hp : Placed code k) (hl32 : (lab (flL 5)).toNat < 2 ^ 32) {m : MachineData}
    (hpre : Pre m) {t : Nat} {d0 : DataMem} (st : MachineState) (h : P55 k m t d0 st) :
    Eventually stepX (HD k m t d0 0) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have ht6 := h.t6
  have hk := h.fx.cf.kept
  obtain ⟨⟨c, S, s⟩, hw, hok⟩ := fam t55_ok ht6
  ok_split (show _ from by unfold ok55 at hok; exact hok) with a0c a0s a1kp a1ax a1bx a1bp a1sp a1r13 a1r14 a1r15
    a1m32 a1m152 a1m40 a1m80 a1m48 a1m56 a1m64 a1m120 a1m128 a1m136 a1ww a1rg
  change c = [] at a0c
  change s = _ at a0s
  subst a0c a0s
  obtain ⟨hFm, hFn⟩ := frameM hpre hk
  have hfr : SameOutside m.dmem st.data.dmem (Wr m) := (h.fx.bd.fr.trans h.fx.fr).mono fun a ha =>
    ha.elim id fun hx => (miss_Xk hpre h.fx.bd h.fx.k0 a hx).2.2.2
  have hbm : Mapped st.data.dmem (lab basesL) 48 := (hpre.obMap .bases trivial).of_kept hk
  have hbn : NoWrap (lab basesL) 48 := hpre.obNw .bases trivial
  have a1 : Apart (lab basesL) 48 (W m) (wN + 8) := hpre.obW .bases trivial
  have hFn' := hFn
  have hbn' := hbn
  unfold Apart at a1
  unfold NoWrap at hFn' hbn'
  let E := Env.ofMachine st.data [(Fb m, 960), (lab basesL, 48)] (fun _ => 0) (Host.addrOf (k + 94)).toBitVec
  have hwf : E.WF := by env_with [⟨hFm, hFn⟩, ⟨hbm, hbn⟩] [a1, g0, g2, g3, g5, hFn', hbn']
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.rsp, fb16]
  have hr13 : st.data.regs.get64 .r13 = Fb m + BitVec.ofNat 64 176 := by rw [Fb_add]; exact h.r13
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 t := h.rbp
  have hrbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 t := h.rbx
  have hal := fb_al hpre
  have hm : Match E (T55 t) st.data := by
    match_with using [T55] [hrsp, hr13, hrbp, hrbx] [hal]
    exact (Env.base_eq rfl).trans rfl
  walk_open hp hw hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have hfx1 : TFix m t d0 st1 := TFix.walkR hpre h.fx rfl hm1 hwf a1ww (by decide)
    (by simp [wordsAvoid, wsh, ws]) (by simp [wordsAvoid, wsh, fws]; intro x hx; omega) (by decide)
  have f1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
  have hW : ∀ o, o + 8 ≤ 944 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 (o + 16) 8).eval E := fun o ho => by
    rw [← Fb_add]; exact hm1.word hwf (r := 0) (sz := 960) (by rw [a1rg]; rfl) rfl (by omega)
  have hbase : E.load 1 (8 * t) 8 = baseT t := by
    rw [load_eq rfl hbm (by omega)]
    exact base_w hpre hfr ht6
  have w : ∀ o v, o + 8 ≤ 944 → loadSym S.mem 0 (o + 16) 8 = v → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      v.eval E := fun o v ho hv => by rw [hW o ho, hv]
  have hX : XOk m st.data.dmem (fun a => ∃ p ∈ [(0, 32, 72), (0, 80, 88), (0, 120, 144), (0, 152, 160),
      (0, 520, 600)], (Fb m).toNat + p.2.1 ≤ a.toNat ∧ a.toNat < (Fb m).toNat + p.2.2) := by
    intro a ⟨p, hp, h1, h2⟩
    refine .inl (win_some hpre ?_)
    have := List.all_eq_true.mp (show limOk [(0, 32, 72), (0, 80, 88), (0, 120, 144), (0, 152, 160),
      (0, 520, 600)] = true by decide) p hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
    unfold NoWrap at hwn
    rw [inRange_iff (by omega)]
    omega
  have hrow : RowAt m t d0 st1.data.dmem := h.row.keep f1 hX h.fx.k0 (fun j hj hx => by
    obtain ⟨p, hp, h1, h2⟩ := hx
    rw [off2, toNat_add_ofNat _ _ (by omega)] at h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only at h1 h2 <;> omega)
    (MallocKit.live_eq f1 (fun i hi hx => by
      obtain ⟨p, hp, h1, h2⟩ := hx
      have := hpre.wG
      unfold Apart at this
      have hbw := AllocModel.base_nw
      unfold NoWrap at hbw
      rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only at h1 h2 <;> omega) _)
  refine .done _ ⟨hpc1, nFl_pos ht6, ⟨ht6, ?_, hfx1, hrow, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact ((reg_of hm1 a1sp).trans (eval_ptr rfl 16)).trans (fb16 m)
  · exact ((reg_of hm1 a1r13).trans (eval_ptr rfl 176)).trans (Fb_add m 160)
  · intro p hp
    simp only [twS, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (w 16 _ (by decide) a1m32).trans hbase
    · exact (w 136 _ (by decide) a1m152).trans hbase
    · exact w 24 _ (by decide) a1m40
    · exact w 64 _ (by decide) a1m80
  · refine VVAt.nil (w 104 _ (by decide) a1m120) ?_ ?_
    · rw [off2]; exact w 112 _ (by decide) a1m128
    · rw [off2]; exact w 120 _ (by decide) a1m136
  · refine VVAt.nil (w 32 _ (by decide) a1m48) ?_ ?_
    · rw [off2]; exact w 40 _ (by decide) a1m56
    · rw [off2]; exact w 48 _ (by decide) a1m64
  · intro hc0
    exact absurd (by unfold capAt; rw [w 104 _ (by decide) a1m120]; rfl) hc0
  · intro v hv hc0
    simp only [hs0, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact absurd (by unfold capAt; rw [w 104 _ (by decide) a1m120]; rfl) hc0
    · exact absurd (by unfold capAt; rw [w 32 _ (by decide) a1m48]; rfl) hc0
  · exact (reg_of hm1 a1bp).trans rfl
  · refine (reg_of hm1 a1bx).trans ?_
    unfold PushKit.ptrAt; rw [off2]; exact (w 112 _ (by decide) a1m128).symm
  · exact (reg_of hm1 a1r14).trans (flS_eval hl32 E)
  · refine (reg_of hm1 a1r15).trans ?_
    show BinOp.apply .add .W64 ((flS t).eval E) (BitVec.ofNat 64 (456 * flN.getD t 0)) = _
    rw [flS_eval hl32 E]
    unfold flA nFl
    simp only [Nat.mul_zero, BitVec.add_zero]
    rfl

end

end X86.Pilot.LayoutOf
