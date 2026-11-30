module

public import X86.Pilot.NewCall0XChSteps10
import all X86.Pilot.NewCall0XChW

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, the scatter

`t374`: digest `k` to the ends' slot of running chain `k` (`scatOk`), the next or the end (`endsK_full`).
-/

namespace X86.Pilot.NewCall0XChSteps11

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts
  X86.Pilot.NewCall0XChComp X86.Pilot.NewCall0XChKit X86.Pilot.NewCall0XChW X86.Pilot.NewCall0XChAl
  X86.Pilot.NewCall0XChKit3 X86.Pilot.NewCall0XChKit4 X86.Pilot.PushKit X86.Pilot.STHPush
  X86.Pilot.NewCall0XChSteps5 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XChKit6

@[expose] public section

theorem rc_lt {m : MachineData} {i f k : Nat} (hk : k < nR m i f) : rc m i f k < 58 := by
  have : rc m i f k = (run m i f)[k] := by simp [rc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rw [this]
  exact (mem_runJ.mp (List.getElem_mem hk)).1

theorem endsK_succ {m : MachineData} {i f k : Nat} (hk : k < nR m i f) (c : Nat) :
    endsK m i f (k + 1) c = if c = rc m i f k then chAt m i c (f + 1) else endsK m i f k c := by
  have : rc m i f k = (run m i f)[k] := by simp [rc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  unfold endsK
  rw [List.take_add_one, List.getElem?_eq_getElem hk, this]
  by_cases h : c = (run m i f)[k]
  · simp only [Option.toList_some, List.mem_append, List.mem_singleton, h, or_true, ite_true]
  · simp only [Option.toList_some, List.mem_append, List.mem_singleton, h, or_false, ite_false]

/-- Sixteen bytes from their two words, both sides data memory. -/
theorem bytes16 {d d' : DataMem} {a b : BitVec 64} (ha : Mapped d a 16) (hb : Mapped d' b 16)
    (h0 : word d a = word d' b) (h8 : word d (a + BitVec.ofNat 64 8) = word d' (b + BitVec.ofNat 64 8)) :
    bytesOf d a 16 = bytesOf d' b 16 := by
  have ha0 : Mapped d a 8 := fun t ht => ha t (by omega)
  have hb0 : Mapped d' b 8 := fun t ht => hb t (by omega)
  have ha8 : Mapped d (a + BitVec.ofNat 64 8) 8 := fun t ht => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ha _ (by omega)
  have hb8 : Mapped d' (b + BitVec.ofNat 64 8) 8 := fun t ht => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hb _ (by omega)
  unfold bytesOf
  refine List.map_congr_left fun t ht => congrArg (fun o => Option.getD o 0) ?_
  have ht := List.mem_range.mp ht
  rcases Nat.lt_or_ge t 8 with h | h
  · rw [get?_of_word ha0 h, get?_of_word hb0 h, h0]
  · have e : ∀ x : BitVec 64, x + BitVec.ofNat 64 t = x + BitVec.ofNat 64 8 + BitVec.ofNat 64 (t - 8) := fun x => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (t - 8) = t by omega]
    rw [e a, e b, get?_of_word ha8 (by omega), get?_of_word hb8 (by omega), h8]

theorem eq_lit {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => h (by
      have := congrArg BitVec.toNat e
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)
    simp [this, h]

variable [AllocModel] [XHost]

/-- **A digest scattered** (374 to 374 or 388). -/
theorem t374 {k : Nat} (hp : Placed code k) : T374 k := by
  intro m hpre _ i d0 ⟨f, k'⟩ st _ hX
  dsimp only at hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hY := hX.yg
  have hB := hY.yr.yb.xh.xb
  have hrb := hY.yr.rb
  have hFr := hrb.blk.1
  have hFg := hY.gblk.1
  have hnr := hFr.nw
  unfold NoWrap at hnr
  have hng := hFg.nw
  unfold NoWrap at hng
  have hlt := hX.lt
  have hle := hrb.le
  have hn58 := nR_le m i f
  have ha1 : (pR m st.data.dmem + BitVec.ofNat 64 (8 * k')).toNat = (pR m st.data.dmem).toNat + 8 * k' :=
    toNat_add_ofNat _ _ (by unfold nR at hlt; unfold pR; omega)
  have ha2 : (st.data.regs.get64 .rbx + BitVec.ofNat 64 (16 * k')).toNat =
      (st.data.regs.get64 .rbx).toNat + 16 * k' := toNat_add_ofNat _ _ (by omega)
  let E := Env.ofMachine st.data [(R m, 3392), (pR m st.data.dmem + BitVec.ofNat 64 (8 * k'), 8),
    (st.data.regs.get64 .rbx + BitVec.ofNat 64 (16 * k'), 16)] (fun _ => 0) 0
  have hwf : E.WF := env2 hpre hB hFr ha1 (by unfold nR at hlt; omega) (by decide) hFg ha2 (by omega) (by decide)
    hY.sepG.symm _ _
  have hm1map : Mapped st.data.dmem (pR m st.data.dmem + BitVec.ofNat 64 (8 * k')) 8 :=
    (sub_ok hFr ha1 (by unfold nR at hlt; omega)).1
  have hel : word st.data.dmem (pR m st.data.dmem + BitVec.ofNat 64 (8 * k')) = BitVec.ofNat 64 (rc m i f k') :=
    hrb.els k' hlt
  have hm : Match E I374 st.data := by
    have h0 : Match E (init [3392, 8, 16] [(.rcx, .ptr 1 0), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hX.rcx.trans ((BitVec.add_zero _).symm.trans (eval_ptr rfl 0).symm),
        hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 4)
      (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias ?_).withBound ?_
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .rax) = _
      rw [hX.rax, Env.base_eq (b := st.data.regs.get64 .rbx + BitVec.ofNat 64 (16 * k')) (n := 16) rfl,
        show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
    · show (E.load 1 0 8).toNat < 58
      rw [load_eq (r := 1) rfl hm1map (by decide), BitVec.add_zero, hel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := rc_lt hlt; omega)]
      exact rc_lt hlt
  ok_split w374_ok with kp2 ax2 cx2 sp2 sc2 ww2 rg2
  walk_open0 hp w374 hwf hX.pc hm as st1 hm1 hc1 hpc1
  · walk_conds at hc1
    change st.data.regs.get64 .r12 = st.data.regs.get64 .rax at hc1
    rw [hX.r12, hX.rax] at hc1
    have := congrArg BitVec.toNat hc1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  · walk_conds at hc1
    have h1 := hc1.1
    rw [load_eq (r := 1) rfl hm1map (by decide), BitVec.add_zero, hel] at h1
    have h58 := rc_lt hlt
    have : BitVec.ult (BitVec.ofNat 64 (rc m i f k')) (58#64) = true := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]
      omega
    rw [this] at h1
    exact absurd h1 (by decide)
  all_goals walk_conds at hc1
  all_goals
    have hf1 := frR hm1 hwf ww2 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp2).trans (eval_ptr rfl 16)
    have c1 := chg_walk hpre hB hf1 hk1 (by decide)
    have hyk := yk_walk (m := m) (lim := [(0, 1232, 2160)]) (by decide)
    obtain ⟨hH1, hb1⟩ := hat_chg hpre hY.yr.yb c1 hyk fun x hx => absurd hx (by simp)
    have hB1 := xb_walk hpre hB hm1 hwf ww2 rfl (by decide) hsp
    have hkf : ∀ {o n : Nat}, keepB [(0, 1232, 2160)] o n = true → KF m _ o n := fun h => kf_walk h
    have h32 := kf_word hpre hf1 (hkf (o := 32) (by decide))
    have h40 := kf_word hpre hf1 (hkf (o := 40) (by decide))
    have hr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp2 hq
    obtain ⟨hOg, hkg⟩ := c1.ob hY.gblk hb1 fun x hx => absurd hx (by simp)
    have hyg : YG m i d0 f st1 := ⟨⟨yb_chg hpre hY.yr.yb hB1 hH1 hf1 hyk hY.yr.yb.lt,
      (kf_word hpre hf1 (hkf (by decide))).trans hY.yr.f48, by rw [hr .r13 (by simp), hY.yr.r13]; unfold pR; rw [h32],
      hY.yr.ne, rb_chg c1 hrb h32 h40 hb1 fun x hx => absurd hx (by simp)⟩, (hr .rbp (by simp)).trans hY.rbp,
      by rw [hr .rbx (by simp)]; exact hOg, by unfold pR cR; rw [hr .rbx (by simp), h32, h40]; exact hY.sepG,
      by rw [hr .rbx (by simp)]; exact dg_kb hkg (by decide) hY.cp⟩
    have hmR1 := (mapR hpre (hB1.k0.trans (hB1.kp))).1
    have hmR0 := (mapR hpre (hB.k0.trans (hB.kp))).1
    have hl1 : E.load 1 0 8 = BitVec.ofNat 64 (rc m i f k') := by
      rw [load_eq (r := 1) rfl hm1map (by decide), BitVec.add_zero, hel]
    have hm2 : Mapped st.data.dmem (st.data.regs.get64 .rbx + BitVec.ofNat 64 (16 * k')) 16 :=
      (sub_ok hFg ha2 (by omega)).1
    have hslot : ∀ c < 58, bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 1216 + BitVec.ofNat 64 (16 * c)) 16 =
        if c = rc m i f k' then chAt m i c (f + 1) else endsK m i f k' c := fun c hc => by
      have hsc := List.all_eq_true.mp sc2 c (List.mem_range.mpr hc)
      simp only [Bool.and_eq_true, beq_iff_eq] at hsc
      obtain ⟨s0, s8⟩ := hsc
      have w0 := hm1.word hwf (r := 0) (o := 1232 + 16 * c) (sz := 3392) (by rw [rg2]; rfl) rfl (by omega)
      have w8 := hm1.word hwf (r := 0) (o := 1240 + 16 * c) (sz := 3392) (by rw [rg2]; rfl) rfl (by omega)
      rw [s0] at w0
      rw [s8] at w8
      simp only [Sym.eval, SBool.eval, hl1, eq_lit (show rc m i f k' < 2 ^ 64 by have := rc_lt hlt; omega)
        (show c < 2 ^ 64 by omega)] at w0 w8
      have e0 : SP m + BitVec.ofNat 64 1216 + BitVec.ofNat 64 (16 * c) = R m + BitVec.ofNat 64 (1232 + 16 * c) := by
        rw [sp_add]
      have e8 : SP m + BitVec.ofNat 64 1216 + BitVec.ofNat 64 (16 * c) + BitVec.ofNat 64 8 =
          R m + BitVec.ofNat 64 (1240 + 16 * c) := by
        rw [sp_add, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + 1216 + 16 * c + 8 = 1240 + 16 * c by omega]
      have hM : ∀ {d : DataMem}, Mapped d (R m) 3392 →
          Mapped d (SP m + BitVec.ofNat 64 1216 + BitVec.ofNat 64 (16 * c)) 16 := fun hmR t ht => by
        rw [sp_add, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hmR _ (by omega)
      by_cases hcr : c = rc m i f k'
      · have hrc : rc m i f k' = c := hcr.symm
        simp only [hrc, decide_true, ite_true] at w0 w8
        have hi : (if c = rc m i f k' then chAt m i c (f + 1) else endsK m i f k' c) = chAt m i c (f + 1) := by
          rw [ite_eq_left_iff]
          exact fun h => absurd hcr h
        rw [hi, bytes16 (hM hmR1) hm2 (by rw [e0, w0, load_eq (r := 2) rfl hm2 (by decide), BitVec.add_zero])
          (by rw [e8, w8, load_eq (r := 2) rfl hm2 (by decide)]), hY.cp k' hlt, hrc]
      · have hrc : ¬rc m i f k' = c := fun e => hcr e.symm
        simp only [hrc, decide_false, Bool.false_eq_true, ite_false] at w0 w8
        have hi : (if c = rc m i f k' then chAt m i c (f + 1) else endsK m i f k' c) = endsK m i f k' c := by
          rw [ite_eq_right_iff]
          exact fun h => absurd h hcr
        rw [hi, bytes16 (hM hmR1) (hM hmR0) (by rw [e0, w0, load_eq (r := 0) rfl hmR0 (by omega)])
          (by rw [e8, w8, load_eq (r := 0) rfl hmR0 (by omega)]), hX.ends c hc]
  all_goals
    have hb1e : E.base 1 + BitVec.ofInt 64 8 = pR m st.data.dmem + BitVec.ofNat 64 (8 * (k' + 1)) := by
      rw [Env.base_eq (b := pR m st.data.dmem + BitVec.ofNat 64 (8 * k')) (n := 8) rfl,
        show BitVec.ofInt 64 (8 : Int) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 8 * k' + 8 = 8 * (k' + 1) by omega]
    have hr13 : E.regs .r13 = pR m st.data.dmem + BitVec.ofNat 64 (8 * nR m i f) := hY.yr.r13
    have hpR : pR m st1.data.dmem = pR m st.data.dmem := h32
  · have hne : k' + 1 ≠ nR m i f := fun e => hc1.1 (by rw [hb1e, hr13, e])
    refine .done _ (.inl ⟨hpc1, hyg, fun c hc => (hslot c hc).trans (endsK_succ hlt c).symm, by omega, ?_, ?_,
      by rw [hr .r12 (by simp)]; exact hX.r12, by rw [hr .r14 (by simp), hpR]; exact hX.r14v⟩)
    · rw [reg_of hm1 ax2]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .rax) = _
      rw [hX.rax]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add, show 16 + 16 * k' = 16 * (k' + 1) by omega]
    · rw [reg_of hm1 cx2, hpR, ← hb1e]
      exact eval_ptr rfl 8
  · have he : k' + 1 = nR m i f := by
      have h1 := hc1.1
      rw [hb1e, hr13, BitVec.add_right_inj] at h1
      have := congrArg BitVec.toNat h1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    refine .done _ (.inr ⟨hpc1, hyg.yr.yb, fun c hc => ?_, hyg.yr.f48, hyg.yr.ne, hyg.yr.rb,
      by rw [hr .r14 (by simp), hpR]; exact hX.r14v, hyg.rbp, hyg.gblk, hyg.sepG⟩)
    rw [hslot c hc, ← endsK_succ hlt c, he]
    exact endsK_full hc

end

end X86.Pilot.NewCall0XChSteps11
