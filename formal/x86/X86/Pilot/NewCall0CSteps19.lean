module

public import X86.Pilot.NewCall0CSteps18
import all X86.Pilot.NewCall0CW1661
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the bus's layers, past the sumcheck (1678, 1684)

`s1678`: the sumcheck failed, to the frees (1799) with the replay failed; else `skip_scalars(12 >> parity)`.
`s1684`: that failed, to the frees; else the step (frame 56), the challenges' length (RBP) and `16 len` (frame 104),
the samples' loop at `s = 0`.
-/

namespace X86.Pilot.NewCall0CSteps19

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1661 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12
  X86.Pilot.NewCall0CSteps17

@[expose] public section

/-- `skip_scalars`' count as the binary computes it: `12 >> (l & 1)`. -/
theorem sk_cnt (l : Nat) : BinOp.apply .shr .W64 (BitVec.ofNat 64 12) (BitVec.ofNat 64 (l % 2)) =
    BitVec.ofNat 64 (3 * 2 ^ stp l) := by
  rcases stp_cases l with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide

/-- The step as the binary computes it: `2 - (l & 1)`. -/
theorem stp_eq (l : Nat) : BinOp.apply .sub .W64 (BitVec.ofNat 64 2) (BitVec.ofNat 64 (l % 2)) =
    BitVec.ofNat 64 (stp l) := by
  rcases stp_cases l with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide

theorem rscL_none {m : MachineData} {i l : Nat} {pt : List E} {x : WS} (h : rscL m i l pt x = none) :
    layer1 (cIn m i).z l pt x = none := by
  rw [layer1_eq]
  unfold rscL smp1 at h
  rw [h]
  rfl

theorem skL_none {m : MachineData} {i l : Nat} {pt : List E} {x : WS} {r : List E × WS}
    (hr : rscL m i l pt x = some r) (h : skL m i l r.2 = none) : layer1 (cIn m i).z l pt x = none := by
  rw [layer1_eq]
  unfold rscL smp1 at hr
  unfold skL at h
  rw [hr, Option.bind_some, h]
  rfl

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [XHost] in
theorem _root_.X86.Pilot.NewCall0CCuts.HL.same
    {st st' : MachineState} (h : HL m i d0 st) (he : st'.data.dmem = st.data.dmem)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (h12 : st'.data.regs.get64 .r12 = st.data.regs.get64 .r12) : HL m i d0 st' :=
  ⟨h12.trans h.r12, h.l8, h.hi0, h.rt, h.pw, h.lm, h.lb, h.ck, h.sl, by rw [he, hbx]; exact h.rw,
    by rw [he, hbx]; exact h.blk, by rw [he]; exact h.hb, by rw [he, hbx]; exact h.ap, by rw [he]; exact h.hw,
    by rw [he]; exact h.w48, by rw [he]; exact h.w96, by rw [he]; exact h.w64, by rw [he]; exact h.w72,
    by rw [he]; exact h.w40⟩

omit [XHost] in
theorem _root_.X86.Pilot.NewCall0CCuts.VF.same {o : Nat} {xs : List E} {st st' : MachineState} (h : VF m d0 o xs st)
    (he : st'.data.dmem = st.data.dmem) (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx) :
    VF m d0 o xs st' := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> (try rw [hbx]) <;> rw [he] <;> assumption

omit [AllocModel] [XHost] in
theorem va_same {st st' : MachineState} (h : VA m 480 592 st) (he : st'.data.dmem = st.data.dmem) :
    VA m 480 592 st' := by
  unfold VA at h ⊢
  rw [he]
  exact h

/-- **To the frees** with the same memory and the layer failed. -/
theorem x1799_of {k t l : Nat} {pt : List E} {x : WS} {st st1 : MachineState} (hB : CB m i d0 st)
    (hs : HL m i d0 st) (h4 : ∃ y, rp4 m i = some y) (hd : busDepth (szOf m i) < 64) (hly : LyAt m i t l pt x)
    (hn : layer1 (cIn m i).z l pt x = none) (hV : VF m d0 480 pt st) {xs : List E} (hV2 : VF m d0 592 xs st)
    (hva : VA m 480 592 st) (hpc : st1.pc = Host.addrOf (k + 1799)) (he : st1.data.dmem = st.data.dmem)
    (hdf : st1.data.df = st.data.df) (hsp : rspOf st1.data = SP m)
    (hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (h12 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12) : X1799 k m i d0 st1 :=
  have hs1 := hs.same he hbx h12
  ⟨hpc, cb_dmem hB he hdf hsp, hs.nr h4 hd (hly.none hd hn), hs1.blk, hs1.hb, hs1.ap,
    ⟨pt.length, (hV.same he hbx).toVH⟩, ⟨xs.length, (hV2.same he hbx).toVH⟩, va_same hva he⟩

/-- **Back from `replay_sumcheck`** (1678 to 1799 or 1684). -/
theorem s1678 {k : Nat} (hp : Placed code k)
    (hsk : Spec (Labels.label X86.Code.F.Skip_scalars.sym) SkipScalars.PreImg SkipScalars.Post) : S1678 k := by
  intro m hpre hc i d0 t st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1684)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1678c st.data := mT hpre hX.cb hX.r15 _
  obtain ⟨g0, -, g2, g3, -, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨l, pt, x, hly, h14, h80, hV, hva, hok, her⟩ := hX.ly
  ok_split w1678c_ok with kp0 r150 sp0 mem0 rg0 kp1 ax1 si1 di1 r151 sp1 ra1 rg1 ww1
  walk_open hp w1678c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- the sumcheck failed
    have h := hc1.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615))) = true at h
    rw [Bool.not_eq_true'] at h
    have hax := neM h
    have hn : rscL m i l pt x = none := by
      cases e : rscL m i l pt x with
      | none => rfl
      | some r => exact absurd (hok r e).1 hax
    obtain ⟨-, xs, hV2⟩ := her hn
    exact .done _ (.inl (x1799_of hX.cb hX.hs hX.y4 hX.dp hly (rscL_none hn) hV hV2 hva hpc1
      (hm1.dmem_eq hwf mem0) hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16))
      (reg_all hm1 kp0 (q := .rbx) (by simp)) (reg_all hm1 kp0 (q := .r12) (by simp))))
  · -- `skip_scalars(12 >> parity)`
    have h := hc1.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615))) = false at h
    rw [Bool.not_eq_false'] at h
    have hax := eqM h
    obtain ⟨r, hr⟩ : ∃ r, rscL m i l pt x = some r := by
      cases e : rscL m i l pt x with
      | none => exact absurd hax (her e).1
      | some r => exact ⟨r, rfl⟩
    obtain ⟨-, hT, hV2⟩ := hok r hr
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp1 (q := .rbx) (by simp)
    have h12 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12 := reg_all hm1 kp1 (q := .r12) (by simp)
    refine sk_call hsk hpre hc h0 hX.cb hT (lim := [(0, 8, 16)]) (by decide) hf1 (hm1.kept hwf) hm1.df
      ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) ((reg_of hm1 di1).trans (eval_ptr rfl 1232))
      (c := 3 * 2 ^ stp l) ((reg_of hm1 si1).trans (by
        show BinOp.apply .shr .W64 (BitVec.ofNat 64 12) (st.data.regs.get64 .r14) = _
        rw [h14, sk_cnt])) (by rcases stp_cases l with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> decide) hpc1
      fun st2 hpc2 hB2 hcs hf2 hf12 hk2 hlv2 hok2 her2 => .done _ (.inr ⟨hpc2, hB2, hX.lt,
        (hcs .r15 rfl).trans ((reg_of hm1 r151).trans (eval_ptr rfl 1232)),
        ⟨l, pt, x, r, hly, hr, (hcs .r14 rfl).trans ((reg_all hm1 kp1 (q := .r14) (by simp)).trans h14), ?_,
          hV.keepK hpre hX.cb (by decide) hf2 (fun q hq => stk_skw hpre (by decide) hq) hk2 hlv2
            ((hcs .rbx rfl).trans hbx),
          hV2.keepK hpre hX.cb (by decide) hf2 (fun q hq => stk_skw hpre (by decide) hq) hk2 hlv2
            ((hcs .rbx rfl).trans hbx),
          hva.keepK hpre hf2 (fun q hq => stk_skw hpre (by decide) hq), fun y hy => hok2 y hy,
          fun hn => by rw [her2 hn]; decide⟩, hX.y4, hX.dp,
        hX.hs.keepK hpre hX.cb hf2 (fun q hq => stk_skw hpre (by decide) hq) hk2 hlv2 ((hcs .rbx rfl).trans hbx)
          ((hcs .r12 rfl).trans h12)⟩)
    unfold vA at h80 ⊢
    rw [← h80]
    exact keepW hf2 (by rw [r_off hpre (by omega)]; omega) fun q hq => by
      rw [r_off hpre (by omega)]
      rcases hq with hq | hq
      · have := inLim1 hq
        omega
      · unfold SkW at hq
        omega

/-- **Back from `skip_scalars`** (1684 to 1799 or 1694): the samples' loop started. -/
theorem s1684 {k : Nat} (hp : Placed code k) : S1684 k := by
  intro m hpre hc i d0 t st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1684c st.data := mT hpre hX.cb hX.r15 _
  have hmR := (mapR hpre hX.cb.cf.kept).1
  obtain ⟨g0, -, g2, g3, -, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨l, pt, x, r, hly, hr, h14, h80, hV, hV2, hva, hok, her⟩ := hX.ly
  ok_split w1684c_ok with kp0 r150 sp0 mem0 rg0 kp1 ax1 bp1 r141 r151 sp1 rg1 w1041 w561 ww1
  walk_open hp w1684c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- `skip_scalars` failed
    have h := hc1.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615))) = true at h
    rw [Bool.not_eq_true'] at h
    have hax := neM h
    have hn : skL m i l r.2 = none := by
      cases e : skL m i l r.2 with
      | none => rfl
      | some y => exact absurd (hok y e).1 hax
    exact .done _ (.inl (x1799_of hX.cb hX.hs hX.y4 hX.dp hly (skL_none hr hn) hV hV2 hva hpc1
      (hm1.dmem_eq hwf mem0) hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16))
      (reg_all hm1 kp0 (q := .rbx) (by simp)) (reg_all hm1 kp0 (q := .r12) (by simp))))
  · -- the samples' loop
    have h := hc1.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615))) = false at h
    rw [Bool.not_eq_false'] at h
    have hax := eqM h
    obtain ⟨y, hy⟩ : ∃ y, skL m i l r.2 = some y := by
      cases e : skL m i l r.2 with
      | none => exact absurd hax (her e)
      | some y => exact ⟨y, rfl⟩
    have hT := (hok y hy).2
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hlv1 := fw_lv hpre (lim := [(0, 56, 64), (0, 104, 112)]) (by decide) hf1
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp1 (q := .rbx) (by simp)
    have h12 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12 := reg_all hm1 kp1 (q := .r12) (by simp)
    have hY : ∀ q, InLim m [(0, 56, 64), (0, 104, 112)] q → StkOk m q := fun q hq =>
      stk_skw hpre (lim := [(0, 56, 64), (0, 104, 112)]) (by decide) (.inl hq)
    have hr0 : w1684c.S1.regions[0]? = some 3392 := by rw [rg1]; rfl
    have hc16 := hV2.cap
    have hle := hV2.le
    have hlen : word st.data.dmem (R m + BitVec.ofNat 64 608) = BitVec.ofNat 64 r.1.length := by
      have e := hV2.len
      unfold PushKit.lenAt vA at e
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e
      apply BitVec.eq_of_toNat_eq
      rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hl0 : E.load 0 608 8 = BitVec.ofNat 64 r.1.length := (load_eq (r := 0) rfl hmR (by decide)).trans hlen
    have hstp := stp_cases l
    refine .done _ (.inr ⟨hpc1, cb_walk hpre hX.cb hm1 hwf ww1 rfl (by decide)
      ((reg_of hm1 sp1).trans (eval_ptr rfl 16)), ⟨hX.lt, by decide⟩,
      ⟨l, pt, x, r, y, ⟨hly, hr, hy, by omega, ?_, ?_, ?_, hV.keep hpre (by decide) hf1 (fun q hq => by
          have := inLim_two (m := m) hq
          exact ⟨by omega, by omega, fun h0 hi => fresh_Z hpre hX.cb (hV.blk h0).fresh hi ⟨by omega, by omega⟩⟩)
          hk1 (fun q _ => congrFun hlv1 q) hbx, hva.keepK hpre hf1 hY⟩,
        (reg_of hm1 r141).trans rfl, (reg_of hm1 bp1).trans hl0,
        hV2.keepK hpre hX.cb (by decide) hf1 hY hk1 hlv1 hbx,
        hT.keep hpre hf1 fun q hq => .inl (by have := inLim_two (m := m) hq; omega)⟩, hX.y4, hX.dp,
      hX.hs.keepK hpre hX.cb hf1 hY hk1 hlv1 hbx h12⟩)
    · unfold vA at h80 ⊢
      rw [← h80]
      exact keepW hf1 (by rw [r_off hpre (by omega)]; omega) fun q hq => by
        have := inLim_two (m := m) hq
        rw [r_off hpre (by omega)]
        omega
    · unfold vA
      rw [Sym.Match.word hm1 hwf hr0 rfl (by decide), w561]
      show BinOp.apply .sub .W64 (BitVec.ofNat 64 2) (st.data.regs.get64 .r14) = _
      rw [h14, stp_eq]
    · unfold vA
      rw [Sym.Match.word hm1 hwf hr0 rfl (by decide), w1041]
      show BinOp.apply .shl .W64 (E.load 0 608 8) (BitVec.ofNat 64 4) = _
      rw [hl0, shl_ofNat _ (by decide), Nat.mul_comm]

end

end X86.Pilot.NewCall0CSteps19
