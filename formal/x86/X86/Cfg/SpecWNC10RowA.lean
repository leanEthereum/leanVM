module

public import X86.Cfg.SpecWNC10Kit
public import X86.Cfg.SpecWNC10Walks

/-!
# `FillCtx::fill`'s pool task, every step's writes confined: a row's head, operands, counts, padding, tail

The pilot's `mc_slots` (`memcpy`'s window: slots of `staged`'s buffer, its zone in the frame), `s116`, `s129`, `s157`,
`s170`, `s208`, `s283`, `s393` over `wstepX Alloc.Reg (Wt m)`: the walks write the frame and slots of `staged`'s buffer
(`covStg`).
-/

@[expose] public section

namespace X86.Pilot.NC10RowCall

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC10Model X86.Pilot.NC10StageModel X86.Pilot.NC10StageKit
open X86.Pilot.NC10Stage2Kit X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts X86.Pilot.NC10Entry X86.Pilot.NC10RowKit
open X86.Pilot.NC10RowPre

section
variable [AllocModel] [XHost]

/-- **A `memcpy` of `n` words into slots `k0 ..` of row `i`** from an object the row reads, at a call leaf whose
walk from `st0` wrote the frame alone: the row's `Fix` and the frame's words carried, the slots the object's words. -/
theorem mc_slotsW {k i' : Nat} (hmc : SpecWX Alloc.Reg (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) {cv :
    Cv} {m : MachineData}
    (hpre : Pre m) (hb : BPc m) (hal : (rspOf m).toNat % 16 = 8) {t j : Nat} {c p : BitVec 64} {i : Nat}
    {ws : List (Nat × BitVec 64)} {env : Env} {st0 st : MachineState} (hF : Fix cv m t j c p i st0)
    (hf0 : SameOutside st0.data.dmem st.data.dmem (InRange (G m) 384)) (hk0 : Kept st0.data.dmem st.data.dmem)
    (hcf : CallFrame m (G m) ws st.data) (hws : ∀ q ∈ ws, q.1 + 8 ≤ 392)
    (hpc : Stop.Ok env k st (.call "memcpy" i')) (hsp : rspOf st.data = G m) {k0 n : Nat}
    (hk' : k0 < widthOf m) (hkn : k0 + n ≤ widthOf m) {a : BitVec 64} (ha : RO m a (8 * n))
    (hdi : st.data.regs.get64 .rdi = vP m p i + BitVec.ofNat 64 (8 * k0)) (hsi : st.data.regs.get64 .rsi = a)
    (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (8 * n)) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i') → rspOf st'.data = G m + BitVec.ofNat 64 8 →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) → CallFrame m (G m) ws st'.data →
      Fix cv m t j c p i st' → SameOutside st0.data.dmem st'.data.dmem (XW m p i k0 n) →
      (∀ q < n, word st'.data.dmem (vP m p i + BitVec.ofNat 64 (8 * (k0 + q))) =
        word m.dmem (a + BitVec.ofNat 64 (8 * q))) →
      Eventually (wstepX Alloc.Reg (Wt m)) R st') :
    Eventually (wstepX Alloc.Reg (Wt m)) R st := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  have wg := win_ge
  have hfN := hpre.fNw
  unfold NoWrap at hfN
  have hS := hF.stg.keep hk0 (live_keep hf0 fun _ => g_reg hpre)
  have hc := stg_c hS hb.wPos
  have hi : i < 64 := by have := hF.ilt; have := sl_le hF.jlt; omega
  obtain ⟨de, dle, dN, dM⟩ := slots_nat hS hc hi hk' hkn
  have aN := ha.nw
  unfold NoWrap at aN
  have aW := ha.win
  unfold Apart at aW
  have sa : n = 0 ∨ p.toNat + 8 * c.toNat ≤ a.toNat ∨ a.toNat + 8 * n ≤ p.toNat := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exact .inl h0
    · have a1 := stg_apart hS hc ha.map (by omega)
      unfold Apart at a1
      exact .inr a1
  have sw := stg_apart hS hc hpre.fMap (by omega)
  unfold Apart at sw
  have hz : (G m - BitVec.ofNat 64 40).toNat = (G m).toNat - 40 := toNat_below (by omega)
  have hlen : Memcpy.len st.data = 8 * n := by
    show (st.data.regs.get64 .rdx).toNat = 8 * n
    rw [hdx, BitVec.toNat_ofNat]
    have := hpre.wBig
    show 8 * n % 2 ^ 64 = 8 * n
    omega_only [this, hkn]
  have hdst : Memcpy.dst st.data = vP m p i + BitVec.ofNat 64 (8 * k0) := hdi
  have hsrc : Memcpy.src st.data = a := hsi
  have hzone : Memcpy.zone st.data = G m - BitVec.ofNat 64 40 := by
    unfold Memcpy.zone
    rw [hsp]
  have hzm : Mapped st.data.dmem (G m - BitVec.ofNat 64 40) 48 :=
    (mapped_sub hpre.fMap hpre.fNw (by omega) (by omega)).of_kept hcf.kept
  have hP : Memcpy.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdst, hlen]; exact dM
    · rw [hdst, hlen]; unfold NoWrap; omega
    · rw [hsrc, hlen]; exact ha.map.of_kept hcf.kept
    · rw [hsrc, hlen]; exact ha.nw
    · rw [hdst, hsrc, hlen]; unfold Apart; omega
    · rw [hzone]; exact hzm
    · rw [hzone]; unfold NoWrap; omega
    · rw [hdst, hlen, hzone]; unfold Apart; omega
    · rw [hsrc, hlen, hzone]; unfold Apart; omega
    · rw [hsp]; omega
    · exact hcf.df.trans hpre.df
  refine CallFrame.stepWX hcf hpc hmc hP
    (fun x hx => Or.elim hx (fun h => stgIn hS hc (b := vP m p i + BitVec.ofNat 64 (8 * k0)) (n := 8 * n)
      (by rw [de]; omega_only []) (by rw [de]; omega_only [dle]) (by rwa [hdst, hlen] at h))
      fun h => wtIn hpre (a := G m - BitVec.ofNat 64 40) (n := 40) (by unfold NoWrap; omega_only [hz, g2])
        (by omega_only [hz, g1, wg]) (by omega_only [hz, g1, wg]) (by rwa [hzone] at h)) (X := fun x => InRange (vP m p
            i + BitVec.ofNat 64 (8 * k0)) (8 * n) x ∨
    InRange (G m - BitVec.ofNat 64 40) 40 x) (fun d' hq => ⟨hq.2.2.1.mono fun x h => by
      rwa [hdst, hlen, hzone] at h, hq.2.2.2⟩) (fun q hq jj hj => ?_) fun st' hpc' hsp' hq hcf' hcs => ?_
  · have hq8 := hws q hq
    have e : (G m + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 jj).toNat = (G m).toNat + q.1 + jj := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    rintro (h | h)
    · rw [inRange_iff (by omega), de, e] at h
      omega
    · rw [inRange_iff (by omega), hz, e] at h
      omega
  · have hf1 : SameOutside st.data.dmem st'.data.dmem (fun x => InRange (vP m p i + BitVec.ofNat 64 (8 * k0)) (8 * n)
        x ∨ InRange (G m - BitVec.ofNat 64 40) 40 x) := hq.2.2.1.mono fun x h => by rwa [hdst, hlen, hzone] at h
    have hf : SameOutside st0.data.dmem st'.data.dmem (XW m p i k0 n) := (hf0.trans hf1).mono fun x hx => by
      rcases hx with hx | hx | hx
      · rw [inRange_iff (by omega_only [g2])] at hx
        exact .inl ((inRange_iff (by omega_only [hfN])).mpr (by omega_only [hx, g1]))
      · exact .inr hx
      · rw [inRange_iff (by omega_only [hz, g1, g2, wg]), hz] at hx
        exact .inl ((inRange_iff (by omega_only [hfN])).mpr (by omega_only [hx, g1, wg]))
    have hk1 : Kept st.data.dmem st'.data.dmem := hq.2.2.2.2.1
    have hsp1 : rspOf st'.data = G m + BitVec.ofNat 64 8 := by rw [hsp', hsp]
    have hF1 := hF.slotsW hpre hb hkn hf (hk0.trans hk1) hsp1
    refine cont st' hpc' hsp1 hcs hcf' hF1 hf fun q hq' => ?_
    have hbt := hq.1
    rw [hdst, hsrc, hlen] at hbt
    have hw := word_of_bytesOf hbt (ha.map.of_kept hcf.kept) (dM.of_kept hk1) (o := 8 * q) (by omega)
    rw [← add_ofNat_add, show 8 * k0 + 8 * q = 8 * (k0 + q) by omega] at hw
    rw [hw]
    have hfr : SameOutside m.dmem st.data.dmem (XT m (t + 1)) :=
      (hF.frame.trans hf0).mono fun x hx => hx.elim id (g_xt hpre)
    exact ha.word hpre hF.hi hfr (by omega)

end

end X86.Pilot.NC10RowCall

namespace X86.Pilot.NC10RowHead

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowWalks X86.Pilot.NC10RowCall

section
variable [AllocModel] [XHost]

/-- **The row's head** (116) to the padding or the trace row. -/
theorem s116W {k : Nat} (hp : Placed code k) {cv : Cv} {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m)
    {t j : Nat} {c p : BitVec 64} {i : Nat} {st : MachineState} (h : At116 k cv m t j c p i st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => (AtH k cv m t j c p i 283 st' ∧ nRows m ≤ rowOf t j i) ∨
      (AtH k cv m t j c p i 129 st' ∧ rowOf t j i < nRows m)) st := by
  have hF := fix116 h
  have hB := h.base
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  obtain ⟨sl1, sl2, sl3⟩ := sl_le hF.jlt
  have hil := h.ilt
  have hw0 := hb.wPos
  have wb := hpre.wBig
  have hk := h.cf.kept
  have heo : t + 1 ≤ eOf m := hB.hi
  have fm : Mapped st.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept hk
  have fn := (frame_ok hpre).2
  have hnR := hr.nR
  have a01 := g_apart hpre hnR.win
  have hwf : (E116 st.data m).WF := by env_with [⟨fm, fn⟩, ⟨hnR.map.of_kept hk, hnR.nw⟩] [g2, a01]
  have hw := h.cf.words
  have hL : ∀ o, o + 8 ≤ 392 →
      (Sym.load 0 o 8).eval (E116 st.data m) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl fm ho
  have hm : Match (E116 st.data m) S116 st.data := by
    match_with using [S116] [hB.rsp] [g2]
    · show (Sym.load 0 240 8).eval (E116 st.data m) = _
      rw [hL 240 (by decide), hw (240, cw m 8) (by simp [wsJ, wsS, wsT, wsE])]
      show _ = _ + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 1) rfl]
  have l1 : (E116 st.data m).load 1 0 8 = BitVec.ofNat 64 (nRows m) := by
    rw [load_eq (r := 1) rfl (hnR.map.of_kept hk) (by decide), hnR.word hpre heo hB.frame (by decide),
      BitVec.add_zero]
    show _ = BitVec.ofNat 64 (word m.dmem (cw m 8)).toNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have l248 : (E116 st.data m).load 0 248 8 = BitVec.ofNat 64 (4096 * t + 64 * j) :=
    (hL 248 (by decide)).trans (hw (248, BitVec.ofNat 64 (4096 * t + 64 * j)) (by simp [wsR]))
  have hRl : 4096 * t + 64 * j + i < 2 ^ 63 := by
    have := hr.chunk t ⟨hB.lo, hB.hi⟩
    have := hpre.big
    omega
  have hr9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 i := h.r9
  have hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (64 * widthOf m - widthOf m * i) := h.rcx
  have hrbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (widthOf m) := h.rbx
  have hwi : widthOf m * (i + 1) ≤ widthOf m * 64 := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at hwi
  have nR : nRows m < 2 ^ 64 := BitVec.isLt _
  ok_split w116_ok with a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 b5 b6 b7 b8
  walk_openWX hp w116 hwf (allWithin_box w116 w116_w (r := 0) (lo := 0) (hi := 384) rfl (by decide) (covG hpre)) h.pc
      hm [hrcx, hr9, l1, l248] [hwi, wb, hil, sl3, nR, sl1, hRl, hw0] as st1 hm1 hc1 hpc1
  all_goals
    have hf : SameOutside st.data.dmem st1.data.dmem (InRange (G m) 384) := by
      frame_only [hm1.sameOutside_within hwf b7] [g2]
    have hF1 := hF.slots hpre hb (k0 := 0) (n := 0) (by omega) (hf.mono fun x hx => .inl hx) (hm1.kept hwf)
      (by reg_fast [] [])
    have h1 := CallFrame.walk1 h.cf hm1 hwf b7 (r := 0) rfl rfl rfl
    have hcf : CallFrame m (G m) (wsW m t c p j i) st1.data := ⟨WordsAt.append h1.words fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · show word st1.data.dmem (G m + BitVec.ofNat 64 256) = _
        rw [hm1.word hwf (r := 0) (sz := 392) (by rw [b8]; rfl) rfl (by decide), b5]
        exact hrcx
      · show word st1.data.dmem (G m + BitVec.ofNat 64 264) = _
        rw [hm1.word hwf (r := 0) (sz := 392) (by rw [b8]; rfl) rfl (by decide), b6]
        exact hr9, h1.df, h1.kept⟩
    have h14 : reg st1.data .r14 = BitVec.ofNat 64 (widthOf m) := by
      show st1.data.regs.get64 .r14 = _
      rw [reg_of hm1 b3]
      have hcn : (SBool.cmp .ult .W64 (.reg .rcx) (.reg .rbx)).eval (E116 st.data m) = false := by
        show CmpOp.apply .ult .W64 (st.data.regs.get64 .rcx) (st.data.regs.get64 .rbx) = false
        rw [hrcx, hrbx, ult_nat (by omega) (by omega)]
        exact decide_eq_false (by omega)
      show (if (SBool.cmp .ult .W64 (.reg .rcx) (.reg .rbx)).eval (E116 st.data m) = true then
        st.data.regs.get64 .rcx else st.data.regs.get64 .rbx) = _
      rw [hcn]
      exact hrbx
    have h15 : reg st1.data .r15 = BitVec.ofNat 64 (rowOf t j i) := by
      show st1.data.regs.get64 .r15 = _
      rw [reg_of hm1 b4]
      show BinOp.apply .add .W64 ((E116 st.data m).load 0 248 8) (st.data.regs.get64 .r9) = _
      rw [l248, hr9, addN]
  · -- the padding
    have hR : nRows m ≤ 4096 * t + 64 * j + i := by leaf_only hc1 [hrcx, hr9, l1, l248] [hwi, wb, hil, sl3, nR, sl1,
        hRl, hw0]
    exact .done _ (.inl ⟨⟨hpc1, hF1, (kreg hm1 b0 (by simp)).trans h.r12, (kreg hm1 b0 (by simp)).trans h.r13, h14,
      h15, (kreg hm1 b0 (by simp)).trans h.rbx, (kreg hm1 b0 (by simp)).trans h.rdx, hcf⟩, hR⟩)
  · -- the trace row
    have hR : 4096 * t + 64 * j + i < nRows m := by leaf_only hc1 [hrcx, hr9, l1, l248] [hwi, wb, hil, sl3, nR, sl1,
        hRl, hw0]
    exact .done _ (.inr ⟨⟨hpc1, hF1, (kreg hm1 b0 (by simp)).trans h.r12, (kreg hm1 b0 (by simp)).trans h.r13, h14,
      h15, (kreg hm1 b0 (by simp)).trans h.rbx, (kreg hm1 b0 (by simp)).trans h.rdx, hcf⟩, hR⟩)

end

end X86.Pilot.NC10RowHead

namespace X86.Pilot.NC10RowTrace

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowWalks X86.Pilot.NC10RowCall X86.Pilot.NC10RowHead
open X86.Pilot.NC10RowTab X86.Pilot.NC10RowHeadWalks X86.Pilot.NC10RowLoopWalks
open X86.Pilot.NC10RowCnt X86.Pilot.NC10Stage2Kit

section
variable [AllocModel] [XHost]

/-- **The trace row's reads** (129) to 157. -/
theorem s129W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m)
    (hbt : BPt m) {t j : Nat} {c p : BitVec 64} {i : Nat} {st : MachineState} (h : AtH k rcv m t j c p i 129 st)
    (hR : rowOf t j i < nRows m) : Eventually (wstepX Alloc.Reg (Wt m)) (At157 k rcv m t j c p i) st := by
  have hF := h.fix
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have heo : t + 1 ≤ eOf m := hF.hi
  have hk := h.cf.kept
  have hw := h.cf.words
  have htab := hr.tab
  have hrl : rl m = tget rowLenT (tabOf m) := rfl
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := op_cs _ htab
  have hrows : rl m * (rowOf t j i + 1) ≤ rowsN m := Nat.le_trans (Nat.mul_le_mul_left _ hR) hr.rowsLen
  rw [Nat.mul_succ] at hrows
  have hrl2 : 2 ≤ rl m := by rw [hrl]; omega_only [o5]
  obtain ⟨hpc, hfp⟩ := hr.pcfp _ hR
  have nN : rowsN m < 2 ^ 64 := BitVec.isLt _
  have nG : gpowN m < 2 ^ 64 := BitVec.isLt _
  -- the objects and their parts
  have rT := hr.tabR
  have rS := hr.self.sub' (o := 0) (w := 32) (by omega) (by omega)
  rw [BitVec.add_zero] at rS
  have rE := hr.rowsER
  have r0 := hr.sw0.sub' (o := tabOf m) (w := 1) (by omega) (by omega)
  have r1 := hr.sw1.sub' (o := tabOf m) (w := 1) (by omega) (by omega)
  have r6 := hr.rows.sub' (o := 4 * (rl m * rowOf t j i)) (w := 8) (by omega) (by omega)
  have r7 := hr.gpow.sub' (o := 8 * pcOf m (rowOf t j i)) (w := 8) (by omega) (by omega)
  have e3 := part_nat hr.sw0.nw (o := tabOf m) (by omega)
  have e5 := part_nat hr.sw1.nw (o := tabOf m) (by omega)
  have e6 := part_nat hr.rows.nw (o := 4 * (rl m * rowOf t j i)) (by omega)
  have e7 := part_nat hr.gpow.nw (o := 8 * pcOf m (rowOf t j i)) (by omega)
  have q12 := hr.apart 1 2 (by decide) (by simp [objs])
  have q2c := hr.apart 2 12 (by decide) (by simp [objs])
  have q26 := hr.apart 2 6 (by decide) (by simp [objs])
  have q2d := hr.apart 2 13 (by decide) (by simp [objs])
  have q27 := hr.apart 2 7 (by decide) (by simp [objs])
  have q28 := hr.apart 2 8 (by decide) (by simp [objs])
  have q1c := hr.apart 1 12 (by decide) (by simp [objs])
  have q16 := hr.apart 1 6 (by decide) (by simp [objs])
  have q1d := hr.apart 1 13 (by decide) (by simp [objs])
  have q17 := hr.apart 1 7 (by decide) (by simp [objs])
  have q18 := hr.apart 1 8 (by decide) (by simp [objs])
  have q6c := hr.apart 6 12 (by decide) (by simp [objs])
  have qcd := hr.apart 12 13 (by decide) (by simp [objs])
  have q7c := hr.apart 7 12 (by decide) (by simp [objs])
  have q8c := hr.apart 8 12 (by decide) (by simp [objs])
  have q6d := hr.apart 6 13 (by decide) (by simp [objs])
  have q67 := hr.apart 6 7 (by decide) (by simp [objs])
  have q68 := hr.apart 6 8 (by decide) (by simp [objs])
  have q7d := hr.apart 7 13 (by decide) (by simp [objs])
  have q8d := hr.apart 8 13 (by decide) (by simp [objs])
  have q78 := hr.apart 7 8 (by decide) (by simp [objs])
  simp only [objs, List.getElem_cons_succ, List.getElem_cons_zero, Apart] at q12 q2c q26 q2d q27 q28 q1c q16
  simp only [objs, List.getElem_cons_succ, List.getElem_cons_zero, Apart] at q1d q17 q18 q6c qcd q7c q8c q6d
  simp only [objs, List.getElem_cons_succ, List.getElem_cons_zero, Apart] at q67 q68 q7d q8d q78
  have hwf : (E129 st.data m (rowOf t j i)).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨⟨(frame_ok hpre).1.of_kept hk, (frame_ok hpre).2⟩, ⟨rT.map.of_kept hk, rT.nw⟩,
        ⟨rS.map.of_kept hk, rS.nw⟩, ⟨r0.map.of_kept hk, r0.nw⟩, ⟨rE.map.of_kept hk, rE.nw⟩,
        ⟨r1.map.of_kept hk, r1.nw⟩, ⟨r6.map.of_kept hk, r6.nw⟩, ⟨r7.map.of_kept hk, r7.nw⟩, trivial⟩
    have p01 : Apart (G m) 392 (cw m 24) 1 := g_apart hpre rT.win
    have p02 : Apart (G m) 392 (cw m 16) 32 := g_apart hpre rS.win
    have p03 : Apart (G m) 392 (swA "" + BitVec.ofNat 64 (tabOf m)) 1 := g_apart hpre r0.win
    have p04 : Apart (G m) 392 (rowsE m) 24 := g_apart hpre rE.win
    have p05 : Apart (G m) 392 (swA ".803" + BitVec.ofNat 64 (tabOf m)) 1 := g_apart hpre r1.win
    have p06 : Apart (G m) 392 (rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i))) 8 := g_apart hpre r6.win
    have p07 : Apart (G m) 392 (gpowP m + BitVec.ofNat 64 (8 * pcOf m (rowOf t j i))) 8 := g_apart hpre r7.win
    have p12 : Apart (cw m 24) 1 (cw m 16) 32 := ap_num rfl rfl (by omega_only [q12])
    have p13 : Apart (cw m 24) 1 (swA "" + BitVec.ofNat 64 (tabOf m)) 1 := ap_num rfl e3 (by omega_only [q2c, htab])
    have p14 : Apart (cw m 24) 1 (rowsE m) 24 := ap_num rfl rfl (by omega_only [q26])
    have p15 : Apart (cw m 24) 1 (swA ".803" + BitVec.ofNat 64 (tabOf m)) 1 :=
      ap_num rfl e5 (by omega_only [q2d, htab])
    have p16 : Apart (cw m 24) 1 (rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i))) 8 :=
      ap_num rfl e6 (by omega_only [q27, hrows, hrl2])
    have p17 : Apart (cw m 24) 1 (gpowP m + BitVec.ofNat 64 (8 * pcOf m (rowOf t j i))) 8 :=
      ap_num rfl e7 (by omega_only [q28, hpc])
    have p23 : Apart (cw m 16) 32 (swA "" + BitVec.ofNat 64 (tabOf m)) 1 := ap_num rfl e3 (by omega_only [q1c, htab])
    have p24 : Apart (cw m 16) 32 (rowsE m) 24 := ap_num rfl rfl (by omega_only [q16])
    have p25 : Apart (cw m 16) 32 (swA ".803" + BitVec.ofNat 64 (tabOf m)) 1 :=
      ap_num rfl e5 (by omega_only [q1d, htab])
    have p26 : Apart (cw m 16) 32 (rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i))) 8 :=
      ap_num rfl e6 (by omega_only [q17, hrows, hrl2])
    have p27 : Apart (cw m 16) 32 (gpowP m + BitVec.ofNat 64 (8 * pcOf m (rowOf t j i))) 8 :=
      ap_num rfl e7 (by omega_only [q18, hpc])
    have p34 : Apart (swA "" + BitVec.ofNat 64 (tabOf m)) 1 (rowsE m) 24 := ap_num e3 rfl (by omega_only [q6c, htab])
    have p35 : Apart (swA "" + BitVec.ofNat 64 (tabOf m)) 1 (swA ".803" + BitVec.ofNat 64 (tabOf m)) 1 :=
      ap_num e3 e5 (by omega_only [qcd, htab])
    have p36 : Apart (swA "" + BitVec.ofNat 64 (tabOf m)) 1 (rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i)))
      8 := ap_num e3 e6 (by omega_only [q7c, htab, hrows, hrl2])
    have p37 : Apart (swA "" + BitVec.ofNat 64 (tabOf m)) 1 (gpowP m + BitVec.ofNat 64 (8 * pcOf m (rowOf t j i)))
      8 := ap_num e3 e7 (by omega_only [q8c, htab, hpc])
    have p45 : Apart (rowsE m) 24 (swA ".803" + BitVec.ofNat 64 (tabOf m)) 1 := ap_num rfl e5 (by omega_only [q6d,
        htab])
    have p46 : Apart (rowsE m) 24 (rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i))) 8 :=
      ap_num rfl e6 (by omega_only [q67, hrows, hrl2])
    have p47 : Apart (rowsE m) 24 (gpowP m + BitVec.ofNat 64 (8 * pcOf m (rowOf t j i))) 8 :=
      ap_num rfl e7 (by omega_only [q68, hpc])
    have p56 : Apart (swA ".803" + BitVec.ofNat 64 (tabOf m)) 1
      (rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i))) 8 := ap_num e5 e6 (by omega_only [q7d, htab, hrows, hrl2])
    have p57 : Apart (swA ".803" + BitVec.ofNat 64 (tabOf m)) 1
      (gpowP m + BitVec.ofNat 64 (8 * pcOf m (rowOf t j i))) 8 := ap_num e5 e7 (by omega_only [q8d, htab, hpc])
    have p67 : Apart (rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i))) 8
      (gpowP m + BitVec.ofNat 64 (8 * pcOf m (rowOf t j i))) 8 := ap_num e6 e7 (by omega_only [q78, hrows, hrl2, hpc])
    simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ⟨⟨p01, p02, p03, p04, p05, p06, p07⟩, ⟨p12, p13, p14, p15, p16, p17⟩, ⟨p23, p24, p25, p26, p27⟩,
      ⟨p34, p35, p36, p37⟩, ⟨p45, p46, p47⟩, ⟨p56, p57⟩, p67⟩
  have fm : Mapped st.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept hk
  have lT : (E129 st.data m (rowOf t j i)).load 1 0 1 = BitVec.ofNat 64 (tabOf m) := by
    rw [load_eqN (r := 1) rfl (rT.map.of_kept hk) (by decide), rT.wordN hpre heo hF.frame (by decide),
      BitVec.add_zero]
    exact wN _ _ _
  have zT : UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 (tabOf m)) = BitVec.ofNat 64 (tabOf m) :=
    zext8 _ (by omega)
  have hb6 : tabOf m < rowLenB.length := htab
  have zR : UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 (rl m)) = BitVec.ofNat 64 (rl m) := zext8 _ (by omega)
  have l3 : (E129 st.data m (rowOf t j i)).load 3 0 1 = BitVec.ofNat 64 (rl m) := by
    rw [load_eqN (r := 3) rfl (r0.map.of_kept hk) (by decide), r0.wordN hpre heo hF.frame (by decide),
      BitVec.add_zero, tbyte hbt.sw0 hb6, rowLenB_eq _ hb6]
    rfl
  have l5 : (E129 st.data m (rowOf t j i)).load 5 0 1 = BitVec.ofNat 64 (rl m) := by
    rw [load_eqN (r := 5) rfl (r1.map.of_kept hk) (by decide), r1.wordN hpre heo hF.frame (by decide),
      BitVec.add_zero, tbyte hbt.sw1 hb6, rowLenB_eq _ hb6]
    rfl
  have l20 : (E129 st.data m (rowOf t j i)).load 2 0 8 = fw m 0 := by
    rw [load_eq (r := 2) rfl (rS.map.of_kept hk) (by decide), rS.word hpre heo hF.frame (by decide)]
    rfl
  have l216 : (E129 st.data m (rowOf t j i)).load 2 16 8 = gpowP m := by
    rw [load_eq (r := 2) rfl (rS.map.of_kept hk) (by decide), rS.word hpre heo hF.frame (by decide)]
    rfl
  have l224 : (E129 st.data m (rowOf t j i)).load 2 24 8 = BitVec.ofNat 64 (gpowN m) := by
    rw [load_eq (r := 2) rfl (rS.map.of_kept hk) (by decide), rS.word hpre heo hF.frame (by decide)]
    exact wN _ _ _
  have l48 : (E129 st.data m (rowOf t j i)).load 4 8 8 = rowsP m := by
    rw [load_eq (r := 4) rfl (rE.map.of_kept hk) (by decide), rE.word hpre heo hF.frame (by decide)]
    rfl
  have l416 : (E129 st.data m (rowOf t j i)).load 4 16 8 = BitVec.ofNat 64 (rowsN m) := by
    rw [load_eq (r := 4) rfl (rE.map.of_kept hk) (by decide), rE.word hpre heo hF.frame (by decide)]
    exact wN _ _ _
  have l60 : (E129 st.data m (rowOf t j i)).load 6 0 4 = BitVec.ofNat 64 (pcOf m (rowOf t j i)) := by
    rw [load_eqN (r := 6) rfl (r6.map.of_kept hk) (by decide), r6.wordN hpre heo hF.frame (by decide),
      BitVec.add_zero]
    show _ = BitVec.ofNat 64 (wordN m.dmem (rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i + 0))) 4).toNat
    rw [Nat.add_zero]
    exact wN _ _ _
  have l64 : (E129 st.data m (rowOf t j i)).load 6 4 4 = BitVec.ofNat 64 (fpOf m (rowOf t j i)) := by
    rw [load_eqN (r := 6) rfl (r6.map.of_kept hk) (by decide), r6.wordN hpre heo hF.frame (by decide),
      ← add_ofNat_add]
    show _ = BitVec.ofNat 64 (wordN m.dmem (rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i + 1))) 4).toNat
    rw [show 4 * (rl m * rowOf t j i + 1) = 4 * (rl m * rowOf t j i) + 4 by omega]
    exact wN _ _ _
  have l70 : (E129 st.data m (rowOf t j i)).load 7 0 8 = g m (pcOf m (rowOf t j i)) := by
    rw [load_eq (r := 7) rfl (r7.map.of_kept hk) (by decide), r7.word hpre heo hF.frame (by decide),
      BitVec.add_zero]
    rfl
  have hr15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (rowOf t j i) := h.r15
  have hm : Match (E129 st.data m (rowOf t j i)) S129 st.data := by
    match_with using [S129] [hF.rsp] [g2]
    · show (E129 st.data m (rowOf t j i)).load 0 208 8 = _
      rw [load_eq (r := 0) rfl fm (by decide), hw (208, cw m 24) (by simp [wsW, wsJ, wsS, wsT, wsE])]
      show _ = _ + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 1) rfl]
    · show (E129 st.data m (rowOf t j i)).load 0 8 8 = _
      rw [load_eq (r := 0) rfl fm (by decide), hw (8, cw m 16) (by simp [wsW, wsJ, wsS, wsT, wsE])]
      show _ = _ + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 2) rfl]
    · show BinOp.apply .add .W64 (UnOp.apply (.zext .W8) .W32 ((E129 st.data m (rowOf t j i)).load 1 0 1))
        (Labels.label (swL "")).toBitVec = _ + BitVec.ofInt 64 0
      rw [lT, zT, BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 3) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · show BinOp.apply .add .W64 ((E129 st.data m (rowOf t j i)).load 2 0 8) (BinOp.apply .mul .W64
        (BinOp.apply .add .W64 (UnOp.apply (.zext .W8) .W32 ((E129 st.data m (rowOf t j i)).load 1 0 1))
          (BinOp.apply .mul .W64 (UnOp.apply (.zext .W8) .W32 ((E129 st.data m (rowOf t j i)).load 1 0 1))
            (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _ + BitVec.ofInt 64 0
      rw [l20, lT, zT, mulN, addN, mulN, BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 4) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      show _ = fw m 0 + BitVec.ofNat 64 (24 * tabOf m)
      congr 2
      omega
    · show BinOp.apply .add .W64 (UnOp.apply (.zext .W8) .W32 ((E129 st.data m (rowOf t j i)).load 1 0 1))
        (Labels.label (swL ".803")).toBitVec = _ + BitVec.ofInt 64 0
      rw [lT, zT, BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 5) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · show BinOp.apply .add .W64 ((E129 st.data m (rowOf t j i)).load 4 8 8) (BinOp.apply .mul .W64
        (BinOp.apply .mul .W64 (st.data.regs.get64 .r15) (UnOp.apply (.zext .W8) .W32
          ((E129 st.data m (rowOf t j i)).load 3 0 1))) (BitVec.ofNat 64 4)) = _ + BitVec.ofInt 64 0
      rw [l48, hr15, l3, zR, mulN, mulN, BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 6) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      congr 2
      rw [Nat.mul_comm, Nat.mul_comm (rowOf t j i)]
    · show BinOp.apply .add .W64 ((E129 st.data m (rowOf t j i)).load 2 16 8) (BinOp.apply .mul .W64
        ((E129 st.data m (rowOf t j i)).load 6 0 4) (BitVec.ofNat 64 8)) = _ + BitVec.ofInt 64 0
      rw [l216, l60, mulN, BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 7) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [Nat.mul_comm]
  have hRr : rowOf t j i * rl m + rl m ≤ rowsN m := by rw [Nat.mul_comm]; exact hrows
  have hrl6 : rl m < 64 := by rw [hrl]; exact o7
  ok_split w129_ok with a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  walk_openWX hp w129 hwf (allWithin_box w129 w129_w (r := 0) (lo := 0) (hi := 384) rfl (by decide) (covG hpre)) h.pc
      hm [hr15, l416, l3, zR, l5, l224, l60, l64] [hRr, nN, nG, hpc, hfp, hrl6]
    as st1 hm1 hc1 hpc1
  have hf : SameOutside st.data.dmem st1.data.dmem (InRange (G m) 384) := by
    frame_only [hm1.sameOutside_within hwf a12] [g2]
  have hF1 := hF.slots hpre hb (k0 := 0) (n := 0) (by omega) (hf.mono fun x hx => .inl hx) (hm1.kept hwf)
    (by reg_fast [] [])
  have h1 := CallFrame.walk1 h.cf hm1 hwf a12 (r := 0) rfl rfl rfl
  refine .done _ ⟨hpc1, hF1, hR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (kreg hm1 a0 (by simp)).trans h.r12,
    (kreg hm1 a0 (by simp)).trans h.r13, (kreg hm1 a0 (by simp)).trans h.r14, (kreg hm1 a0 (by simp)).trans h.r15,
    ⟨WordsAt.append h1.words fun x hx => ?_, h1.df, h1.kept⟩⟩
  · show st1.data.regs.get64 .rax = _
    rw [reg_of hm1 a1]
    exact l64
  · show st1.data.regs.get64 .rcx = _
    rw [reg_of hm1 a2]
    show UnOp.apply (.zext .W8) .W32 ((E129 st.data m (rowOf t j i)).load 1 0 1) = _
    rw [lT, zT]
  · show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 a4]
    exact l60
  · show st1.data.regs.get64 .rsi = _
    rw [reg_of hm1 a3]
    show UnOp.apply (.zext .W8) .W32 ((E129 st.data m (rowOf t j i)).load 3 0 1) = _
    rw [l3, zR]
  · show st1.data.regs.get64 .rbp = _
    rw [reg_of hm1 a5]
    show UnOp.apply (.zext .W8) .W32 ((E129 st.data m (rowOf t j i)).load 5 0 1) = _
    rw [l5, zR]
  · show st1.data.regs.get64 .r8 = _
    rw [reg_of hm1 a7]
    exact l224
  · show st1.data.regs.get64 .r9 = _
    rw [reg_of hm1 a8]
    exact l216
  · show st1.data.regs.get64 .r10 = _
    rw [reg_of hm1 a9]
    exact l70
  · show st1.data.regs.get64 .r11 = _
    rw [reg_of hm1 a10]
    exact l48
  · simp only [List.mem_singleton] at hx
    subst hx
    show word st1.data.dmem (G m + BitVec.ofNat 64 40) = _
    rw [hm1.word hwf (r := 0) (sz := 392) (by rw [a13]; rfl) rfl (by decide), a11]
    exact h.r12

/-- **The first two slots** (157), `g(pc)` and `g(fp)`, to the operands loop. -/
theorem s157W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m)
    (hbt : BPt m) {t j : Nat} {c p : BitVec 64} {i : Nat} {st : MachineState} (h : At157 k rcv m t j c p i st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (At170 k rcv m t j c p i 0) st := by
  have hF := h.fix
  have hR := h.lt
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have heo : t + 1 ≤ eOf m := hF.hi
  have hk := h.cf.kept
  have hw := h.cf.words
  have htab := hr.tab
  have hW := hr.width
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := op_cs _ htab
  have hwop : tget opEndT (tabOf m) ≤ widthOf m := by omega
  obtain ⟨-, hfp⟩ := hr.pcfp _ hR
  have hi : i < 64 := by have := hF.ilt; have := sl_le hF.jlt; omega
  have hS := hF.stg
  have hc := stg_c hS hb.wPos
  have wg := win_ge
  obtain ⟨de, dle, dN, dM⟩ := slots_nat hS hc hi (k0 := 0) (n := 2) hb.wPos (by omega)
  have de' : (vP m p i).toNat = p.toNat + 8 * (widthOf m * i) := by
    have := de
    simp only [Nat.mul_zero, BitVec.add_zero, Nat.add_zero] at this
    exact this
  have dM' : Mapped st.data.dmem (vP m p i) 16 := by
    have := dM
    simp only [Nat.mul_zero, BitVec.add_zero] at this
    exact this
  have r1 := hr.gpow.sub' (o := 8 * fpOf m (rowOf t j i)) (w := 8) (by omega) (by omega)
  have r3 := hr.sw2.sub' (o := tabOf m) (w := 1) (by omega) (by omega)
  have rS := hr.self
  have e1 := part_nat hr.gpow.nw (o := 8 * fpOf m (rowOf t j i)) (by omega)
  have e3 := part_nat hr.sw2.nw (o := tabOf m) (by omega)
  have s0 := stg_apart hS hc hpre.fMap (by omega)
  have s1 := stg_apart hS hc hr.gpow.map (by omega)
  have s3 := stg_apart hS hc hr.sw2.map (by omega)
  have s4 := stg_apart hS hc hr.self.map (by omega)
  have q8e := hr.apart 8 14 (by decide) (by simp [objs])
  have q18 := hr.apart 1 8 (by decide) (by simp [objs])
  have q1e := hr.apart 1 14 (by decide) (by simp [objs])
  simp only [objs, List.getElem_cons_succ, List.getElem_cons_zero, Apart] at q8e q18 q1e
  unfold Apart at s0 s1 s3 s4
  have hwf : (E157 st.data m p i (rowOf t j i)).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨⟨(frame_ok hpre).1.of_kept hk, (frame_ok hpre).2⟩, ⟨r1.map.of_kept hk, r1.nw⟩,
        ⟨dM', by unfold NoWrap; omega⟩, ⟨r3.map.of_kept hk, r3.nw⟩, ⟨rS.map.of_kept hk, rS.nw⟩, trivial⟩
    have p01 : Apart (G m) 392 (gpowP m + BitVec.ofNat 64 (8 * fpOf m (rowOf t j i))) 8 := g_apart hpre r1.win
    have p02 : Apart (G m) 392 (vP m p i) 16 := ap_num rfl de' (by omega_only [s0, g1, dle, wg])
    have p03 : Apart (G m) 392 (swA ".804" + BitVec.ofNat 64 (tabOf m)) 1 := g_apart hpre r3.win
    have p04 : Apart (G m) 392 (cw m 16) 40 := g_apart hpre rS.win
    have p12 : Apart (gpowP m + BitVec.ofNat 64 (8 * fpOf m (rowOf t j i))) 8 (vP m p i) 16 :=
      ap_num e1 de' (by omega_only [s1, dle, hfp])
    have p13 : Apart (gpowP m + BitVec.ofNat 64 (8 * fpOf m (rowOf t j i))) 8
      (swA ".804" + BitVec.ofNat 64 (tabOf m)) 1 := ap_num e1 e3 (by omega_only [q8e, hfp, htab])
    have p14 : Apart (gpowP m + BitVec.ofNat 64 (8 * fpOf m (rowOf t j i))) 8 (cw m 16) 40 :=
      ap_num e1 rfl (by omega_only [q18, hfp])
    have p23 : Apart (vP m p i) 16 (swA ".804" + BitVec.ofNat 64 (tabOf m)) 1 :=
      ap_num de' e3 (by omega_only [s3, dle, htab])
    have p24 : Apart (vP m p i) 16 (cw m 16) 40 := ap_num de' rfl (by omega_only [s4, dle])
    have p34 : Apart (swA ".804" + BitVec.ofNat 64 (tabOf m)) 1 (cw m 16) 40 :=
      ap_num e3 rfl (by omega_only [q1e, htab])
    simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ⟨⟨p01, p02, p03, p04⟩, ⟨p12, p13, p14⟩, ⟨p23, p24⟩, p34⟩
  have fm : Mapped st.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept hk
  have hb6 : tabOf m < opEndB.length := htab
  have zO : UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 (tget opEndT (tabOf m))) =
      BitVec.ofNat 64 (tget opEndT (tabOf m)) := zext8 _ (by omega)
  have m1 : (E157 st.data m p i (rowOf t j i)).load 1 0 8 = g m (fpOf m (rowOf t j i)) := by
    rw [load_eq (r := 1) rfl (r1.map.of_kept hk) (by decide), r1.word hpre heo hF.frame (by decide),
      BitVec.add_zero]
    rfl
  have m3 : (E157 st.data m p i (rowOf t j i)).load 3 0 1 = BitVec.ofNat 64 (tget opEndT (tabOf m)) := by
    rw [load_eqN (r := 3) rfl (r3.map.of_kept hk) (by decide), r3.wordN hpre heo hF.frame (by decide),
      BitVec.add_zero, tbyte hbt.sw2 hb6, opEndB_eq _ hb6]
  have m432 : (E157 st.data m p i (rowOf t j i)).load 4 32 8 = fw m 32 := by
    rw [load_eq (r := 4) rfl (rS.map.of_kept hk) (by decide), rS.word hpre heo hF.frame (by decide)]
    rfl
  have hr9 : st.data.regs.get64 .r9 = gpowP m := h.r9
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 (fpOf m (rowOf t j i)) := h.rax
  have hr13 : st.data.regs.get64 .r13 = vP m p i := h.r13
  have hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (tabOf m) := h.rcx
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (widthOf m) := h.r14
  have hm : Match (E157 st.data m p i (rowOf t j i)) S157 st.data := by
    match_with using [S157] [hF.rsp] [g2]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r9)
        (BinOp.apply .mul .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 8)) = _ + BitVec.ofInt 64 0
      rw [hr9, hrax, mulN, BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 1) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [Nat.mul_comm]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (Labels.label (swL ".804")).toBitVec =
        _ + BitVec.ofInt 64 0
      rw [hrcx, BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 3) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · show (E157 st.data m p i (rowOf t j i)).load 0 8 8 = _
      rw [load_eq (r := 0) rfl fm (by decide), hw (8, cw m 16) (by simp [wsW, wsJ, wsS, wsT, wsE])]
      show _ = _ + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 4) rfl]
  have nW : widthOf m < 2 ^ 64 := by have := hpre.wBig; omega
  ok_split w157_ok with b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  walk_openWX hp w157 hwf (cov2 w157 w157_w (b1 := vP m p i) rfl rfl (covG hpre)
      (covStg hS hc (by rw [de']; omega_only []) (by rw [de']; omega_only [dle]))) h.pc hm [hr14, m3, zO] [hwop, o1,
          nW] as st1 hm1 hc1 hpc1
  have hf : SameOutside st.data.dmem st1.data.dmem (XS m p i 0 2) := by
    have dE1 : (p + BitVec.ofNat 64 (8 * (widthOf m * i))).toNat = p.toNat + 8 * (widthOf m * i) := de'
    have dE2 : (p + BitVec.ofNat 64 (8 * (widthOf m * i) + 8 * 0)).toNat = p.toNat + 8 * (widthOf m * i) := by
      rw [Nat.mul_zero, Nat.add_zero]
      exact de'
    frame_only [hm1.sameOutside_within hwf b8] [de, de', dE1, dE2, dle, dN, g2] using [XS, exists_eq', true_and]
  have hF1 := hF.slots hpre hb (k0 := 0) (n := 2) (by omega) hf (hm1.kept hwf) (by reg_fast [] [])
  have a20 : Apart (vP m p i) 16 (G m) 392 := ap_num de' rfl (by omega_only [s0, g1, dle, wg])
  have h1 := CallFrame.walkA h.cf hm1 hwf b8 (r := 0) rfl rfl (by simp only [AllOf]; exact ⟨.inl trivial, .inr a20,
      trivial⟩)
  have h232 : WordsAt st1.data.dmem (G m) [(232, BitVec.ofNat 64 (rowOf t j i))] := fun x hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    show word st1.data.dmem (G m + BitVec.ofNat 64 232) = _
    rw [hm1.word hwf (r := 0) (sz := 392) (by rw [b9]; rfl) rfl (by decide), b5]
    exact h.r15
  have hws := WordsAt.append h1.words h232
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hws
  refine .done _ ⟨hpc1, hF1, hR, by omega, ?_, ?_, ?_, (kreg hm1 b0 (by simp)).trans h.rdi,
    (kreg hm1 b0 (by simp)).trans h.rax, (kreg hm1 b0 (by simp)).trans h.rcx, (kreg hm1 b0 (by simp)).trans h.rsi,
    (kreg hm1 b0 (by simp)).trans h.rbp, (kreg hm1 b0 (by simp)).trans h.r8, (kreg hm1 b0 (by simp)).trans h.r9,
    (kreg hm1 b0 (by simp)).trans h.r11, (kreg hm1 b0 (by simp)).trans h.r13, (kreg hm1 b0 (by simp)).trans h.r14,
    ⟨hws, h1.df, h1.kept⟩, fun q hq hq2 => ?_⟩
  · show st1.data.regs.get64 .rdx = _
    rw [reg_of hm1 b1]
    rfl
  · show st1.data.regs.get64 .r15 = _
    rw [reg_of hm1 b4]
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (UnOp.apply (.zext .W8) .W32
      ((E157 st.data m p i (rowOf t j i)).load 3 0 1)) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 18446744073709551600) = _
    rw [m3, zO, mulN, addN]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  · show st1.data.regs.get64 .r10 = _
    rw [reg_of hm1 b3]
    exact m432
  · rw [rcv_row hR, slot_op _ htab q (by omega)]
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · show word st1.data.dmem (vP m p i + BitVec.ofNat 64 0) = g m (pcOf m (rowOf t j i))
      rw [hm1.word hwf (r := 2) (sz := 16) (by rw [b9]; rfl) rfl (by decide), b6]
      exact h.r10
    · show word st1.data.dmem (vP m p i + BitVec.ofNat 64 8) = g m (fpOf m (rowOf t j i))
      rw [hm1.word hwf (r := 2) (sz := 16) (by rw [b9]; rfl) rfl (by decide), b7]
      exact m1

end

end X86.Pilot.NC10RowTrace

namespace X86.Pilot.NC10RowOp

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowCall X86.Pilot.NC10RowHead X86.Pilot.NC10RowTab
open X86.Pilot.NC10RowLoopWalks X86.Pilot.NC10RowCnt X86.Pilot.NC10Stage2Kit X86.Pilot.NC10RowTrace
open X86.Pilot.NC10RowOpKit

section
variable [AllocModel] [XHost]

/-- **One operand** (170) to the next or the counts loop. -/
theorem s170W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m)
    (hbt : BPt m) {t j : Nat} {c p : BitVec 64} {i n : Nat} {st : MachineState} (h : At170 k rcv m t j c p i n st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => At170 k rcv m t j c p i (n + 1) st' ∨ At208 k rcv m t j c p i 0
        st') st := by
  have hF := h.fix
  have hR := h.lt
  have hn := h.nlt
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have heo : t + 1 ≤ eOf m := hF.hi
  have hk := h.cf.kept
  have hw := h.cf.words
  have htab := hr.tab
  have hW := hr.width
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := op_cs _ htab
  obtain ⟨w2, w3⟩ := op2 _ htab
  have hi : i < 64 := by have := hF.ilt; have := sl_le hF.jlt; omega
  have hS := hF.stg
  have hc := stg_c hS hb.wPos
  have wg := win_ge
  have hK := hr.opnd _ hR n (by omega)
  have nK : (pw m 120).toNat < 2 ^ 64 := BitVec.isLt _
  have nL : plen m < 2 ^ 64 := BitVec.isLt _
  obtain ⟨de, dle, dN, dM⟩ := slots_nat hS hc hi (k0 := 2 + n) (n := 3) (by omega) (by omega)
  have rP := hr.prog
  have rK := hr.stk.sub' (o := 8 * ((4 + n) * plen m + pcOf m (rowOf t j i))) (w := 8) (by omega) (by omega)
  have r4 := hr.sw3.sub' (o := tabOf m) (w := 1) (by omega) (by omega)
  have r5 := hr.sw4.sub' (o := tabOf m) (w := 1) (by omega) (by omega)
  have eK := part_nat hr.stk.nw (o := 8 * ((4 + n) * plen m + pcOf m (rowOf t j i))) (by omega)
  have e4 := part_nat hr.sw3.nw (o := tabOf m) (by omega)
  have e5 := part_nat hr.sw4.nw (o := tabOf m) (by omega)
  have s0 := stg_apart hS hc hpre.fMap (by omega)
  have s1 := stg_apart hS hc hr.prog.map (by omega)
  have s2 := stg_apart hS hc hr.stk.map (by omega)
  have s4 := stg_apart hS hc hr.sw3.map (by omega)
  have s5 := stg_apart hS hc hr.sw4.map (by omega)
  have qab := hr.apart 10 11 (by decide) (by simp [objs])
  have qaf := hr.apart 10 15 (by decide) (by simp [objs])
  have qag := hr.apart 10 16 (by decide) (by simp [objs])
  have qbf := hr.apart 11 15 (by decide) (by simp [objs])
  have qbg := hr.apart 11 16 (by decide) (by simp [objs])
  have qfg := hr.apart 15 16 (by decide) (by simp [objs])
  simp only [objs, List.getElem_cons_succ, List.getElem_cons_zero, Apart] at qab qaf qag qbf qbg qfg
  unfold Apart at s0 s1 s2 s4 s5
  have hwf := wf170 hpre hb hr h
  have fm : Mapped st.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept hk
  have hbE : tabOf m < cntEndB.length := htab
  have hbS : tabOf m < cntStartB.length := htab
  have l116 : (E170 st.data m p i (rowOf t j i) n).load 1 16 8 = BitVec.ofNat 64 (plen m) := by
    rw [load_eq (r := 1) rfl (rP.map.of_kept hk) (by decide), rP.word hpre heo hF.frame (by decide)]
    exact wN _ _ _
  have l1112 : (E170 st.data m p i (rowOf t j i) n).load 1 112 8 = pw m 112 := by
    rw [load_eq (r := 1) rfl (rP.map.of_kept hk) (by decide), rP.word hpre heo hF.frame (by decide)]
    rfl
  have l1120 : (E170 st.data m p i (rowOf t j i) n).load 1 120 8 = BitVec.ofNat 64 (pw m 120).toNat := by
    rw [load_eq (r := 1) rfl (rP.map.of_kept hk) (by decide), rP.word hpre heo hF.frame (by decide)]
    exact wN _ _ _
  have l20 : (E170 st.data m p i (rowOf t j i) n).load 2 0 8 = opnd m (rowOf t j i) n := by
    rw [load_eq (r := 2) rfl (rK.map.of_kept hk) (by decide), rK.word hpre heo hF.frame (by decide),
      BitVec.add_zero]
    rfl
  have l4 : (E170 st.data m p i (rowOf t j i) n).load 4 0 1 = BitVec.ofNat 64 (tget cntEndT (tabOf m)) := by
    rw [load_eqN (r := 4) rfl (r4.map.of_kept hk) (by decide), r4.wordN hpre heo hF.frame (by decide),
      BitVec.add_zero, tbyte hbt.sw3 hbE, cntEndB_eq _ hbE]
  have l5 : (E170 st.data m p i (rowOf t j i) n).load 5 0 1 = BitVec.ofNat 64 (tget cntStartT (tabOf m)) := by
    rw [load_eqN (r := 5) rfl (r5.map.of_kept hk) (by decide), r5.wordN hpre heo hF.frame (by decide),
      BitVec.add_zero, tbyte hbt.sw4 hbS, cntStartB_eq _ hbS]
  have hr10 : st.data.regs.get64 .r10 = fw m 32 := h.r10
  have hrdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 (pcOf m (rowOf t j i)) := h.rdi
  have hrdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (4 + n) := h.rdx
  have hr13 : st.data.regs.get64 .r13 = vP m p i := h.r13
  have hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (tabOf m) := h.rcx
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (tget widthT (tabOf m)) := h.r14.trans (by rw [hW])
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (tget rowLenT (tabOf m)) := h.rbp
  have hr15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (8 * (tget opEndT (tabOf m) - 2 - n)) := h.r15
  have hm := m170 hpre hb hr hbt h
  have ecx : (E170 st.data m p i (rowOf t j i) n).regs .rcx = BitVec.ofNat 64 (tabOf m) :=
    (Env.ofMachine_regs _ _ _ _ _).trans hrcx
  have e14 : (E170 st.data m p i (rowOf t j i) n).regs .r14 = BitVec.ofNat 64 (tget widthT (tabOf m)) :=
    (Env.ofMachine_regs _ _ _ _ _).trans hr14
  have c2 := chk2_eval (E170 st.data m p i (rowOf t j i) n) htab ecx l4 e14
  have c3 := chk3_eval (E170 st.data m p i (rowOf t j i) n) htab ecx l4 l5
  have hK' : pcOf m (rowOf t j i) + plen m * (4 + n) < (pw m 120).toNat := by
    rw [Nat.mul_comm, Nat.add_comm]
    exact hK
  have hrl : tget rowLenT (tabOf m) < 64 := o7
  have hop : tget opEndT (tabOf m) < 128 := by omega_only [o2, o4, o6]
  have n15 := addNeg8 (x := 8 * (tget opEndT (tabOf m) - 2 - n)) (by omega_only [hn])
  have n4 : BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 (tget rowLenT (tabOf m))) (BitVec.ofNat 64 4))
      (BitVec.ofNat 64 18446744073709551608) = BitVec.ofNat 64 (tget rowLenT (tabOf m) * 4 - 8) := by
    rw [mulN]
    exact addNeg8' (by omega_only [w3])
  ok_split w170_ok with a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 b5 b6 b7 b8 c0 c1 c2' c3' c4 c5 c6 c7 c8 d0 d1 d2 d3 d4 d5 d6 d7
    d8 e0 e1 e2 e3 e4 e5 e6 e7 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  have l104 : (E170 st.data m p i (rowOf t j i) n).load 0 104 8 = BitVec.ofNat 64 (4 * rowOf t j i) := by
    rw [load_eq (r := 0) rfl fm (by decide)]
    exact hw (104, BitVec.ofNat 64 (4 * (4096 * t + 64 * j + i))) (by simp [wsP, wsW, wsI])
  have hr11 : st.data.regs.get64 .r11 = rowsP m := h.r11
  have hrsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (rl m) := h.rsi
  have a30 : Apart (vP m p i + BitVec.ofNat 64 (8 * (2 + n))) 8 (G m) 392 :=
    ap_num de rfl (by omega_only [s0, g1, dle, wg])
  have dE : (p + BitVec.ofNat 64 (8 * (widthOf m * i) + 8 * (2 + n))).toNat =
      p.toNat + (8 * (widthOf m * i) + 8 * (2 + n)) := by
    rw [add_ofNat_add, ← Nat.mul_add]
    exact de
  refine walk_thenWX hp w170 hwf ?_
    (cov2 w170 w170_w (b1 := vP m p i + BitVec.ofNat 64 (8 * (2 + n))) rfl rfl (covG hpre)
      (covStg hS hc (by rw [de]; omega_only []) (by rw [de]; omega_only [dle]))) h.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, and_true]
  simp only [AllOf, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro st1 hl
    have hm1 := hl.1
    have hc1 := hl.2.1
    have hpc1 := hl.2.2
    clear hl
    dsimp -failIfUnchanged only at hm1 hc1 hpc1
  · exfalso
    leaf_only hc1 [hrdi, l116, hrdx, l1120, hr15, n15, hrbp, n4, ↓c2, ↓c3, Bool.false_eq_true, false_and,
        and_false] [hK', nK, nL, hrl, w3, hn, hop]
  · -- the next operand
    have hf : SameOutside st.data.dmem st1.data.dmem (XS m p i (2 + n) 1) := by
      frame_only [hm1.sameOutside_within hwf (by first | exact b7 | exact f8)] [de, dE, dle, dN, g2]
        using [XS, exists_eq', true_and]
    have hF1 := hF.slots hpre hb (k0 := 2 + n) (n := 1) (by omega_only [hn, w2,
        hW]) hf (hm1.kept hwf) (by reg_fast [] [])
    have hcf : CallFrame m (G m) (wsP m t c p j i) st1.data := CallFrame.walkA h.cf hm1 hwf
      (by first | exact b7 | exact f8) (r := 0) rfl rfl (by simp only [AllOf]; exact ⟨.inr a30, trivial⟩)
    have hnew : word st1.data.dmem (vP m p i + BitVec.ofNat 64 (8 * (2 + n))) = rcv m (rowOf t j i) (2 + n) := by
      have e := hm1.word hwf (r := 3) (sz := 24) (by first | (rw [b8]; rfl) | (rw [f9]; rfl)) rfl (o := 0)
        (by decide)
      rw [BitVec.add_zero] at e
      rw [e]
      first | rw [b6] | rw [f7]
      show (E170 st.data m p i (rowOf t j i) n).load 2 0 8 = _
      rw [l20, rcv_row hR, slot_op _ htab (2 + n) (by omega_only [hn, o2])]
      simp only [show ¬(2 + n = 0) by omega_only [], show ¬(2 + n = 1) by omega_only [], ↓reduceIte,
          Nat.add_sub_cancel_left]
      rfl
    have hvals : ∀ D : Nat → Prop, (∀ k, D k → k < 2 + (n + 1)) →
        SlotsW rcv m (rowOf t j i) (vP m p i) D st1.data.dmem := fun D hD k hkw hk' => by
      by_cases hq : k = 2 + n
      · subst hq
        exact hnew
      · exact SlotsW.keep hpre hF hb (k0 := 2 + n) (n := 1) (by omega_only [hn, w2, hW]) hf (D := fun k => k < 2 + n)
          (fun k hk => .inl hk) h.vals k hkw (by have := hD k hk'; omega_only [this, hq])
    have hn1 : n + 1 < tget opEndT (tabOf m) - 2 := by leaf_only hc1 [hrdi, l116, hrdx, l1120, hr15, n15, hrbp, n4,
        ↓c2, ↓c3, Bool.false_eq_true, false_and, and_false] [hK', nK, nL, hrl, w3, hn, hop]
    refine .done _ (.inl ⟨hpc1, hF1, hR, hn1, ?_, ?_, (kreg hm1 b0 (by simp)).trans h.r10,
      (kreg hm1 b0 (by simp)).trans h.rdi, (kreg hm1 b0 (by simp)).trans h.rax, (kreg hm1 b0 (by simp)).trans h.rcx,
      (kreg hm1 b0 (by simp)).trans h.rsi, (kreg hm1 b0 (by simp)).trans h.rbp, (kreg hm1 b0 (by simp)).trans h.r8,
      (kreg hm1 b0 (by simp)).trans h.r9, (kreg hm1 b0 (by simp)).trans h.r11, (kreg hm1 b0 (by simp)).trans h.r13,
      (kreg hm1 b0 (by simp)).trans h.r14, hcf, hvals _ fun k hk => hk⟩)
    · show st1.data.regs.get64 .rdx = _
      rw [reg_of hm1 b2]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 1) = _
      rw [hrdx, addN, Nat.add_assoc]
    · show st1.data.regs.get64 .r15 = _
      rw [reg_of hm1 b5]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (st.data.regs.get64 .r15) = _
      rw [hr15, n15]
      congr 1
      omega_only [hn1]
  · exfalso
    leaf_only hc1 [hrdi, l116, hrdx, l1120, hr15, n15, hrbp, n4, ↓c2, ↓c3, Bool.false_eq_true, false_and,
        and_false] [hK', nK, nL, hrl, w3, hn, hop]
  · exfalso
    leaf_only hc1 [hrdi, l116, hrdx, l1120, hr15, n15, hrbp, n4, ↓c2, ↓c3, Bool.false_eq_true, false_and,
        and_false] [hK', nK, nL, hrl, w3, hn, hop]
  · exfalso
    leaf_only hc1 [hrdi, l116, hrdx, l1120, hr15, n15, hrbp, n4, ↓c2, ↓c3, Bool.false_eq_true, false_and,
        and_false] [hK', nK, nL, hrl, w3, hn, hop]
  · -- the counts loop
    have hf : SameOutside st.data.dmem st1.data.dmem (XS m p i (2 + n) 1) := by
      frame_only [hm1.sameOutside_within hwf (by first | exact b7 | exact f8)] [de, dE, dle, dN, g2]
        using [XS, exists_eq', true_and]
    have hF1 := hF.slots hpre hb (k0 := 2 + n) (n := 1) (by omega_only [hn, w2,
        hW]) hf (hm1.kept hwf) (by reg_fast [] [])
    have hcf : CallFrame m (G m) (wsP m t c p j i) st1.data := CallFrame.walkA h.cf hm1 hwf
      (by first | exact b7 | exact f8) (r := 0) rfl rfl (by simp only [AllOf]; exact ⟨.inr a30, trivial⟩)
    have hnew : word st1.data.dmem (vP m p i + BitVec.ofNat 64 (8 * (2 + n))) = rcv m (rowOf t j i) (2 + n) := by
      have e := hm1.word hwf (r := 3) (sz := 24) (by first | (rw [b8]; rfl) | (rw [f9]; rfl)) rfl (o := 0)
        (by decide)
      rw [BitVec.add_zero] at e
      rw [e]
      first | rw [b6] | rw [f7]
      show (E170 st.data m p i (rowOf t j i) n).load 2 0 8 = _
      rw [l20, rcv_row hR, slot_op _ htab (2 + n) (by omega_only [hn, o2])]
      simp only [show ¬(2 + n = 0) by omega_only [], show ¬(2 + n = 1) by omega_only [], ↓reduceIte,
          Nat.add_sub_cancel_left]
      rfl
    have hvals : ∀ D : Nat → Prop, (∀ k, D k → k < 2 + (n + 1)) →
        SlotsW rcv m (rowOf t j i) (vP m p i) D st1.data.dmem := fun D hD k hkw hk' => by
      by_cases hq : k = 2 + n
      · subst hq
        exact hnew
      · exact SlotsW.keep hpre hF hb (k0 := 2 + n) (n := 1) (by omega_only [hn, w2, hW]) hf (D := fun k => k < 2 + n)
          (fun k hk => .inl hk) h.vals k hkw (by have := hD k hk'; omega_only [this, hq])
    have hn1 : n + 1 = tget opEndT (tabOf m) - 2 := by leaf_only hc1 [hrdi, l116, hrdx, l1120, hr15, n15, hrbp, n4,
        ↓c2, ↓c3, Bool.false_eq_true, false_and, and_false] [hK', nK, nL, hrl, w3, hn, hop]
    refine .done _ (.inr ⟨hpc1, hF1, hR, o3, ?_, ?_, ?_, ?_, (kreg hm1 f0 (by simp)).trans h.r8,
      (kreg hm1 f0 (by simp)).trans h.r9, (kreg hm1 f0 (by simp)).trans h.r10, (kreg hm1 f0 (by simp)).trans h.rdi,
      (kreg hm1 f0 (by simp)).trans h.rax, (kreg hm1 f0 (by simp)).trans h.rcx, (kreg hm1 f0 (by simp)).trans h.r13,
      (kreg hm1 f0 (by simp)).trans h.r14, hcf, hvals _ fun k hk => by omega_only [hk, hn1]⟩)
    · show st1.data.regs.get64 .r11 = _
      rw [reg_of hm1 f5]
      rfl
    · show st1.data.regs.get64 .rbp = _
      rw [reg_of hm1 (beq_iff_eq.mp w170_rbp)]
      exact cn_eval _ htab hrcx l4 l5 hrbp
    · show st1.data.regs.get64 .rsi = _
      rw [reg_of hm1 f3]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64 (st.data.regs.get64 .r11)
        (BinOp.apply .mul .W64 (st.data.regs.get64 .rsi) ((E170 st.data m p i (rowOf t j i) n).load 0 104 8))) = _
      rw [hr11, hrsi, l104, mulN]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_left_comm]
      congr 2
    · show st1.data.regs.get64 .rdx = _
      rw [reg_of hm1 f2]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BinOp.apply .mul .W64
        (csS.eval (E170 st.data m p i (rowOf t j i) n)) (BitVec.ofNat 64 8)) = _
      rw [hr13, cs_eval _ htab hrcx l5, mulN]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [Nat.mul_comm]

end

end X86.Pilot.NC10RowOp

namespace X86.Pilot.NC10RowCnt

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowLoopWalks

section
variable [AllocModel] [XHost]

/-- **One count** (208) to the next or the dispatch. -/
theorem s208W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) {t j : Nat}
    {c p : BitVec 64} {i q : Nat} {st : MachineState} (h : At208 k rcv m t j c p i q st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => At208 k rcv m t j c p i (q + 1) st' ∨ At217 k rcv m t j c p i st')
        st := by
  have hF := h.fix
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  obtain ⟨sl1, sl2, sl3⟩ := sl_le hF.jlt
  have hi : i < 64 := by have := hF.ilt; omega
  have hc := stg_c hF.stg hb.wPos
  have htab := hr.tab
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := op_cs _ htab
  have hW := hr.width
  have hql := h.qlt
  have hRn := h.lt
  have hk := h.cf.kept
  have heo : t + 1 ≤ eOf m := hF.hi
  have hrl : rl m * (rowOf t j i + 1) ≤ rl m * nRows m := Nat.mul_le_mul_left _ hRn
  rw [Nat.mul_succ] at hrl
  have hrl' := hr.rowsLen
  have rlD : rl m = tget rowLenT (tabOf m) := rfl
  have hrE := hr.rows.sub (o := 4 * (rl m * rowOf t j i + (2 + q))) (w := 4) (by omega) (by decide)
  have hx := hr.cnt _ hRn q hql
  have hgE := hr.gpow.sub (o := 8 * rw m (rowOf t j i) (2 + q)) (w := 8) (by omega) (by decide)
  obtain ⟨sM, sN, sE, sL⟩ := stg_slot hF.stg hc hi (k := csOf (tabOf m) + q) (by omega)
  have fm : Mapped st.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept hk
  have fn := (frame_ok hpre).2
  have a01 := g_apart hpre hrE.win
  have a02 := g_apart hpre hgE.win
  have a03 := slot_apart hF.stg hc hi (k := csOf (tabOf m) + q) (by omega) (frame_ok hpre).1 (by decide)
  have a13 := slot_apart hF.stg hc hi (k := csOf (tabOf m) + q) (by omega) hrE.map (by decide)
  have a23 := slot_apart hF.stg hc hi (k := csOf (tabOf m) + q) (by omega) hgE.map (by decide)
  have a12 : (rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i + (2 + q)))).toNat + 4 ≤
      (gpowP m + BitVec.ofNat 64 (8 * rw m (rowOf t j i) (2 + q))).toNat ∨
      (gpowP m + BitVec.ofNat 64 (8 * rw m (rowOf t j i) (2 + q))).toNat + 8 ≤
      (rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i + (2 + q)))).toNat := by
    have n1 := hr.rows.nw
    have n2 := hr.gpow.nw
    have a := hr.rowsGpow
    unfold NoWrap at n1 n2
    unfold Apart at a
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  have hwf : (E208 st.data m p t j i q).WF := by
    env_with [⟨fm, fn⟩, ⟨hrE.map.of_kept hk, hrE.nw⟩, ⟨hgE.map.of_kept hk, hgE.nw⟩, ⟨sM, sN⟩]
      [g2, a01, a02, a03, a12, a13, a23]
  have l1 : (E208 st.data m p t j i q).load 1 0 4 = BitVec.ofNat 64 (rw m (rowOf t j i) (2 + q)) := by
    rw [load_eqN (r := 1) rfl (hrE.map.of_kept hk) (by decide), BitVec.add_zero,
      hr.rows.wordN hpre heo hF.frame (by omega), wN]
    rfl
  have hr8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 (gpowN m) := h.r8
  have hr9 : st.data.regs.get64 .r9 = gpowP m := h.r9
  have hr11 : st.data.regs.get64 .r11 = BitVec.ofNat 64 q := h.r11
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (cntN (tabOf m)) := h.rbp
  have hrsi : st.data.regs.get64 .rsi = rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i + 2)) := h.rsi
  have hrdx : st.data.regs.get64 .rdx = vP m p i + BitVec.ofNat 64 (8 * csOf (tabOf m)) := h.rdx
  have hm : Match (E208 st.data m p t j i q) S208 st.data := by
    match_with using [S208] [hF.rsp] [g2]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rsi)
        (BinOp.apply .mul .W64 (st.data.regs.get64 .r11) (BitVec.ofNat 64 4)) = _
      rw [hrsi, hr11, addPM]
      show _ = _ + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 1) rfl]
      congr 2
      omega
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r9)
        (BinOp.apply .mul .W64 ((E208 st.data m p t j i q).load 1 0 4) (BitVec.ofNat 64 8)) = _
      rw [hr9, l1, addM]
      show _ = _ + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 2) rfl, Nat.mul_comm]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rdx)
        (BinOp.apply .mul .W64 (st.data.regs.get64 .r11) (BitVec.ofNat 64 8)) = _
      rw [hrdx, hr11, vP_add, addPM]
      show _ = _ + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 3) rfl, vP_add]
      congr 2
      omega
  ok_split w208_ok with a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 b5 b6
  have gN : gpowN m < 2 ^ 64 := BitVec.isLt _
  have cN : cntN (tabOf m) < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by omega))
    (by decide : 64 < 2 ^ 64)
  have hpN := (hF.stg.blk hc).2.1
  unfold NoWrap at hpN
  have sE2 : (p + BitVec.ofNat 64 (8 * (widthOf m * i) + 8 * (csOf (tabOf m) + q))).toNat =
      p.toNat + (8 * (widthOf m * i) + 8 * (csOf (tabOf m) + q)) := toNat_add_ofNat _ _ (by omega)
  have a30 : Apart (vP m p i + BitVec.ofNat 64 (8 * (csOf (tabOf m) + q))) 8 (G m) 392 := by
    unfold Apart
    omega
  walk_openWX hp w208 hwf (cov2 w208 w208_w (b1 := vP m p i + BitVec.ofNat 64 (8 * (csOf (tabOf m) + q))) rfl rfl (covG
      hpre)
      (covStg hF.stg hc (by rw [sE]; omega_only []) (by rw [sE]; omega_only [sL]))) h.pc hm [hr8, l1, hrbp, hr11] [hx,
          gN, cN, hql] as st1 hm1 hc1 hpc1
  all_goals
    have hf : SameOutside st.data.dmem st1.data.dmem (XS m p i (csOf (tabOf m) + q) 1) := by
      frame_only [hm1.sameOutside_within hwf b5] [sE, sE2, sL, hpN, g2] using [XS]
    have hF1 := hF.slots hpre hb (k0 := csOf (tabOf m) + q) (n := 1) (by omega) hf (hm1.kept hwf) (by reg_fast [] [])
    have hcf : CallFrame m (G m) (wsP m t c p j i) st1.data :=
      CallFrame.walkA h.cf hm1 hwf b5 (r := 0) rfl rfl
        (by simp only [AllOf]; exact ⟨.inr a30, trivial⟩)
    have hnew : word st1.data.dmem (vP m p i + BitVec.ofNat 64 (8 * (csOf (tabOf m) + q))) =
        rcv m (rowOf t j i) (csOf (tabOf m) + q) := by
      have e := hm1.word hwf (r := 3) (sz := 8) (by rw [b6]; rfl) rfl (o := 0) (by decide)
      rw [BitVec.add_zero, b4] at e
      rw [e]
      show (E208 st.data m p t j i q).load 2 0 8 = _
      rw [load_eq (r := 2) rfl (hgE.map.of_kept hk) (by decide), BitVec.add_zero,
        hr.gpow.word hpre heo hF.frame (by omega)]
      rw [rcv_row hRn, slot_cnt _ htab q hql]
      rfl
    have hvals : ∀ (D : Nat → Prop), (∀ k, D k → k < tget opEndT (tabOf m) ∨
        (csOf (tabOf m) ≤ k ∧ k < csOf (tabOf m) + (q + 1))) →
        SlotsW rcv m (rowOf t j i) (vP m p i) D st1.data.dmem := fun D hD k hkw hk' => by
      by_cases hq : k = csOf (tabOf m) + q
      · subst hq
        exact hnew
      · exact SlotsW.keep hpre hF hb (k0 := csOf (tabOf m) + q) (n := 1) (by omega) hf
          (D := fun k => (k < tget opEndT (tabOf m) ∨ (csOf (tabOf m) ≤ k ∧ k < csOf (tabOf m) + q)) ∧
            k ≠ csOf (tabOf m) + q) (fun k hk => by omega)
          (fun k hkw hk => h.vals k hkw hk.1) k hkw ⟨by have := hD k hk'; omega, hq⟩
  · -- the next count
    have hq1 : q + 1 < cntN (tabOf m) := by leaf_only hc1 [hr8, l1, hrbp, hr11] [hx, gN, cN, hql]
    refine .done _ (.inl ⟨hpc1, hF1, hRn, hq1, ?_, (kreg hm1 b0 (by simp)).trans h.rbp,
      (kreg hm1 b0 (by simp)).trans h.rsi, (kreg hm1 b0 (by simp)).trans h.rdx, (kreg hm1 b0 (by simp)).trans h.r8,
      (kreg hm1 b0 (by simp)).trans h.r9, (kreg hm1 b0 (by simp)).trans h.r10,
      (kreg hm1 b0 (by simp)).trans h.rdi, (kreg hm1 b0 (by simp)).trans h.rax,
      (kreg hm1 b0 (by simp)).trans h.rcx, (kreg hm1 b0 (by simp)).trans h.r13,
      (kreg hm1 b0 (by simp)).trans h.r14, hcf, hvals _ fun k hk => hk⟩)
    show st1.data.regs.get64 .r11 = _
    rw [reg_of hm1 b3]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r11) (BitVec.ofNat 64 1) = _
    rw [hr11, addN]
  · -- the dispatch
    have hq1 : q + 1 = cntN (tabOf m) := by leaf_only hc1 [hr8, l1, hrbp, hr11] [hx, gN, cN, hql]
    exact .done _ (.inr ⟨hpc1, hF1, hRn, (kreg hm1 b0 (by simp)).trans h.r10,
      (kreg hm1 b0 (by simp)).trans h.rdi, (kreg hm1 b0 (by simp)).trans h.rax,
      (kreg hm1 b0 (by simp)).trans h.rcx, (kreg hm1 b0 (by simp)).trans h.r13,
      (kreg hm1 b0 (by simp)).trans h.r14, hcf, hvals _ fun k hk => by omega⟩)

end

end X86.Pilot.NC10RowCnt

namespace X86.Pilot.NC10RowPad

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowWalks X86.Pilot.NC10RowCall X86.Pilot.NC10RowHead

section
variable [AllocModel] [XHost]

/-- **The padding** (283) to the row's tail. -/
theorem s283W {k : Nat} (hp : Placed code k) (hmc : SpecWX Alloc.Reg (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt
    Memcpy.Post)
    {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) (hal : (rspOf m).toNat % 16 = 8) {t j : Nat}
    {c p : BitVec 64} {i : Nat} {st : MachineState} (h : AtH k rcv m t j c p i 283 st)
    (hR : nRows m ≤ rowOf t j i) : Eventually (wstepX Alloc.Reg (Wt m)) (At393 k rcv m t j c p i) st := by
  have hF := h.fix
  have ht : InT m t := ⟨hF.lo, hF.hi⟩
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have hw0 := hb.wPos
  have wb := hpre.wBig
  have heo : t + 1 ≤ eOf m := hF.hi
  have hsl := hr.skLt
  have hsp := hr.skPad
  have hse := hr.skEnd
  have hlen := hr.padLen
  have fn := (frame_ok hpre).2
  have ap1 := g_apart hpre hr.skSR.win
  have ap2 := g_apart hpre hr.padR.win
  have ap3 := g_apart hpre hr.skER.win
  have a12 := hr.sp1
  have a32 := hr.sp2
  unfold Apart at a12 a32
  have nS : skS m < 2 ^ 64 := BitVec.isLt _
  have nE : skE m < 2 ^ 64 := BitVec.isLt _
  have nP : padN m < 2 ^ 64 := BitVec.isLt _
  have nW : widthOf m < 2 ^ 64 := by omega
  -- the first copy's walk
  have hk := h.cf.kept
  have hw := h.cf.words
  have hwf : (E283 k st.data m).WF := by
    env_with [⟨(frame_ok hpre).1.of_kept hk, fn⟩, ⟨hr.skSR.map.of_kept hk, hr.skSR.nw⟩,
      ⟨hr.padR.map.of_kept hk, hr.padR.nw⟩] [g2, ap1, ap2, a12]
  have hm : Match (E283 k st.data m) S283 st.data := by
    match_with using [S283] [hF.rsp] [g2]
    · show (E283 k st.data m).load 0 216 8 = _
      rw [load_eq (r := 0) rfl ((frame_ok hpre).1.of_kept hk) (by decide),
        hw (216, cw m 48) (by simp [wsW, wsJ, wsS, wsT, wsE])]
      show _ = _ + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 1) rfl]
    · show st.data.regs.get64 .rdx = _
      rw [show st.data.regs.get64 .rdx = cw m 64 from h.rdx]
      show _ = _ + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 2) rfl]
  have l1 : (E283 k st.data m).load 1 0 8 = BitVec.ofNat 64 (skS m) := by
    rw [load_eq (r := 1) rfl (hr.skSR.map.of_kept hk) (by decide), hr.skSR.word hpre heo hF.frame (by decide),
      BitVec.add_zero]
    exact wT _
  have l28 : (E283 k st.data m).load 2 8 8 = padP m := by
    rw [load_eq (r := 2) rfl (hr.padR.map.of_kept hk) (by decide), hr.padR.word hpre heo hF.frame (by decide)]
    rfl
  have l216 : (E283 k st.data m).load 2 16 8 = BitVec.ofNat 64 (padN m) := by
    rw [load_eq (r := 2) rfl (hr.padR.map.of_kept hk) (by decide), hr.padR.word hpre heo hF.frame (by decide)]
    exact wT _
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (widthOf m) := h.r14
  ok_split w283_ok with a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  walk_openWX hp w283 hwf (allWithin_box w283 w283_w (r := 0) (lo := 0) (hi := 384) rfl (by decide) (covG hpre)) h.pc
      hm [hr14, l1, l216] [nS, nW, nP, hsl, hsp] as st2 hm2 hc2 hpc2
  have hf2 : SameOutside st.data.dmem st2.data.dmem (InRange (G m) 384) := by
    frame_only [hm2.sameOutside_within hwf c9] [g2]
  have hcf2 := CallFrame.walk1 h.cf hm2 hwf c9 (r := 0) rfl rfl rfl
  have hRO1 := hr.padDR.sub' (o := 0) (w := 8 * skS m) (by omega) (by omega)
  rw [BitVec.add_zero] at hRO1
  refine mc_slotsW hmc hpre hb hal hF hf2 (hm2.kept hwf) hcf2 (wsW_off m t c p j i) hpc2 (by reg_fast [] [])
    (k0 := 0) (n := skS m) hw0 (by omega) hRO1 ?_ ?_ ?_ fun st3 hpc3 hsp3 hcs3 hcf3 hF3 hf3 hv3 => ?_
  · rw [reg_of hm2 c4, Nat.mul_zero, BitVec.add_zero]
    exact h.r13
  · rw [reg_of hm2 c3]
    exact l28
  · rw [reg_of hm2 c2]
    show BinOp.apply .mul .W64 ((E283 k st.data m).load 1 0 8) (BitVec.ofNat 64 8) = _
    rw [l1, mulN, Nat.mul_comm]
  -- the second copy's walk
  have hk3 := hcf3.kept
  have hw3 := hcf3.words
  have hwf3 : (E295 k st3.data m).WF := by
    env_with [⟨(frame_ok hpre).1.of_kept hk3, fn⟩, ⟨hr.skER.map.of_kept hk3, hr.skER.nw⟩,
      ⟨hr.padR.map.of_kept hk3, hr.padR.nw⟩] [g2, ap3, ap2, a32]
  have hm3 : Match (E295 k st3.data m) S295 st3.data := by
    match_with using [S295] [hF3.rsp] [g2]
    · show (E295 k st3.data m).load 0 200 8 = _
      rw [load_eq (r := 0) rfl ((frame_ok hpre).1.of_kept hk3) (by decide),
        hw3 (200, cw m 56) (by simp [wsW, wsJ, wsS, wsT, wsE])]
      show _ = _ + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 1) rfl]
    · show (E295 k st3.data m).load 0 48 8 = _
      rw [load_eq (r := 0) rfl ((frame_ok hpre).1.of_kept hk3) (by decide),
        hw3 (48, cw m 64) (by simp [wsW, wsJ, wsS, wsT, wsE])]
      show _ = _ + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 2) rfl]
  have hfr3 : SameOutside m.dmem st3.data.dmem (XT m (t + 1)) := hF3.frame
  have m1 : (E295 k st3.data m).load 1 0 8 = BitVec.ofNat 64 (skE m) := by
    rw [load_eq (r := 1) rfl (hr.skER.map.of_kept hk3) (by decide), hr.skER.word hpre heo hfr3 (by decide),
      BitVec.add_zero]
    exact wT _
  have m216 : (E295 k st3.data m).load 2 16 8 = BitVec.ofNat 64 (padN m) := by
    rw [load_eq (r := 2) rfl (hr.padR.map.of_kept hk3) (by decide), hr.padR.word hpre heo hfr3 (by decide)]
    exact wT _
  have m28 : (E295 k st3.data m).load 2 8 8 = padP m := by
    rw [load_eq (r := 2) rfl (hr.padR.map.of_kept hk3) (by decide), hr.padR.word hpre heo hfr3 (by decide)]
    rfl
  have hrbp3 : st3.data.regs.get64 .rbp = BitVec.ofNat 64 (widthOf m - skS m) := by
    rw [hcs3 .rbp rfl, reg_of hm2 c5]
    show BinOp.apply .sub .W64 (st.data.regs.get64 .r14) ((E283 k st.data m).load 1 0 8) = _
    rw [hr14, l1, subN (by omega)]
  have hr13 : st3.data.regs.get64 .r13 = vP m p i := by
    rw [hcs3 .r13 rfl, kreg hm2 c0 (by simp)]
    exact h.r13
  have hr15 : st3.data.regs.get64 .r15 = BitVec.ofNat 64 (skS m) := by
    rw [hcs3 .r15 rfl, reg_of hm2 c7]
    exact l1
  have hpc3' : st3.pc = Host.addrOf (k + 295) := hpc3
  ok_split w295_ok with d0 d1 d2 d3 d4 d5 d6 d7 e0 e1 e2 e3 e4 e5 e6 e7 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  walk_openWX hp w295 hwf3 (allWithin_box w295 w295_w (r := 0) (lo := 0) (hi := 384) rfl (by decide) (covG hpre)) hpc3'
      hm3 [m1, m216, hrbp3] [nS, nE, nP, nW, hsl, hse, hlen] as st4 hm4 hc4 hpc4
  have hf4 : SameOutside st3.data.dmem st4.data.dmem (InRange (G m) 384) := by
    frame_only [hm4.sameOutside_within hwf3 f9] [g2]
  have hcf4 := CallFrame.walk1 hcf3 hm4 hwf3 f9 (r := 0) rfl rfl rfl
  have hRO2 := hr.padDR.sub' (o := 8 * skE m) (w := 8 * (widthOf m - skS m)) (by omega) (by omega)
  refine mc_slotsW hmc hpre hb hal hF3 hf4 (hm4.kept hwf3) hcf4 (wsW_off m t c p j i) hpc4 (by reg_fast [] [])
    (k0 := skS m) (n := widthOf m - skS m) hsl (by omega) hRO2 ?_ ?_ ?_ fun st5 hpc5 hsp5 hcs5 hcf5 hF5 hf5 hv5 => ?_
  · rw [reg_of hm4 f5]
    show BinOp.apply .add .W64 (st3.data.regs.get64 .r13)
      (BinOp.apply .mul .W64 (st3.data.regs.get64 .r15) (BitVec.ofNat 64 8)) = _
    rw [hr13, hr15, mulN]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [Nat.mul_comm]
  · rw [reg_of hm4 f4]
    show BinOp.apply .add .W64 ((E295 k st3.data m).load 2 8 8)
      (BinOp.apply .shl .W64 ((E295 k st3.data m).load 1 0 8) (BitVec.ofNat 64 3)) = _
    rw [m28, m1, shl3]
    simp only [BinOp.apply, low_W64, ext_W64]
  · rw [reg_of hm4 f3]
    show BinOp.apply .shl .W64 (st3.data.regs.get64 .rbp) (BitVec.ofNat 64 3) = _
    rw [hrbp3, shl3]
  -- to the tail
  have hk5 := hcf5.kept
  have hwf5 : (EG st5.data m).WF := by env_with [⟨(frame_ok hpre).1.of_kept hk5, fn⟩] [g2]
  have hm5 : Match (EG st5.data m) S310 st5.data := by match_with using [S310] [hF5.rsp] [g2]
  have hpc5' : st5.pc = Host.addrOf (k + 310) := hpc5
  ok_split w310_ok with r0 r1 r2 r3 r4
  walk_openWX hp w310 hwf5 (allWithin_box w310 w310_w (r := 0) (lo := 0) (hi := 384) rfl (by decide) (covG hpre)) hpc5'
      hm5 [] [] as st6 hm6 hc6 hpc6
  have hd6 : st6.data.dmem = st5.data.dmem := hm6.dmem_eq hwf5 r3
  have hf6 : SameOutside st5.data.dmem st6.data.dmem (XS m p i 0 0) := fun _ _ => by rw [hd6]
  have hF6 := hF5.slots hpre hb (k0 := 0) (n :=
      0) (by omega) hf6 (fun q hq => by rw [hd6]; exact hq) (by reg_fast [] [])
  have hR' : nRows m ≤ rowOf t j i := hR
  have hs1 : SlotsW rcv m (rowOf t j i) (vP m p i) (· < skS m) st3.data.dmem := fun k hk hk' => by
    have e := hv3 k hk'
    rw [Nat.zero_add] at e
    rw [e, rcv_pad hR']
    simp only [padV, hk', ↓reduceIte]
  have hs1' := SlotsW.keepW hpre hF3 hb (k0 := skS m) (n := widthOf m - skS m) (by omega) hf5
    (D := (· < skS m)) (fun k hk => .inl hk) hs1
  have hs : SlotsW rcv m (rowOf t j i) (vP m p i) (fun _ => True) st6.data.dmem := fun k hk _ => by
    rw [hd6]
    by_cases hk' : k < skS m
    · exact hs1' k hk hk'
    · have e := hv5 (k - skS m) (by omega)
      rw [show skS m + (k - skS m) = k by omega] at e
      rw [e, rcv_pad hR', ← add_ofNat_add, show 8 * skE m + 8 * (k - skS m) = 8 * (k - skS m + skE m) by omega]
      simp only [padV, hk', ↓reduceIte]
  have hw5 : st6.data.regs.get64 .rbp = chE m t := by
    rw [reg_of hm6 r1]
    show (EG st5.data m).load 0 32 8 = _
    rw [load_eq rfl ((frame_ok hpre).1.of_kept hk5) (by decide)]
    exact hcf5.words (32, chE m t) (by simp [wsW, wsJ, wsS, chE])
  have e12 : st6.data.regs.get64 .r12 = st.data.regs.get64 .r12 := by
    rw [kreg hm6 r0 (by simp), hcs5 .r12 rfl, kreg hm4 f0 (by simp), hcs3 .r12 rfl, kreg hm2 c0 (by simp)]
  have e13 : st6.data.regs.get64 .r13 = st.data.regs.get64 .r13 := by
    rw [kreg hm6 r0 (by simp), hcs5 .r13 rfl, kreg hm4 f0 (by simp), hcs3 .r13 rfl, kreg hm2 c0 (by simp)]
  have e14 : st6.data.regs.get64 .r14 = st.data.regs.get64 .r14 := by
    rw [kreg hm6 r0 (by simp), hcs5 .r14 rfl, kreg hm4 f0 (by simp), hcs3 .r14 rfl, kreg hm2 c0 (by simp)]
  have ebx : st6.data.regs.get64 .rbx = st.data.regs.get64 .rbx := by
    rw [kreg hm6 r0 (by simp), hcs5 .rbx rfl, kreg hm4 f0 (by simp), hcs3 .rbx rfl, kreg hm2 c0 (by simp)]
  exact .done _ ⟨hpc6, hF6, e12.trans h.r12, e13.trans h.r13, e14.trans h.r14, ebx.trans h.rbx, hw5,
    CallFrame.walk1 hcf5 hm6 hwf5 (lim := []) (by simp only [writesWithin, r3, List.all_nil]) (r := 0) rfl rfl rfl,
    staged_next hb ht hF6.stgd hs⟩

end

end X86.Pilot.NC10RowPad

namespace X86.Pilot.NC10RowTail

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowWalks

section
variable [AllocModel] [XHost]

/-- **The row's tail** (393) to the next row's head or the rows' end. -/
theorem s393W {k : Nat} (hp : Placed code k) {cv : Cv} {m : MachineData} (hpre : Pre m) (hb : BPc m) {t j : Nat}
    {c p : BitVec 64} {i : Nat} {st : MachineState} (h : At393 k cv m t j c p i st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => At116 k cv m t j c p (i + 1) st' ∨ At404 k cv m t j c p st') st :=
        by
  have hF := h.fix
  have hB := hF.base h.rbp
  have ht : InT m t := ⟨hF.lo, hF.hi⟩
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  obtain ⟨sl1, sl2, sl3⟩ := sl_le hF.jlt
  have hil := hF.ilt
  have hw0 := hb.wPos
  have wb := hpre.wBig
  have hk := h.cf.kept
  have fm : Mapped st.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept hk
  have fn := (frame_ok hpre).2
  have hwf : (EG st.data m).WF := by env_with [⟨fm, fn⟩] [g2]
  have hm : Match (EG st.data m) S393 st.data := by match_with using [S393] [hF.rsp] [g2]
  ok_split w393_ok with akp acx adx asp ar9 ar12 ar13 aw104 aww arg
  have hr12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (sl m t j - i) := h.r12
  have hr13 : st.data.regs.get64 .r13 = vP m p i := h.r13
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (widthOf m) := h.r14
  have hw := h.cf.words
  have hL : ∀ o, o + 8 ≤ 392 →
      (Sym.load 0 o 8).eval (EG st.data m) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl fm ho
  have h0 : CallFrame m (G m) (wsJ m t c p j ++ wsR m t j ++ [(256, BitVec.ofNat 64 (64 * widthOf m - widthOf m * i)),
      (264, BitVec.ofNat 64 i)]) st.data :=
    ⟨WordsAt.sub hw fun x hx => by
      simp only [wsW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with (hx | hx) | hx | hx
      · exact .inl (.inl (.inl hx))
      · exact .inl (.inl (.inr hx))
      · exact .inr (.inl hx)
      · exact .inr (.inr hx), h.cf.df, hk⟩
  walk_openWX hp w393 hwf (allWithin_box w393 w393_w (r := 0) (lo := 0) (hi := 384) rfl (by decide) (covG hpre)) h.pc
      hm [hr12] [sl3, hil] as st1 hm1 hc1 hpc1
  all_goals
    have hf : SameOutside st.data.dmem st1.data.dmem (InRange (G m) 384) := by
      frame_only [hm1.sameOutside_within hwf aww] [g2]
    have h1 := CallFrame.walk1 h0 hm1 hwf aww (r := 0) rfl rfl rfl
    have h104 : word st1.data.dmem (G m + BitVec.ofNat 64 104) = BitVec.ofNat 64 (4 * (rowOf t j (i + 1))) := by
      rw [hm1.word hwf (r := 0) (sz := 392) (by rw [arg]; rfl) rfl (by decide), aw104]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 4) ((Sym.load 0 104 8).eval (EG st.data m)) = _
      rw [hL 104 (by decide), hw (104, BitVec.ofNat 64 (4 * (4096 * t + 64 * j + i))) (by simp [wsW, wsI]), addN]
      congr 1
      simp only [rowOf]
      omega
    have hB1 := hB.step hpre hf (hm1.kept hwf) (by reg_fast [] []) ((kreg hm1 akp (by simp)).trans hB.rbp)
    have hS := Staged.keep hb ht hB.stg (by omega) (fun _ h => g_some hpre h) hf h.next
  · -- the next row
    have hi1 : i + 1 < sl m t j := by leaf_only hc1 [hr12] [sl3, hil]
    refine .done _ (.inl ⟨hpc1, hB1, hi1, ?_, ?_, ?_, ?_, (kreg hm1 akp (by simp)).trans h.rbx, ?_,
      ⟨WordsAt.append (WordsAt.sub h1.words fun x hx => by
        simp only [List.mem_append] at hx ⊢
        exact .inl hx) fun x hx => by
          simp only [wsI, List.mem_singleton] at hx
          subst hx
          exact h104, h1.df, h1.kept⟩, hS⟩)
    · show st1.data.regs.get64 .r9 = _
      rw [reg_of hm1 ar9]
      show BinOp.apply .add .W64 ((Sym.load 0 264 8).eval (EG st.data m)) (BitVec.ofNat 64 1) = _
      rw [hL 264 (by decide), hw (264, BitVec.ofNat 64 i) (by simp [wsW]), addN]
    · show st1.data.regs.get64 .r12 = _
      rw [reg_of hm1 ar12]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 1) = _
      rw [hr12, subN (by omega), Nat.sub_sub]
    · show st1.data.regs.get64 .rcx = _
      rw [reg_of hm1 acx]
      show BinOp.apply .sub .W64 ((Sym.load 0 256 8).eval (EG st.data m)) (st.data.regs.get64 .r14) = _
      have hle : widthOf m * (i + 1) ≤ 64 * widthOf m := by
        rw [Nat.mul_comm 64]; exact Nat.mul_le_mul_left _ (by omega)
      rw [hL 256 (by decide), hw (256, BitVec.ofNat 64 (64 * widthOf m - widthOf m * i)) (by simp [wsW]), hr14,
        subN (by rw [Nat.mul_succ] at hle; omega), Nat.sub_sub, ← Nat.mul_succ]
    · show st1.data.regs.get64 .r13 = _
      rw [reg_of hm1 ar13]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r13)
        (BinOp.apply .mul .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 8)) = _
      rw [hr13, hr14]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_assoc, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
      congr 2
      have := Nat.mul_add (widthOf m) i 1
      omega
    · show st1.data.regs.get64 .rdx = _
      rw [reg_of hm1 adx, hL 48 (by decide)]
      exact hw (48, cw m 64) (by simp [wsW, wsJ, wsS, wsT, wsE])
  · -- the rows' end
    have hi1 : i + 1 = sl m t j := by leaf_only hc1 [hr12] [sl3, hil]
    rw [hi1] at hS
    exact .done _ (.inr ⟨hpc1, hB1, ⟨WordsAt.sub h1.words fun x hx => by
      simp only [List.mem_append] at hx ⊢
      exact .inl hx, h1.df, h1.kept⟩, hS⟩)

end

end X86.Pilot.NC10RowTail

end
