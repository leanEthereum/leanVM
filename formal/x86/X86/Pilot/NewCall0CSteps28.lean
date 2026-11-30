module

public import X86.Pilot.NewCall0CRs2
public import X86.Pilot.NewCall0CBt
import all X86.Pilot.NewCall0CW1743
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the bus past its layers, the bytecode's sumcheck (1743)

`s1743`: `skip_scalars(5)` failed, to the point's free (1804); else the point truncated to `log_bytecode` (R12,
`VF.trunc`) and `replay_sumcheck(3, 4, Some(&mut point))` (`rs_call2`), back at 1754. `x1804_of`: an error to 1804.
-/

namespace X86.Pilot.NewCall0CSteps28

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1743 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12
  X86.Pilot.NewCall0CSteps17 X86.Pilot.PushKit

@[expose] public section

/-- The truncation's `cmovb`: the smaller of R12 and the length. -/
theorem mn_eval [Labels] {E : Env} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h12 : (Sym.reg .r12).eval E = BitVec.ofNat 64 a) (hl : (Sym.load 0 496 8).eval E = BitVec.ofNat 64 b) :
    (Sym.ite (.cmp .ult .W64 (.reg .r12) (.load 0 496 8)) (.reg .r12) (.load 0 496 8)).eval E =
      BitVec.ofNat 64 (min b a) := by
  have e : (SBool.cmp .ult .W64 (.reg .r12) (.load 0 496 8)).eval E = decide (a < b) := by
    simp only [SBool.eval, CmpOp.apply, low_W64]
    rw [h12, hl, BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  show (if (SBool.cmp .ult .W64 (.reg .r12) (.load 0 496 8)).eval E then (Sym.reg .r12).eval E
    else (Sym.load 0 496 8).eval E) = _
  rw [e, h12, hl]
  by_cases h : a < b
  · simp only [h, decide_true, ↓reduceIte]
    rw [Nat.min_eq_right (by omega)]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.min_eq_left (by omega)]

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **The point truncated**: its length word set to `min len lb`, the rest of its header and its block kept. -/
theorem _root_.X86.Pilot.NewCall0CCuts.VF.trunc (hpre : Pre m) {st st' : MachineState} (hB : CB m i d0 st)
    {pt : List E} (h : VF m d0 480 pt st) {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem Y)
    (hY : ∀ q, Y q → (R m).toNat + 8 ≤ q.toNat ∧ q.toNat < (R m).toNat + 16 ∨
      (R m).toNat + 496 ≤ q.toNat ∧ q.toNat < (R m).toNat + 504)
    (hk : Kept st.data.dmem st'.data.dmem) (hlv : live st'.data.dmem = live st.data.dmem)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx) {lb : Nat}
    (hw : word st'.data.dmem (R m + BitVec.ofNat 64 496) = BitVec.ofNat 64 (min pt.length lb)) :
    VF m d0 480 (pt.take lb) st' := by
  obtain ⟨g0, -, g2, g3, -, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have kw : ∀ o, o + 8 ≤ 496 → 16 ≤ o →
      word st'.data.dmem (R m + BitVec.ofNat 64 o) = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => Cfg.keepW hf (by rw [r_off hpre (by omega)]; omega) fun q hq => by
      have := hY q hq
      rw [r_off hpre (by omega)]
      omega
  have hlen := h.len
  have hpl : pt.length < 2 ^ 64 := by rw [← hlen]; exact (word _ _).isLt
  have hc : capAt st'.data.dmem (vA m 480) = capAt st.data.dmem (vA m 480) := by
    unfold capAt vA
    rw [kw 480 (by decide) (by decide)]
  have hp : ptrAt st'.data.dmem (vA m 480) = ptrAt st.data.dmem (vA m 480) := by
    unfold PushKit.ptrAt vA
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, kw 488 (by decide) (by decide)]
  have hn : lenAt st'.data.dmem (vA m 480) = (pt.take lb).length := by
    unfold lenAt vA
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    show (word st'.data.dmem (R m + BitVec.ofNat 64 496)).toNat = _
    rw [hw, List.length_take, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have h32 := kw 32 (by decide) (by decide)
  refine ⟨⟨hn, ?_, by rw [hc]; exact h.cap, fun h0 => ?_, fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩, ?_⟩
  · rw [hc, List.length_take]
    have := h.le
    omega
  · rw [hc] at h0 ⊢
    rw [hp]
    exact (h.blk h0).keep hk (congrFun hlv _)
  · rw [hc] at h0
    rw [hp]
    exact h.nz h0
  · rw [hc] at h0 ⊢
    rw [hp, hbx]
    exact h.apR h0
  · rw [hc] at h0 ⊢
    rw [hp, h32]
    exact h.apH h0
  · rw [hp, elems_keep hf fun j hj hq => ?_]
    · have e : elems st.data.dmem (ptrAt st.data.dmem (vA m 480)) 2 (pt.take lb).length =
          (elems st.data.dmem (ptrAt st.data.dmem (vA m 480)) 2 pt.length).take lb := by
        unfold elems
        rw [← List.map_take, List.take_range, List.length_take]
      rw [e, h.el]
      unfold ews
      rw [List.map_take]
    · have hle := h.le
      have h0 : capAt st.data.dmem (vA m 480) ≠ 0 := by
        intro e
        rw [e] at hle
        rw [List.length_take] at hj
        omega
      have hnw := (h.blk h0).nw
      unfold NoWrap at hnw
      rw [List.length_take] at hj
      have hin : InRange (ptrAt st.data.dmem (vA m 480)) (capAt st.data.dmem (vA m 480) * 16)
          (ptrAt st.data.dmem (vA m 480) + BitVec.ofNat 64 j) := by
        rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
        omega
      have := fresh_Z hpre hB (h.blk h0).fresh hin
      have := hY _ hq
      omega

variable [XHost]

/-- **An error to the point's free** (1804): the replay failed, the walk wrote nothing. -/
theorem x1804_of {k : Nat} {st st1 : MachineState} (hB : CB m i d0 st) (hs : HL m i d0 st) (hn : chRes m i = none)
    {l : Nat} (hV : VH m d0 480 l st) (hpc : st1.pc = Host.addrOf (k + 1804)) (he : st1.data.dmem = st.data.dmem)
    (hdf : st1.data.df = st.data.df) (hsp : rspOf st1.data = SP m)
    (hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (h12 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12) : X1804 k m i d0 st1 :=
  have hs1 := hs.same he hbx h12
  ⟨hpc, cb_dmem hB he hdf hsp, hn, hs1.blk, hs1.hb, hs1.ap, ⟨l, hV.same he hbx⟩⟩

/-- **Back from `skip_scalars(5)`** (1743 to 1804 or 1754): the point truncated, the bytecode's sumcheck. -/
theorem s1743 {k : Nat} (hp : Placed code k)
    (hrs : Spec (Labels.label X86.Code.F.Transcript_replay_sumcheck.sym) ReplaySc.PreImg ReplaySc.Post) :
    S1743 k := by
  intro m hpre hc i d0 t st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1754)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1743c st.data := mS hpre hX.cb _
  have hmR := (mapR hpre hX.cb.cf.kept).1
  obtain ⟨g0, -, g2, g3, -, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨x7, pt, x, h7, hl, hV, hok, her⟩ := hX.ly
  ok_split w1743c_ok with kp0 sp0 mem0 rg0 kp1 ax1 cx1 dx1 si1 di1 sp1 ra1 rg1 w4961 ww1
  walk_open hp w1743c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- `skip_scalars` failed
    have h := hc1.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615))) = true at h
    rw [Bool.not_eq_true'] at h
    have hax := neM h
    have hn : skS (cIn m i).z 5 x = none := by
      cases e : skS (cIn m i).z 5 x with
      | none => rfl
      | some y => exact absurd (hok y e).1 hax
    exact .done _ (.inl (x1804_of hX.cb hX.hs (nr_sk hX.hs hX.y4 hX.dp h7 hl hn) hV.toVH hpc1
      (hm1.dmem_eq hwf mem0) hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16))
      (reg_all hm1 kp0 (q := .rbx) (by simp)) (reg_all hm1 kp0 (q := .r12) (by simp))))
  · -- the point truncated, `replay_sumcheck(3, 4)`
    have h := hc1.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615))) = false at h
    rw [Bool.not_eq_false'] at h
    have hax := eqM h
    obtain ⟨y, hy⟩ : ∃ y, skS (cIn m i).z 5 x = some y := by
      cases e : skS (cIn m i).z 5 x with
      | none => exact absurd hax (her e)
      | some y => exact ⟨y, rfl⟩
    have hT := (hok y hy).2
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hlv1 := fw_lv hpre (lim := [(0, 8, 16), (0, 496, 504)]) (by decide) hf1
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp1 (q := .rbx) (by simp)
    have h12 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12 := reg_all hm1 kp1 (q := .r12) (by simp)
    have hr0 : w1743c.S1.regions[0]? = some 3392 := by rw [rg1]; rfl
    have hlb := hX.hs.lb
    have hlen := hV.len
    have hpl : pt.length < 2 ^ 64 := by rw [← hlen]; exact (word _ _).isLt
    have l496 : (Sym.load 0 496 8).eval E = BitVec.ofNat 64 pt.length := by
      refine (load_eq (r := 0) rfl hmR (by decide)).trans ?_
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpl, ← hlen]
      unfold lenAt vA
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmn := mn_eval (E := E) (a := (szOf m i).lb) (b := pt.length) (by show Nat.log2 _ - 4 < _; omega) hpl
      hX.hs.r12 l496
    have hw : word st1.data.dmem (R m + BitVec.ofNat 64 496) = BitVec.ofNat 64 (min pt.length (szOf m i).lb) := by
      rw [Sym.Match.word hm1 hwf hr0 rfl (by decide), w4961]
      exact hmn
    have hV1 : VF m d0 480 (pt.take (szOf m i).lb) st1 := hV.trunc hpre hX.cb hf1 (fun q hq => by
      have := inLim_two (m := m) hq
      omega) hk1 hlv1 hbx hw
    have hs1 := hX.hs.keepF hpre hX.cb (lim := [(0, 8, 16), (0, 496, 504)]) (by decide) hf1 hk1 hlv1 hbx h12
    have hT1 := hT.keep hpre hf1 fun q hq =>
      .inl (by have := limL_in (lim := [(0, 8, 16), (0, 496, 504)]) (by decide) hq; omega)
    refine rs_call2 hrs hpre hc h0 hX.cb (lim := [(0, 8, 16), (0, 496, 504)]) (by decide) hf1 hk1 hm1.df hs1 hT1 hV1
      ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) ((reg_of hm1 di1).trans (eval_ptr rfl 1232))
      (c := 3) ((reg_of hm1 si1).trans rfl) (by decide) (by decide) (n := 4) ((reg_of hm1 dx1).trans rfl)
      (by rw [List.length_take]; show min (Nat.log2 _ - 4) _ + 4 ≤ _; omega)
      ((reg_of hm1 cx1).trans (eval_ptr rfl 480)) hpc1
      fun st2 hpc2 hB2 _ _ hHL hok2 her2 => .done _ (.inr ⟨hpc2, hB2,
        ⟨x7, pt, x, y, h7, hl, hy, hok2, her2⟩, hX.y4, hX.dp, hHL⟩)

end

end X86.Pilot.NewCall0CSteps28
