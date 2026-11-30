module

public import X86.Pilot.NewCall0CSteps23
import all X86.Pilot.NewCall0CW1661
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the bus's layers, the next layer (1731)

`s1731`: the point the challenges (frame 480 to 504 from 592 to 616), the layers left `l - step`; nonzero: the next
layer's head (`LyAt.next`); zero: the layers done (`layers_zero`), `skip_scalars(5)`. `VF.move`: the challenges'
vector as the point.
-/

namespace X86.Pilot.NewCall0CSteps24

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1661 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12
  X86.Pilot.NewCall0CSteps17 X86.Pilot.NewCall0CSteps21

@[expose] public section

theorem subN {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [show (2 : Nat) ^ Width.W64.bits = 18446744073709551616 from rfl]
  omega

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [XHost] in
/-- **The challenges' vector as the point**: its header copied from frame 592 to 480, the stack only written. -/
theorem _root_.X86.Pilot.NewCall0CCuts.VF.move (hpre : Pre m) {st st' : MachineState} (hB : CB m i d0 st)
    {xs : List E} (h : VF m d0 592 xs st) {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem Y)
    (hY : ∀ q, Y q → (Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392)
    (hc : word st'.data.dmem (R m + BitVec.ofNat 64 480) = word st.data.dmem (R m + BitVec.ofNat 64 592))
    (hp : word st'.data.dmem (R m + BitVec.ofNat 64 488) = word st.data.dmem (R m + BitVec.ofNat 64 600))
    (hl : word st'.data.dmem (R m + BitVec.ofNat 64 496) = word st.data.dmem (R m + BitVec.ofNat 64 608))
    (hk : Kept st.data.dmem st'.data.dmem) (hlv : live st'.data.dmem = live st.data.dmem)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (h32 : word st'.data.dmem (R m + BitVec.ofNat 64 32) = word st.data.dmem (R m + BitVec.ofNat 64 32)) :
    VF m d0 480 xs st' := by
  have ec : PushKit.capAt st'.data.dmem (vA m 480) = PushKit.capAt st.data.dmem (vA m 592) := by
    unfold PushKit.capAt vA
    rw [hc]
  have ep : PushKit.ptrAt st'.data.dmem (vA m 480) = PushKit.ptrAt st.data.dmem (vA m 592) := by
    rw [ptr_w, ptr_w]
    exact hp
  have el : PushKit.lenAt st'.data.dmem (vA m 480) = PushKit.lenAt st.data.dmem (vA m 592) := by
    unfold PushKit.lenAt vA
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg BitVec.toNat hl
  refine ⟨⟨by rw [el]; exact h.len, by rw [ec]; exact h.le, by rw [ec]; exact h.cap, fun h0 => ?_, fun h0 => ?_,
    fun h0 => ?_, fun h0 => ?_⟩, ?_⟩
  · rw [ec] at h0 ⊢
    rw [ep]
    exact (h.blk h0).keep hk (congrFun hlv _)
  · rw [ec] at h0
    rw [ep]
    exact h.nz h0
  · rw [ec] at h0 ⊢
    rw [ep, hbx]
    exact h.apR h0
  · rw [ec] at h0 ⊢
    rw [ep, h32]
    exact h.apH h0
  · rw [ep, PushKit.elems_keep hf fun j hj hq => ?_]
    · exact h.el
    · have hle := h.le
      have h0 : PushKit.capAt st.data.dmem (vA m 592) ≠ 0 := by
        intro e
        rw [e] at hle
        have : xs.length = 0 := by omega
        rw [this] at hj
        omega
      have hnw := (h.blk h0).nw
      unfold NoWrap at hnw
      refine fresh_Z hpre hB (h.blk h0).fresh ?_ (hY _ hq)
      rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
      omega

/-- **The next layer** (1731 to 1661 or 1743). -/
theorem s1731 {k : Nat} (hp : Placed code k)
    (hsk : Spec (Labels.label X86.Code.F.Skip_scalars.sym) SkipScalars.PreImg SkipScalars.Post) : S1731 k := by
  intro m hpre hc i d0 t st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1743)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1731c st.data := mS hpre hX.cb _
  have hmR := (mapR hpre hX.cb.cf.kept).1
  obtain ⟨g0, -, g2, g3, -, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨l, pt, x, pt2, x2, hly, h1, h80, h56, hV2, hT⟩ := hX.ly
  obtain ⟨x7, h7, ht, hsl, htl, hpl, he⟩ := hly.next hX.dp h1
  have hl64 : l < 2 ^ 64 := by have := hX.dp; omega
  have hs64 : stp l < 2 ^ 64 := by omega
  have l80 : E.load 0 80 8 = BitVec.ofNat 64 l := (load_eq (r := 0) rfl hmR (by decide)).trans h80
  have l56 : E.load 0 56 8 = BitVec.ofNat 64 (stp l) := (load_eq (r := 0) rfl hmR (by decide)).trans h56
  have hr14 : (Sym.bin .sub .W64 (.load 0 80 8) (.load 0 56 8)).eval E = BitVec.ofNat 64 (l - stp l) := by
    show BinOp.apply .sub .W64 (E.load 0 80 8) (E.load 0 56 8) = _
    rw [l80, l56, subN hsl hl64]
  ok_split w1731c_ok with kp0 ax0 r140 sp0 rg0 w4800 w4880 w4960 ww0 kp1 ax1 r141 si1 di1 sp1 ra1 rg1 w4801 w4881
    w4961 ww1
  walk_open hp w1731c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- the next layer
    have h := hc1.1
    change (!(CmpOp.apply .eq .W64 (E.load 0 80 8) (E.load 0 56 8))) = true at h
    rw [Bool.not_eq_true', l80, l56] at h
    have hne : l ≠ stp l := fun e => by
      rw [← e] at h
      simp [CmpOp.apply] at h
    have hpos : 0 < l - stp l := Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne hsl (Ne.symm hne))
    have hst1 : 1 ≤ stp l := by rcases stp_cases l with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
    have hle : t + 1 + (l - stp l) ≤ busDepth (szOf m i) := by omega
    have hf1 := frR hm1 hwf ww0 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hlv1 := fw_lv hpre (lim := [(0, 480, 504)]) (by decide) hf1
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
    have hr0 : w1731c.S0.regions[0]? = some 3392 := by rw [rg0]; rfl
    have kwd : ∀ o a, (Sym.load 0 a 8).eval E = word st.data.dmem (R m + BitVec.ofNat 64 a) →
        loadSym w1731c.S0.mem 0 o 8 = .load 0 a 8 → o + 8 ≤ 3392 →
        word st1.data.dmem (R m + BitVec.ofNat 64 o) = word st.data.dmem (R m + BitVec.ofNat 64 a) :=
      fun o a ha hw ho => by rw [Sym.Match.word hm1 hwf hr0 rfl (by omega), hw]; exact ha
    have h32 : word st1.data.dmem (R m + BitVec.ofNat 64 32) = word st.data.dmem (R m + BitVec.ofNat 64 32) :=
      keepW hf1 (by rw [r_off hpre (by omega)]; omega) fun q hq => by
        have := limL_in (lim := [(0, 480, 504)]) (by decide) hq
        rw [r_off hpre (by omega)]
        omega
    exact .done _ (.inl ⟨hpc1, cb_walk hpre hX.cb hm1 hwf ww0 rfl (by decide)
      ((reg_of hm1 sp0).trans (eval_ptr rfl 16)), by omega,
      ⟨l - stp l, pt2, x2, ⟨x7, h7, hpos, hle, hpl, he⟩, (reg_of hm1 r140).trans hr14,
        hT.keep hpre hf1 fun q hq => .inl (by have := limL_in (lim := [(0, 480, 504)]) (by decide) hq; omega),
        hV2.move hpre hX.cb hf1 (fun q hq => by have := limL_in (lim := [(0, 480, 504)]) (by decide) hq; omega)
          (kwd 480 592 (load_eq (r := 0) rfl hmR (by decide)) w4800 (by decide))
          (kwd 488 600 (load_eq (r := 0) rfl hmR (by decide)) w4880 (by decide))
          (kwd 496 608 (load_eq (r := 0) rfl hmR (by decide)) w4960 (by decide)) hk1 hlv1 hbx h32⟩,
      hX.y4, hX.dp, hX.hs.keepF hpre hX.cb (lim := [(0, 480, 504)]) (by decide) hf1 hk1 hlv1 hbx
        (reg_all hm1 kp0 (q := .r12) (by simp))⟩)
  · -- the layers done: `skip_scalars(5)`
    have h := hc1.1
    change (!(CmpOp.apply .eq .W64 (E.load 0 80 8) (E.load 0 56 8))) = false at h
    rw [Bool.not_eq_false', l80, l56] at h
    have heq : l = stp l := by
      have e : BitVec.ofNat 64 l = BitVec.ofNat 64 (stp l) := by
        simpa only [CmpOp.apply, low_W64, beq_iff_eq] using h
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64, Nat.mod_eq_of_lt hs64] at this
      exact this
    have hl0 : l - stp l = 0 := by omega
    have hdone : layers (cIn m i).z 64 (busDepth (szOf m i)) [] x7 = some (pt2, x2) := by
      rw [he, hl0, show 64 - (t + 1) = (62 - t) + 1 by omega, layers_zero]
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp1 (q := .rbx) (by simp)
    have h12 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12 := reg_all hm1 kp1 (q := .r12) (by simp)
    have hr0 : w1731c.S1.regions[0]? = some 3392 := by rw [rg1]; rfl
    have kwd : ∀ o a, (Sym.load 0 a 8).eval E = word st.data.dmem (R m + BitVec.ofNat 64 a) →
        loadSym w1731c.S1.mem 0 o 8 = .load 0 a 8 → o + 8 ≤ 3392 →
        word st1.data.dmem (R m + BitVec.ofNat 64 o) = word st.data.dmem (R m + BitVec.ofNat 64 a) :=
      fun o a ha hw ho => by rw [Sym.Match.word hm1 hwf hr0 rfl (by omega), hw]; exact ha
    refine sk_call hsk hpre hc h0 hX.cb hT (lim := [(0, 8, 16), (0, 480, 504)]) (by decide) hf1 hk1 hm1.df
      ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) ((reg_of hm1 di1).trans (eval_ptr rfl 1232)) (c := 5)
      ((reg_of hm1 si1).trans rfl) (by decide) hpc1 fun st2 hpc2 hB2 hcs hf2 hf12 hk2 hlv2 hok her => ?_
    have hbx2 : st2.data.regs.get64 .rbx = st.data.regs.get64 .rbx := (hcs .rbx rfl).trans hbx
    have hin : ∀ q, (InLim m [(0, 8, 16), (0, 480, 504)] q ∨ SkW m q) →
        (R m).toNat ≤ q.toNat + 60000 ∧ q.toNat < (R m).toNat + 1576 ∧
        ¬((R m).toNat + 16 ≤ q.toNat ∧ q.toNat < (R m).toNat + 480) ∧
        ¬((R m).toNat + 504 ≤ q.toNat ∧ q.toNat < (R m).toNat + 1232) := fun q hq => by
      rcases hq with hq | hq
      · have := inLim_two (m := m) hq
        omega
      · unfold SkW at hq
        omega
    have k12 : ∀ o, 16 ≤ o → o + 8 ≤ 1232 →
        word st2.data.dmem (R m + BitVec.ofNat 64 o) = word st1.data.dmem (R m + BitVec.ofNat 64 o) :=
      fun o h1 h2 => keepW hf12 (by rw [r_off hpre (by omega)]; omega) fun q hq => by
        rw [r_off hpre (by omega)]
        unfold SkW at hq
        omega
    have h32 : word st2.data.dmem (R m + BitVec.ofNat 64 32) = word st.data.dmem (R m + BitVec.ofNat 64 32) :=
      keepW hf2 (by rw [r_off hpre (by omega)]; omega) fun q hq => by
        have := hin q hq
        rw [r_off hpre (by omega)]
        omega
    exact .done _ (.inr ⟨hpc2, hB2, ⟨x7, pt2, x2, h7, hdone,
      hV2.move hpre hX.cb hf2 (fun q hq => by have := hin q hq; omega)
        ((k12 480 (by decide) (by decide)).trans (kwd 480 592 (load_eq (r := 0) rfl hmR (by decide)) w4801 (by decide)))
        ((k12 488 (by decide) (by decide)).trans (kwd 488 600 (load_eq (r := 0) rfl hmR (by decide)) w4881 (by decide)))
        ((k12 496 (by decide) (by decide)).trans (kwd 496 608 (load_eq (r := 0) rfl hmR (by decide)) w4961 (by decide)))
        hk2 hlv2 hbx2 h32, hok, fun hn => by rw [her hn]; decide⟩, hX.y4, hX.dp,
      hX.hs.keep hpre hf2 (fun q hq => by
        have := hin q hq
        exact hlok_stk hpre hX.cb hX.hs (by omega) (by omega)) hk2 (fun q _ => congrFun hlv2 q) hbx2
        ((hcs .r12 rfl).trans h12)⟩)

end

end X86.Pilot.NewCall0CSteps24
