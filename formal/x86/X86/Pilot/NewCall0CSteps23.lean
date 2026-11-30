module

public import X86.Pilot.NewCall0CSteps22
import all X86.Pilot.NewCall0CW1661
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the bus's layers, the old point freed (1727)

`s1727`: the old point's block freed when its capacity is nonzero (`fc_call'`, `free`'s own frame `FFr`: the block,
the registry, the stack below the frame's 16). `HL.free`, `VF.free`: `HL` and a vector through such a `free` of a
block apart from theirs.
-/

namespace X86.Pilot.NewCall0CSteps23

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1661 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12
  X86.Pilot.NewCall0CSteps17 X86.Pilot.NewCall0CSteps21

@[expose] public section

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- A `free(p)`'s frame from a walk writing the return slot: the block, the registry, the stack below 16. -/
def FFr (m : MachineData) (p : BitVec 64) (N : Nat) (q : BitVec 64) : Prop :=
  InRange p N q ∨ InRange base size q ∨ ((Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 16)

omit [AllocModel] [XHost] in
theorem apart_nin {a b q : BitVec 64} {n n' : Nat} (hA : Apart a n b n') (ha : NoWrap a n) (hb : NoWrap b n')
    (h1 : InRange a n q) : ¬InRange b n' q := fun h2 => by
  unfold Apart at hA
  unfold NoWrap at ha hb
  rw [inRange_iff ha] at h1
  rw [inRange_iff hb] at h2
  omega

omit [XHost] in
/-- **Not in a block** fresh since the head and apart from the freed one. -/
theorem ffr_nin (hpre : Pre m) {st : MachineState} (hB : CB m i d0 st) {d : DataMem} {p p' q : BitVec 64}
    {N n : Nat} (hp : NoWrap p N) (hF : FB d0 d p' n) (hap : Apart p N p' n) (hq : FFr m p N q) :
    ¬InRange p' n q := by
  rcases hq with hq | hq | hq
  · exact apart_nin hap hp hF.nw hq
  · exact nin_blk hpre hB hF (.inr (.inl hq))
  · exact nin_blk hpre hB hF (.inl ⟨hq.1, by omega⟩)

omit [XHost] in
/-- **`FFr` is outside the frame from 16**. -/
theorem ffr_fr (hpre : Pre m) {p q : BitVec 64} {N : Nat} (hq : FFr m p N q) :
    InRange p N q ∨ q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat := by
  obtain ⟨g0, -, g2, g3, -, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  rcases hq with hq | hq | hq
  · exact .inl hq
  · have kG := hpre.kG
    have hbn := base_nw (self := ‹AllocModel›)
    unfold Apart at kG
    unfold NoWrap at hbn
    rw [inRange_iff hbn] at hq
    exact .inr (by omega)
  · exact .inr (.inl hq.2)

omit [XHost] in
/-- **`HL` through a `free`** of a block apart from the rows' and the heights'. -/
theorem _root_.X86.Pilot.NewCall0CCuts.HL.free (hpre : Pre m) {st st' : MachineState} (hB : CB m i d0 st)
    (h : HL m i d0 st) {p : BitVec 64} {N : Nat} (hp : FB d0 st.data.dmem p N)
    (hapR : Apart p N (st.data.regs.get64 .rbx) 48)
    (hapH : Apart p N (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48)
    (hf : SameOutside st.data.dmem st'.data.dmem (FFr m p N))
    (hs : ∀ q, ¬InRange p N q → (st.data.dmem.get? q).isSome → (st'.data.dmem.get? q).isSome)
    (hlv : ∀ q, q ≠ p → live st'.data.dmem q = live st.data.dmem q)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (h12 : st'.data.regs.get64 .r12 = st.data.regs.get64 .r12) : HL m i d0 st' := by
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  have hfc : SameOutside st.data.dmem st'.data.dmem
      fun q => InRange p N q ∨ q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat :=
    hf.mono fun q hq => ffr_fr hpre hq
  have kw : ∀ o, 16 ≤ o → o + 8 ≤ 3392 →
      word st'.data.dmem (R m + BitVec.ofNat 64 o) = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => fw_free hpre hB hp.fresh hfc h1 h2
  have kf : ∀ {b : BitVec 64}, FB d0 st.data.dmem b 48 → Apart p N b 48 → ∀ o, o + 8 ≤ 48 →
      word st'.data.dmem (b + BitVec.ofNat 64 o) = word st.data.dmem (b + BitVec.ofNat 64 o) := by
    intro b hF ha o ho
    have hnw := hF.nw
    unfold NoWrap at hnw
    refine Cfg.keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q hq => ?_
    have hn := ffr_nin hpre hB hp.nw hF ha hq
    rw [toNat_add_ofNat _ _ (by omega)]
    refine Classical.byContradiction fun hc => hn ?_
    rw [inRange_iff hnw]
    omega
  have h32 := kw 32 (by decide) (by decide)
  refine ⟨h12.trans h.r12, h.l8, h.hi0, h.rt, h.pw, h.lm, h.lb, h.ck, h.sl, fun k hk => ?_,
    by rw [hbx]; exact fb_free h.blk hp hapR.symm hs hlv, by rw [h32]; exact fb_free h.hb hp hapH.symm hs hlv,
    by rw [hbx, h32]; exact h.ap, fun k hk => ?_, (kw 48 (by decide) (by decide)).trans h.w48,
    (kw 96 (by decide) (by decide)).trans h.w96, (kw 64 (by decide) (by decide)).trans h.w64,
    (kw 72 (by decide) (by decide)).trans h.w72, (kw 40 (by decide) (by decide)).trans h.w40⟩
  · rw [hbx, kf h.blk hapR (8 * k) (by omega)]
    exact h.rw k hk
  · rw [h32, kf h.hb hapH (8 * k) (by omega)]
    exact h.hw k hk

omit [XHost] in
/-- **A vector through a `free`** of a block apart from its own. -/
theorem _root_.X86.Pilot.NewCall0CCuts.VF.free (hpre : Pre m) {st st' : MachineState} (hB : CB m i d0 st) {o : Nat}
    (ho : o = 480 ∨ o = 592) {xs : List E} (h : VF m d0 o xs st) {p : BitVec 64} {N : Nat}
    (hp : FB d0 st.data.dmem p N)
    (hap : PushKit.capAt st.data.dmem (vA m o) ≠ 0 →
      Apart p N (PushKit.ptrAt st.data.dmem (vA m o)) (PushKit.capAt st.data.dmem (vA m o) * 16))
    (hf : SameOutside st.data.dmem st'.data.dmem (FFr m p N))
    (hs : ∀ q, ¬InRange p N q → (st.data.dmem.get? q).isSome → (st'.data.dmem.get? q).isSome)
    (hlv : ∀ q, q ≠ p → live st'.data.dmem q = live st.data.dmem q)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx) : VF m d0 o xs st' := by
  have hfc : SameOutside st.data.dmem st'.data.dmem
      fun q => InRange p N q ∨ q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat :=
    hf.mono fun q hq => ffr_fr hpre hq
  have hH : VH m d0 o xs.length st' := h.toVH.free hpre hB ho hp (fun h0 => (hap h0).symm) hfc hs hlv hbx
  have hpt : PushKit.ptrAt st'.data.dmem (vA m o) = PushKit.ptrAt st.data.dmem (vA m o) := by
    rw [ptr_w, ptr_w, fw_free hpre hB hp.fresh hfc (by omega) (by omega)]
  refine ⟨hH, ?_⟩
  rw [hpt, PushKit.elems_keep hf fun j hj hq => ?_]
  · exact h.el
  · have hle := h.le
    have h0 : PushKit.capAt st.data.dmem (vA m o) ≠ 0 := by
      intro e
      rw [e] at hle
      have : xs.length = 0 := by omega
      rw [this] at hj
      omega
    have hnw := (h.blk h0).nw
    unfold NoWrap at hnw
    refine ffr_nin hpre hB hp.nw (h.blk h0) (hap h0) hq ?_
    rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
    omega

/-- **The old point's free** (1727 to 1731). -/
theorem s1727 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) : S1727 k := by
  intro m hpre hc i d0 t st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1731)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1727c st.data := mS hpre hX.cb _
  have hmR := (mapR hpre hX.cb.cf.kept).1
  obtain ⟨g0, -, g2, g3, -, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨l, pt, x, pt2, x2, hly, h1, h80, h56, hV, hV2, hva, hT⟩ := hX.ly
  ok_split w1727c_ok with kp0 sp0 mem0 rg0 kp1 di1 sp1 ra1 rg1 ww1
  walk_open hp w1727c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- capacity zero
    have he := hm1.dmem_eq hwf mem0
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
    exact .done _ ⟨hpc1, cb_dmem hX.cb he hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16)), hX.lt,
      ⟨l, pt, x, pt2, x2, hly, h1, by rw [he]; exact h80, by rw [he]; exact h56, hV2.same he hbx,
        by rw [he]; exact hT⟩, hX.y4, hX.dp, hX.hs.same he hbx (reg_all hm1 kp0 (q := .r12) (by simp))⟩
  · have h := hc1.1
    change CmpOp.apply .eq .W64 (E.load 0 480 8) (BitVec.ofNat 64 0) = false at h
    rw [load_eq (r := 0) rfl hmR (by decide)] at h
    have hc0 := cap_ne h
    have hF := hV.blk hc0
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hlv1 := fw_lv hpre (lim := [(0, 8, 16)]) (by decide) hf1
    have hbx1 : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp1 (q := .rbx) (by simp)
    have h121 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12 := reg_all hm1 kp1 (q := .r12) (by simp)
    refine fc_call' hfree hpre hX.cb (lim := [(0, 8, 16)]) (by decide) hF (hf1.mono fun _ h => .inl h) hk1 hm1.df
      ((reg_of hm1 sp1).trans (eval_ptr rfl 8))
      ((reg_of hm1 di1).trans ((load_eq (r := 0) rfl hmR (by decide)).trans ptr_w.symm)) hpc1
      fun st2 hpc2 hB2 hcs hfr hs hlv => ?_
    have hf : SameOutside st.data.dmem st2.data.dmem
        (FFr m (PushKit.ptrAt st.data.dmem (vA m 480)) (PushKit.capAt st.data.dmem (vA m 480) * 16)) :=
      (hf1.trans hfr).mono fun q h => by
        rcases h with h | h | h | h
        · have := inLim1 h
          exact .inr (.inr ⟨by omega, this.2⟩)
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨h.1, by omega⟩)
    have hs' : ∀ q, ¬InRange (PushKit.ptrAt st.data.dmem (vA m 480)) (PushKit.capAt st.data.dmem (vA m 480) * 16) q →
        (st.data.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome := fun q h1 h2 => hs q h1 (hk1 q h2)
    have hlv' : ∀ q, q ≠ PushKit.ptrAt st.data.dmem (vA m 480) → live st2.data.dmem q = live st.data.dmem q :=
      fun q h => (hlv q h).trans (congrFun hlv1 q)
    have hbx2 : st2.data.regs.get64 .rbx = st.data.regs.get64 .rbx := (hcs .rbx rfl).trans hbx1
    have hfc := hf.mono fun q hq => ffr_fr hpre hq
    have kw : ∀ o, 16 ≤ o → o + 8 ≤ 3392 → word st2.data.dmem (vA m o) = word st.data.dmem (vA m o) :=
      fun o h1 h2 => fw_free hpre hX.cb hF.fresh hfc h1 h2
    exact .done _ ⟨hpc2, hB2, hX.lt, ⟨l, pt, x, pt2, x2, hly, h1, (kw 80 (by decide) (by decide)).trans h80,
      (kw 56 (by decide) (by decide)).trans h56,
      hV2.free hpre hX.cb (by decide) hF (fun h0 => hva hc0 h0) hf hs' hlv' hbx2,
      hT.keep hpre hf fun q hq => by
        rcases ffr_fr hpre hq with h | h | h
        · have := fresh_Z hpre hX.cb hF.fresh h
          omega
        · omega
        · omega⟩, hX.y4, hX.dp,
      hX.hs.free hpre hX.cb hF (hV.apR hc0) (hV.apH hc0) hf hs' hlv' hbx2 ((hcs .r12 rfl).trans h121)⟩

end

end X86.Pilot.NewCall0CSteps23
