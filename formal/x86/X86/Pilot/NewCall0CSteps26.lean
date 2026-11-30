module

public import X86.Pilot.NewCall0CGo
public import X86.Pilot.NewCall0CSteps25
import all X86.Pilot.NewCall0CW1661
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the bus's layers, the challenges' vector grown (1697)

`s1697`: the vector's length against its capacity; below it, 1705; full, the challenge to R15, R13 and `grow_one`
(`go_call`), back at 1703 with a larger block. `HL.blocks`, `VF.blocks`: `HL` and a vector through a change that
misses their frame words and keeps their blocks (not `Kept`: the old block may go). `gw_out`: `GW` misses the frame
but the stack below 16 and the header's 16 bytes.
-/

namespace X86.Pilot.NewCall0CSteps26

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1661 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12
  X86.Pilot.NewCall0CSteps17 X86.Pilot.NewCall0CSteps21 X86.Pilot.NewCall0CSteps23 X86.Pilot.PushKit
  X86.Pilot.NewCall0CGo

@[expose] public section

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **`HL` through a change** missing its frame words, its two blocks kept. -/
theorem _root_.X86.Pilot.NewCall0CCuts.HL.blocks (hpre : Pre m) {st st' : MachineState} (h : HL m i d0 st)
    {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem Y)
    (hY : ∀ q, Y q → ¬((R m).toNat + 32 ≤ q.toNat ∧ q.toNat < (R m).toNat + 48 ∨ (R m).toNat + 48 ≤ q.toNat ∧
      q.toNat < (R m).toNat + 56 ∨ (R m).toNat + 64 ≤ q.toNat ∧ q.toNat < (R m).toNat + 80 ∨
      (R m).toNat + 96 ≤ q.toNat ∧ q.toNat < (R m).toNat + 104))
    (hr : FB d0 st'.data.dmem (st.data.regs.get64 .rbx) 48 ∧
      ∀ q, Y q → ¬InRange (st.data.regs.get64 .rbx) 48 q)
    (hh : FB d0 st'.data.dmem (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48 ∧
      ∀ q, Y q → ¬InRange (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48 q)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (h12 : st'.data.regs.get64 .r12 = st.data.regs.get64 .r12) : HL m i d0 st' := by
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  have kf : ∀ {p : BitVec 64}, FB d0 st.data.dmem p 48 → (∀ q, Y q → ¬InRange p 48 q) → ∀ o, o + 8 ≤ 48 →
      word st'.data.dmem (p + BitVec.ofNat 64 o) = word st.data.dmem (p + BitVec.ofNat 64 o) := by
    intro p hF hp o ho
    have hnw := hF.nw
    unfold NoWrap at hnw
    refine Cfg.keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q hq => ?_
    have hn := hp q hq
    rw [toNat_add_ofNat _ _ (by omega)]
    refine Classical.byContradiction fun hc => hn ?_
    rw [inRange_iff hnw]
    omega
  have kw : ∀ o, (32 ≤ o ∧ o + 8 ≤ 48 ∨ 48 ≤ o ∧ o + 8 ≤ 56 ∨ 64 ≤ o ∧ o + 8 ≤ 80 ∨ 96 ≤ o ∧ o + 8 ≤ 104) →
      word st'.data.dmem (R m + BitVec.ofNat 64 o) = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o ho => Cfg.keepW hf (by rw [r_off hpre (by omega)]; omega) fun q hq => by
      have := hY q hq
      rw [r_off hpre (by omega)]
      omega
  have h32 := kw 32 (by decide)
  refine ⟨h12.trans h.r12, h.l8, h.hi0, h.rt, h.pw, h.lm, h.lb, h.ck, h.sl, fun k hk => ?_,
    by rw [hbx]; exact hr.1, by rw [h32]; exact hh.1, by rw [hbx, h32]; exact h.ap, fun k hk => ?_,
    (kw 48 (by decide)).trans h.w48, (kw 96 (by decide)).trans h.w96, (kw 64 (by decide)).trans h.w64,
    (kw 72 (by decide)).trans h.w72, (kw 40 (by decide)).trans h.w40⟩
  · rw [hbx, kf h.blk hr.2 (8 * k) (by omega)]
    exact h.rw k hk
  · rw [h32, kf h.hb hh.2 (8 * k) (by omega)]
    exact h.hw k hk

/-- **A vector through a change** missing its header and the heights' pointer, its block kept. -/
theorem _root_.X86.Pilot.NewCall0CCuts.VF.blocks (hpre : Pre m) {o : Nat} (ho : o + 24 ≤ 3392) {xs : List E}
    {st st' : MachineState} (h : VF m d0 o xs st) {Y : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem Y)
    (hY : ∀ q, Y q → ¬((R m).toNat + o ≤ q.toNat ∧ q.toNat < (R m).toNat + o + 24) ∧
      ¬((R m).toNat + 32 ≤ q.toNat ∧ q.toNat < (R m).toNat + 40))
    (hb : capAt st.data.dmem (vA m o) ≠ 0 →
      FB d0 st'.data.dmem (ptrAt st.data.dmem (vA m o)) (capAt st.data.dmem (vA m o) * 16) ∧
        ∀ q, Y q → ¬InRange (ptrAt st.data.dmem (vA m o)) (capAt st.data.dmem (vA m o) * 16) q)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx) : VF m d0 o xs st' := by
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  obtain ⟨hc, hp, hn⟩ := hdr_keep hpre ho hf fun q hq => (hY q hq).1
  have h32 : word st'.data.dmem (R m + BitVec.ofNat 64 32) = word st.data.dmem (R m + BitVec.ofNat 64 32) :=
    Cfg.keepW hf (by rw [r_off hpre (by omega)]; omega) fun q hq => by
      have := (hY q hq).2
      rw [r_off hpre (by omega)]
      omega
  refine ⟨⟨by rw [hn]; exact h.len, by rw [hc]; exact h.le, by rw [hc]; exact h.cap, fun h0 => ?_, fun h0 => ?_,
    fun h0 => ?_, fun h0 => ?_⟩, ?_⟩
  · rw [hc] at h0 ⊢
    rw [hp]
    exact (hb h0).1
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
    · exact h.el
    · have hle := h.le
      have h0 : capAt st.data.dmem (vA m o) ≠ 0 := by
        intro e
        rw [e] at hle
        have : xs.length = 0 := by omega
        rw [this] at hj
        omega
      have hnw := (h.blk h0).nw
      unfold NoWrap at hnw
      refine (hb h0).2 _ hq ?_
      rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
      omega

/-- **`GW` against the frame**: below 16, the header's 16 bytes or outside. -/
theorem gw_out [XHost] (hpre : Pre m) {st : MachineState} (hB : CB m i d0 st) {xs : List E}
    (hV : VF m d0 592 xs st) {p : BitVec 64} {n : Nat} (hp : ∀ j < n, d0.get? (p + BitVec.ofNat 64 j) = none)
    {q : BitVec 64}
    (hq : GW m (ptrAt st.data.dmem (vA m 592)) (blkAt st.data.dmem (vA m 592) 16) p n q) :
    q.toNat < (R m).toNat + 16 ∨ ((R m).toNat + 592 ≤ q.toNat ∧ q.toNat < (R m).toNat + 608) ∨
      q.toNat < (R m).toNat ∨ (R m).toNat + 3392 ≤ q.toNat := by
  obtain ⟨g0, -, g2, g3, -, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  rcases hq with hq | hq | hq | hq | hq
  · exact .inl hq.2
  · exact .inr (.inl hq)
  · unfold blkAt at hq
    split at hq
    · exact absurd hq PushLoopKit.not_in0
    · next h0 => exact .inr (.inr (fresh_out hpre hB (hV.blk h0).fresh hq))
  · exact .inr (.inr (fresh_out hpre hB hp hq))
  · have kG := hpre.kG
    unfold Apart at kG
    have hbn := base_nw (self := ‹AllocModel›)
    unfold NoWrap at hbn
    rw [inRange_iff hbn] at hq
    exact .inr (.inr (by omega))

variable [XHost]

/-- **The vector's room** (1697 to 1705, or `grow_one` and 1703). -/
theorem s1697 {k : Nat} (hp : Placed code k)
    (hg : Spec (Labels.label X86.Code.F.Grow_one_12.sym) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16)) : S1697 k := by
  intro m hpre hc i d0 ts st hm0 hX
  obtain ⟨t, s⟩ := ts
  dsimp only at hX ⊢
  obtain ⟨g0, -, g2, g3, -, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1703)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1697c st.data := mS hpre hX.cb _
  have hmR := (mapR hpre hX.cb.cf.kept).1
  obtain ⟨l, pt, x, r, y, hin, h14, hbp, hV2, hT, hch⟩ := hX.ly
  have hlen : ((smps s y).1 ++ r.1).length = r.1.length + s := by
    rw [List.length_append, smps_len]
    omega
  have hle := hV2.le
  rw [hlen] at hle
  have hc16 := hV2.cap
  have l592 : E.load 0 592 8 = word st.data.dmem (vA m 592) := load_eq (r := 0) rfl hmR (by decide)
  ok_split w1697c_ok with kp0 sp0 mem0 rg0 kp1 di1 r131 r151 sp1 ra1 rg1 ww1
  walk_open hp w1697c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- room: 1705
    have h := hc1.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rbp) (E.load 0 592 8))) = true at h
    rw [Bool.not_eq_true', hbp, l592] at h
    have hne : r.1.length + s ≠ capAt st.data.dmem (vA m 592) := fun e => by
      have e' : BitVec.ofNat 64 (r.1.length + s) = word st.data.dmem (vA m 592) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact e
      rw [e'] at h
      simp [CmpOp.apply] at h
    have he := hm1.dmem_eq hwf mem0
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
    exact .done _ (.inr ⟨hpc1, cb_dmem hX.cb he hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16)), hX.lt,
      ⟨l, pt, x, r, y, hin.same he hbx, (reg_all hm1 kp0 (q := .r14) (by simp)).trans h14,
        (reg_all hm1 kp0 (q := .rbp) (by simp)).trans hbp, hV2.same he hbx,
        by rw [he]; exact Nat.lt_of_le_of_ne hle hne, by rw [he]; exact hT,
        by rw [reg_all hm1 kp0 (q := .rax) (by simp), reg_all hm1 kp0 (q := .rdx) (by simp)]; exact hch⟩,
      hX.y4, hX.dp, hX.hs.same he hbx (reg_all hm1 kp0 (q := .r12) (by simp))⟩)
  · -- full: `grow_one`, 1703
    have h := hc1.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rbp) (E.load 0 592 8))) = false at h
    rw [Bool.not_eq_false', hbp, l592] at h
    have heq : r.1.length + s = capAt st.data.dmem (vA m 592) := by
      have e : BitVec.ofNat 64 (r.1.length + s) = word st.data.dmem (vA m 592) := by
        simpa only [CmpOp.apply, low_W64, beq_iff_eq] using h
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    obtain ⟨hA, h2, h3, h4, h80, h56, h104, hV4, hva⟩ := hin
    have hcap : capAt st.data.dmem (vA m 592) ≤ 1024 := by
      obtain ⟨x7, -, -, htl, hpl, -⟩ := hA
      have hr1 := rsc_length h2
      have hl2 : stp l ≤ 2 := by rcases stp_cases l with ⟨e1, -⟩ | ⟨e1, -⟩ <;> omega
      have hd := hX.dp
      omega
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hbx1 : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp1 (q := .rbx) (by simp)
    have h121 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12 := reg_all hm1 kp1 (q := .r12) (by simp)
    refine go_call hg hpre hX.cb hV2 (by rw [hlen]; exact heq) hcap hf1 (hm1.kept hwf) hm1.df
      ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) ((reg_of hm1 di1).trans (eval_ptr rfl 592)) hpc1
      fun st2 hpc2 hB2 hcs hF2 hblk hFn hnz hlt hc2 hl2 hel2 => ?_
    have hbx : st2.data.regs.get64 .rbx = st.data.regs.get64 .rbx := (hcs .rbx rfl).trans hbx1
    have hgo := fun q hq => gw_out hpre hX.cb hV2 hFn.fresh (q := q) hq
    have kw : ∀ o, 16 ≤ o → o + 8 ≤ 3392 → (o + 8 ≤ 592 ∨ 608 ≤ o) →
        word st2.data.dmem (R m + BitVec.ofNat 64 o) = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
      fun o h1 h2 h3 => keepW hF2 (by rw [r_off hpre (by omega)]; omega) fun q hq => by
        have := hgo q hq
        rw [r_off hpre (by omega)]
        omega
    have bR := hblk _ _ hX.hs.blk fun h0 => (hV2.apR h0).symm
    have bH := hblk _ _ hX.hs.hb fun h0 => (hV2.apH h0).symm
    have hs2 : HL m i d0 st2 := hX.hs.blocks hpre hF2 (fun q hq => by have := hgo q hq; omega) ⟨bR.1, bR.2.1⟩
      ⟨bH.1, bH.2.1⟩ hbx ((hcs .r12 rfl).trans h121)
    have hV4' : VF m d0 480 pt st2 := hV4.blocks hpre (by decide) hF2 (fun q hq => by have := hgo q hq; omega)
      (fun h0 => ⟨(hblk _ _ (hV4.blk h0) (hva h0)).1, (hblk _ _ (hV4.blk h0) (hva h0)).2.1⟩) hbx
    obtain ⟨c4, p4, -⟩ := hdr_keep hpre (o := 480) (by decide) hF2 fun q hq => by have := hgo q hq; omega
    have hva' : VA m 480 592 st2 := fun h0 _ => by
      rw [c4] at h0 ⊢
      rw [p4]
      exact (hblk _ _ (hV4.blk h0) (hva h0)).2.2
    have hV2' : VF m d0 592 ((smps s y).1 ++ r.1) st2 :=
      ⟨⟨hl2, Nat.le_of_lt hlt, by omega, fun _ => hFn, fun _ => hnz, fun _ => by rw [hbx]; exact bR.2.2.symm,
        fun _ => by rw [kw 32 (by decide) (by decide) (by decide)]; exact bH.2.2.symm⟩, hel2⟩
    have e15 : st2.data.regs.get64 .r15 = st.data.regs.get64 .rax := (hcs .r15 rfl).trans (reg_of hm1 r151)
    have e13 : st2.data.regs.get64 .r13 = st.data.regs.get64 .rdx := (hcs .r13 rfl).trans (reg_of hm1 r131)
    exact .done _ (.inl ⟨hpc2, hB2, hX.lt,
      ⟨l, pt, x, r, y, ⟨hA, h2, h3, h4, (kw 80 (by decide) (by decide) (by decide)).trans h80,
        (kw 56 (by decide) (by decide) (by decide)).trans h56, (kw 104 (by decide) (by decide) (by decide)).trans h104,
        hV4', hva'⟩, (hcs .r14 rfl).trans ((reg_all hm1 kp1 (q := .r14) (by simp)).trans h14),
        (hcs .rbp rfl).trans ((reg_all hm1 kp1 (q := .rbp) (by simp)).trans hbp), hV2', by rw [← hlen]; exact hlt,
        hT.keep hpre hF2 fun q hq => by have := hgo q hq; omega,
        by rw [e15, e13]; exact hch⟩,
      hX.y4, hX.dp, hs2⟩)

end

end X86.Pilot.NewCall0CSteps26
