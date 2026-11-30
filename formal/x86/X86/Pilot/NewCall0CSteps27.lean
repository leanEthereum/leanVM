module

public import X86.Pilot.NewCall0CMm
import all X86.Pilot.NewCall0CW1661
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the bus's layers, room for the challenge (1705)

`s1705`: the slot `s` (R15); below the length, `memmove` the slots from `s` one up (`mm_call`) and 1717 with slot `s`
repeated (`ins_elems`); at the length (the sumcheck's challenges empty), 1719 with slot `s` as it is. `VH.keepB`: a
header through writes missing it and the heights' pointer, the memory kept.
-/

namespace X86.Pilot.NewCall0CSteps27

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1661 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12
  X86.Pilot.NewCall0CSteps17 X86.Pilot.NewCall0CSteps21 X86.Pilot.NewCall0CSteps23 X86.Pilot.PushKit
  X86.Pilot.NewCall0CMm

@[expose] public section

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A vector's header through a change** missing it and the heights' pointer, the memory kept. -/
theorem _root_.X86.Pilot.NewCall0CCuts.VH.keepB (hpre : Pre m) {o n : Nat} (ho : o + 24 ≤ 3392)
    {st st' : MachineState} (h : VH m d0 o n st) {Y : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem Y)
    (hY : ∀ q, Y q → ¬((R m).toNat + o ≤ q.toNat ∧ q.toNat < (R m).toNat + o + 24) ∧
      ¬((R m).toNat + 32 ≤ q.toNat ∧ q.toNat < (R m).toNat + 40))
    (hk : Kept st.data.dmem st'.data.dmem) (hlv : live st'.data.dmem = live st.data.dmem)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx) : VH m d0 o n st' := by
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  obtain ⟨hc, hp, hn⟩ := hdr_keep hpre ho hf fun q hq => (hY q hq).1
  have h32 : word st'.data.dmem (R m + BitVec.ofNat 64 32) = word st.data.dmem (R m + BitVec.ofNat 64 32) :=
    Cfg.keepW hf (by rw [r_off hpre (by omega)]; omega) fun q hq => by
      have := (hY q hq).2
      rw [r_off hpre (by omega)]
      omega
  refine ⟨by rw [hn]; exact h.len, by rw [hc]; exact h.le, by rw [hc]; exact h.cap, fun h0 => ?_, fun h0 => ?_,
    fun h0 => ?_, fun h0 => ?_⟩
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

variable [XHost]

/-- **Room for the challenge** (1705 to 1717 or 1719). -/
theorem s1705 {k : Nat} (hp : Placed code k)
    (hmv : Spec (Labels.label X86.Code.F.Memmove.sym) Memmove.Pre Memmove.Post) (htop : LTop) : S1705 k := by
  intro m hpre hc i d0 ts st hm0 hX
  obtain ⟨t, s⟩ := ts
  dsimp only at hX ⊢
  obtain ⟨g0, -, g2, g3, -, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1717)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1705c st.data := mS hpre hX.cb _
  have hmR := (mapR hpre hX.cb.cf.kept).1
  obtain ⟨l, pt, x, r, y, hin, h14, hbp, hV2, hcap, hT, hch⟩ := hX.ly
  have hlen : ((smps s y).1 ++ r.1).length = r.1.length + s := by
    rw [List.length_append, smps_len]
    omega
  have hc16 := hV2.cap
  have hH : VH m d0 592 (r.1.length + s) st := by
    have := hV2.toVH
    rw [hlen] at this
    exact this
  have l600 : E.load 0 600 8 = ptrAt st.data.dmem (vA m 592) :=
    (load_eq (r := 0) rfl hmR (by decide)).trans ptr_w.symm
  have hr15 : (Sym.bin .add .W64 (.load 0 600 8) (.bin .shl .W64 (.reg .r14) (.lit 4))).eval E =
      ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (16 * s) := by
    show BinOp.apply .add .W64 (E.load 0 600 8) (BinOp.apply .shl .W64 (st.data.regs.get64 .r14)
      (BitVec.ofNat 64 4)) = _
    rw [l600, h14, slot_eval]
  ok_split w1705c_ok with kp0 r150 sp0 mem0 rg0 kp1 dx1 si1 di1 r131 r151 sp1 ra1 rg1 w881 ww1
  walk_open hp w1705c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- the challenges empty: 1719
    have h := hc1.1
    change (!(CmpOp.apply .ult .W64 (st.data.regs.get64 .r14) (st.data.regs.get64 .rbp))) = true at h
    rw [Bool.not_eq_true', h14, hbp, ult_ofNat (by omega) (by omega)] at h
    have hr0 : r.1 = [] := List.eq_nil_of_length_eq_zero (by have := of_decide_eq_false h; omega)
    have he := hm1.dmem_eq hwf mem0
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
    have hel0 : elems st.data.dmem (ptrAt st.data.dmem (vA m 592)) 2 (r.1.length + s + 1) =
        ews ((smps s y).1 ++
          (word st.data.dmem (ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (8 * (2 * s + 0))),
            word st.data.dmem (ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (8 * (2 * s + 1)))) :: r.1) := by
      have e := hV2.el
      rw [hr0, List.append_nil, smps_len] at e
      rw [hr0, List.length_nil, Nat.zero_add]
      unfold elems at e ⊢
      rw [List.range_succ, List.map_append, e]
      unfold ews
      rw [List.map_append]
      rfl
    exact .done _ (.inr ⟨hpc1, cb_dmem hX.cb he hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16)), hX.lt,
      ⟨l, pt, x, r, y, _, hin.same he hbx, (reg_all hm1 kp0 (q := .r14) (by simp)).trans h14,
        (reg_all hm1 kp0 (q := .rbp) (by simp)).trans hbp, hH.same he hbx, by rw [he]; exact hcap,
        by rw [he]; exact hel0, by rw [he]; exact (reg_of hm1 r150).trans hr15, by rw [he]; exact hT,
        by rw [reg_all hm1 kp0 (q := .rax) (by simp), reg_all hm1 kp0 (q := .rdx) (by simp)]; exact hch⟩,
      hX.y4, hX.dp, hX.hs.same he hbx (reg_all hm1 kp0 (q := .r12) (by simp))⟩)
  · -- `memmove` one slot up: 1717
    have h := hc1.1
    change (!(CmpOp.apply .ult .W64 (st.data.regs.get64 .r14) (st.data.regs.get64 .rbp))) = false at h
    rw [Bool.not_eq_false', h14, hbp, ult_ofNat (by omega) (by omega)] at h
    have hsn : s < r.1.length + s := of_decide_eq_true h
    obtain ⟨b, B, hrB⟩ : ∃ b B, r.1 = b :: B := by
      cases e : r.1 with
      | nil => rw [e] at hsn; simp at hsn
      | cons b B => exact ⟨b, B, rfl⟩
    obtain ⟨hA, h2, h3, h4, h80, h56, h104, hV4, hva⟩ := hin
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hbx1 : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp1 (q := .rbx) (by simp)
    have h121 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12 := reg_all hm1 kp1 (q := .r12) (by simp)
    have hrdi : reg st1.data .rdi = ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (16 * s + 16) := by
      refine (reg_of hm1 di1).trans ?_
      show BinOp.apply .add .W64 ((Sym.bin .add .W64 (.load 0 600 8) (.bin .shl .W64 (.reg .r14) (.lit 4))).eval E)
        (BitVec.ofNat 64 16) = _
      rw [hr15]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hrdx : reg st1.data .rdx = BitVec.ofNat 64 (16 * (r.1.length + s - s)) := by
      refine (reg_of hm1 dx1).trans ((load_eq (r := 0) rfl hmR (by decide)).trans (h104.trans ?_))
      rw [Nat.add_sub_cancel]
    have h88 : word st1.data.dmem (R m + BitVec.ofNat 64 88) = st.data.regs.get64 .rdx := by
      have hr0 : w1705c.S1.regions[0]? = some 3392 := by rw [rg1]; rfl
      rw [Sym.Match.word hm1 hwf hr0 rfl (by decide), w881]
      rfl
    refine mm_call hmv htop hpre hX.cb hH hsn hcap hf1 (hm1.kept hwf) hm1.df
      ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) hrdi ((reg_of hm1 si1).trans hr15) hrdx hpc1
      fun st2 hpc2 hB2 hcs hf2 hf12 hk2 hlv2 hmv2 => ?_
    have hc0 : capAt st.data.dmem (vA m 592) ≠ 0 := by omega
    have fb := hH.blk hc0
    have hnw := fb.nw
    unfold NoWrap at hnw
    have hsub : ∀ q, InRange (ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (16 * s + 16))
        (16 * (r.1.length + s - s)) q →
        InRange (ptrAt st.data.dmem (vA m 592)) (capAt st.data.dmem (vA m 592) * 16) q :=
      fun q hq => sub_in hnw (by omega) hq
    -- a byte the change writes: the frame's 8..16 or 88..96, the red zone, or the vector's block
    have hY : ∀ q, (InLim m [(0, 8, 16), (0, 88, 96)] q ∨
        ((R m).toNat ≤ q.toNat + 32 ∧ q.toNat < (R m).toNat + 8) ∨
        InRange (ptrAt st.data.dmem (vA m 592) + BitVec.ofNat 64 (16 * s + 16)) (16 * (r.1.length + s - s)) q) →
        ((R m).toNat ≤ q.toNat + 32 ∧ q.toNat < (R m).toNat + 16 ∨
          (R m).toNat + 88 ≤ q.toNat ∧ q.toNat < (R m).toNat + 96) ∨
        InRange (ptrAt st.data.dmem (vA m 592)) (capAt st.data.dmem (vA m 592) * 16) q := fun q hq => by
      rcases hq with hq | hq | hq
      · rcases inLim_two hq with hq | hq
        · exact .inl (.inl ⟨by omega, hq.2⟩)
        · exact .inl (.inr hq)
      · exact .inl (.inl ⟨hq.1, by omega⟩)
      · exact .inr (hsub q hq)
    have hfo : ∀ q, InRange (ptrAt st.data.dmem (vA m 592)) (capAt st.data.dmem (vA m 592) * 16) q →
        q.toNat < (R m).toNat ∨ (R m).toNat + 3392 ≤ q.toNat := fun q hq => fresh_out hpre hX.cb fb.fresh hq
    have kw : ∀ o, 16 ≤ o → o + 8 ≤ 3392 → (o + 8 ≤ 88 ∨ 96 ≤ o) →
        word st2.data.dmem (R m + BitVec.ofNat 64 o) = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
      fun o h1 h2 h3 => keepW hf2 (by rw [r_off hpre (by omega)]; omega) fun q hq => by
        rw [r_off hpre (by omega)]
        rcases hY q hq with hq | hq
        · omega
        · have := hfo q hq
          omega
    obtain ⟨c2, p2, -⟩ := hdr_keep hpre (o := 592) (by decide) hf2 fun q hq => by
      rcases hY q hq with hq | hq
      · omega
      · have := hfo q hq
        omega
    have hbx : st2.data.regs.get64 .rbx = st.data.regs.get64 .rbx := (hcs .rbx rfl).trans hbx1
    have hH2 : VH m d0 592 (r.1.length + s) st2 := hH.keepB hpre (by decide) hf2 (fun q hq => by
      rcases hY q hq with hq | hq
      · omega
      · have := hfo q hq
        exact ⟨by omega, by omega⟩) hk2 hlv2 hbx
    -- the block's words: below slot `s + 1` kept, above it the ones below
    have hwk : ∀ j ≤ s, PushKit.elem st2.data.dmem (ptrAt st.data.dmem (vA m 592)) 2 j =
        PushKit.elem st.data.dmem (ptrAt st.data.dmem (vA m 592)) 2 j := fun j hj => by
      unfold PushKit.elem
      refine List.map_congr_left fun a ha => ?_
      have ha' := List.mem_range.mp ha
      refine keepW hf2 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q hq => ?_
      rw [toNat_add_ofNat _ _ (by omega)]
      rcases hq with hq | hq | hq
      · rcases inLim_two hq with hq | hq <;>
        · refine Classical.byContradiction fun hc' => ?_
          have hi : InRange (ptrAt st.data.dmem (vA m 592)) (capAt st.data.dmem (vA m 592) * 16) q := by
            rw [inRange_iff hnw]
            omega
          have := hfo q hi
          omega
      · refine Classical.byContradiction fun hc' => ?_
        have hi : InRange (ptrAt st.data.dmem (vA m 592)) (capAt st.data.dmem (vA m 592) * 16) q := by
          rw [inRange_iff hnw]
          omega
        exact fresh_Z hpre hX.cb fb.fresh hi ⟨by omega, by omega⟩
      · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hq
        omega
    have hwm : ∀ j, s < j → j ≤ r.1.length + s → PushKit.elem st2.data.dmem (ptrAt st.data.dmem (vA m 592)) 2 j =
        PushKit.elem st.data.dmem (ptrAt st.data.dmem (vA m 592)) 2 (j - 1) := fun j hj1 hj2 => by
      unfold PushKit.elem
      refine List.map_congr_left fun a ha => ?_
      have ha' := List.mem_range.mp ha
      have e := hmv2 (16 * (j - 1 - s) + 8 * a) (by omega)
      rw [show 16 * s + 16 + (16 * (j - 1 - s) + 8 * a) = 8 * (2 * j + a) by omega,
        show 16 * s + (16 * (j - 1 - s) + 8 * a) = 8 * (2 * (j - 1) + a) by omega] at e
      exact e
    have hL : elems st.data.dmem (ptrAt st.data.dmem (vA m 592)) 2 (r.1.length + s) =
        ews ((smps s y).1 ++ b :: B) := by
      have e := hV2.el
      rw [hlen] at e
      rw [e, hrB]
    have hel2 : elems st2.data.dmem (ptrAt st2.data.dmem (vA m 592)) 2 (r.1.length + s + 1) =
        ews ((smps s y).1 ++ b :: r.1) := by
      rw [p2]
      calc elems st2.data.dmem (ptrAt st.data.dmem (vA m 592)) 2 (r.1.length + s + 1)
          = ews ((smps s y).1 ++ b :: b :: B) := ins_elems hL (smps_len s y) hwk hwm
        _ = ews ((smps s y).1 ++ b :: r.1) := by rw [hrB]
    have hVa : VF m d0 480 pt st2 := hV4.keep hpre (by decide) hf2 (fun q hq => by
      rcases hY q hq with hq' | hq'
      · refine ⟨by omega, by omega, fun h0 hi => ?_⟩
        exact fresh_Z hpre hX.cb (hV4.blk h0).fresh hi ⟨by omega, by omega⟩
      · have := hfo q hq'
        exact ⟨by omega, by omega, fun h0 hi => apart_nin (hva h0 hc0).symm fb.nw (hV4.blk h0).nw hq' hi⟩) hk2
      (fun q _ => congrFun hlv2 q) hbx
    have hva2 : VA m 480 592 st2 := hva.keep hpre (by decide) (by decide) hf2 fun q hq => by
      rcases hY q hq with hq | hq
      · omega
      · have := hfo q hq
        omega
    have hs2 : HL m i d0 st2 := hX.hs.keep hpre hf2 (fun q hq => by
      rcases hY q hq with hq' | hq'
      · exact hlok_stk hpre hX.cb hX.hs (by omega) (by omega)
      · have := hfo q hq'
        exact ⟨apart_nin (hH.apR hc0) fb.nw hX.hs.blk.nw hq', apart_nin (hH.apH hc0) fb.nw hX.hs.hb.nw hq',
          by omega⟩) hk2 (fun q _ => congrFun hlv2 q) hbx ((hcs .r12 rfl).trans h121)
    have e15 : st2.data.regs.get64 .r15 = ptrAt st2.data.dmem (vA m 592) + BitVec.ofNat 64 (16 * s) := by
      rw [p2]
      exact (hcs .r15 rfl).trans ((reg_of hm1 r151).trans hr15)
    have e13 : st2.data.regs.get64 .r13 = st.data.regs.get64 .rax := (hcs .r13 rfl).trans (reg_of hm1 r131)
    have e88 : word st2.data.dmem (vA m 88) = st.data.regs.get64 .rdx := by
      refine (keepW hf12 (by unfold vA; rw [r_off hpre (by omega)]; omega) fun q hq => ?_).trans h88
      unfold vA
      rw [r_off hpre (by omega)]
      rcases hq with hq | hq
      · omega
      · have := hfo q (hsub q hq)
        omega
    exact .done _ (.inl ⟨hpc2, hB2, hX.lt,
      ⟨l, pt, x, r, y, b, ⟨hA, h2, h3, h4, (kw 80 (by decide) (by decide) (by decide)).trans h80,
        (kw 56 (by decide) (by decide) (by decide)).trans h56,
        (kw 104 (by decide) (by decide) (by decide)).trans h104, hVa, hva2⟩,
        (hcs .r14 rfl).trans ((reg_all hm1 kp1 (q := .r14) (by simp)).trans h14),
        (hcs .rbp rfl).trans ((reg_all hm1 kp1 (q := .rbp) (by simp)).trans hbp), hH2, by rw [c2]; exact hcap,
        hel2, e15, hT.keep hpre hf2 fun q hq => by
          rcases hY q hq with hq | hq
          · omega
          · have := hfo q hq
            omega,
        by rw [e13, e88]; exact hch⟩,
      hX.y4, hX.dp, hs2⟩)

end

end X86.Pilot.NewCall0CSteps27
