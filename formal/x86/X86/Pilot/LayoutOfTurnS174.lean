module

public import X86.Pilot.LayoutOfTurnS169

/-!
# `cpu::layout::layout_of`: the pulled side's store

From the pulled side's store (174): its `Vec<Coord>` stored in its slot `i`, its length `i + 1`, then the next
flush's head or, after the last flush, the swap (185, `B185`) (`stepT174`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

variable [XHost] [AllocModel]

/-- **After the last flush** (185, `.L54`): every push and pulled side's coordinates. -/
structure B185 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 185)
  fs : FS m t d0 (nFl t) (nFl t) st

/-- Two flush pointers are equal only at equal indices. -/
theorem flA_eq {m : MachineData} (hpre : Pre m) {t a : Nat} (ht : t < 6) (ha : a < nFl t) :
    (flA t a = flA t (nFl t)) → False := by
  intro e
  have hn : nFl t = flN.getD t 0 := rfl
  have hnw : (lab (flL t)).toNat + 456 * nFl t ≤ 2 ^ 64 := hpre.obNw (.fl t) ht
  have hmul : 456 * (a + 1) ≤ 456 * nFl t := Nat.mul_le_mul_left 456 ha
  have e1 := congrArg BitVec.toNat e
  unfold flA at e1
  clear e
  have h1 : (lab (flL t)).toNat + 456 * a < 2 ^ 64 := by omega_only [hnw, hmul]
  have h2 : 456 * nFl t < 2 ^ 64 := by omega_only [hnw, hmul]
  rw [toNat_add_ofNat _ _ h1, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2] at e1
  generalize (lab (flL t)).toNat = L at e1 hnw h1
  generalize nFl t = N at e1 hnw hmul h2
  rcases Nat.lt_or_ge (L + 456 * N) (2 ^ 64) with h3 | h3
  · rw [Nat.mod_eq_of_lt h3] at e1
    omega_only [e1, hmul]
  · have e2 : L + 456 * N = 2 ^ 64 := by omega_only [h3, hnw]
    rw [e2, Nat.mod_self] at e1
    omega_only [e1, e2, hmul]

/-- What the pulled side's store writes: its length word, the slot. -/
def X174 (m : MachineData) (q : BitVec 64) (a : BitVec 64) : Prop :=
  ((F m).toNat + 48 ≤ a.toNat ∧ a.toNat < (F m).toNat + 56) ∨ InRange q 24 a

/-- **The pulled side's store.** -/
theorem stepT174 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {i : Nat}
    (st : MachineState) (h : G2 k m t d0 i st) :
    Eventually stepX (fun s => (i + 1 < nFl t ∧ HD k m t d0 (i + 1) s) ∨ (i + 1 = nFl t ∧ B185 k m t d0 s)) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have ht6 := h.fs.t6
  have hil := h.ilt
  have hk := h.fs.fx.cf.kept
  have hk0 := h.fs.fx.k0
  have hroom := h.room
  have hc0 : capAt st.data.dmem (F m + 32#64) ≠ 0 := by omega
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h.fs.pull.own hc0
  have p4' := p4
  unfold NoWrap at p4'
  have hsm : Mapped st.data.dmem (ptrAt st.data.dmem (F m + 32#64) + BitVec.ofNat 64 (24 * i)) 24 :=
    p3.shift (by omega)
  have hsnN : (ptrAt st.data.dmem (F m + 32#64) + BitVec.ofNat 64 (24 * i)).toNat =
      (ptrAt st.data.dmem (F m + 32#64)).toNat + 24 * i := toNat_add_ofNat _ _ (by omega)
  have hsn : NoWrap (ptrAt st.data.dmem (F m + 32#64) + BitVec.ofNat 64 (24 * i)) 24 := by
    unfold NoWrap; rw [hsnN]; omega
  have hsn' := hsn
  unfold NoWrap at hsn'
  have hsf0 : ∀ j < 24, d0.get? (ptrAt st.data.dmem (F m + 32#64) + BitVec.ofNat 64 (24 * i) +
      BitVec.ofNat 64 j) = none := fun j hj => by rw [off2]; exact p6 _ (by omega)
  obtain ⟨hFm, hFn⟩ := frameM hpre hk
  have hsF : Apart (ptrAt st.data.dmem (F m + 32#64) + BitVec.ofNat 64 (24 * i)) 24 (Fb m) 960 :=
    fresh_ap hsf0 hsn (by omega) (frameM hpre hk0).1 (by omega)
  let E := Env.ofMachine st.data [(Fb m, 960), (ptrAt st.data.dmem (F m + 32#64) + BitVec.ofNat 64 (24 * i), 24)]
    (fun _ => 0) 0
  have hwf : E.WF := by
    have hFn' := hFn
    have hsF' := hsF
    unfold Apart at hsF'
    unfold NoWrap at hFn'
    env_with [⟨hFm, hFn⟩, ⟨hsm, hsn⟩] [g0, g2, g3, g5, hFn', hsn', hsF']
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.fs.rsp, fb16]
  have hr13 : st.data.regs.get64 .r13 = Fb m + BitVec.ofNat 64 176 := by rw [Fb_add]; exact h.fs.r13
  have hr12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 i := h.r12
  have hl56 : E.load 0 56 8 = ptrAt st.data.dmem (F m + 32#64) := by
    rw [load_eq rfl hFm (by omega)]
    unfold PushKit.ptrAt
    rw [off2, ← Fb_add]
  have hal := fb_al hpre
  have hm : Match E U174 st.data := by match_with using [U174] [hrsp, hr13, hr12, hl56] [hal]
  ok_split u174_ok with kp r12' sp r13' w64 s0 s8 s16 ww rg
  have hF0 : ∀ o, o + 8 ≤ 944 → E.load 0 (o + 16) 8 = word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho => by
    rw [load_eq rfl hFm (by omega), Fb_add]
  have tF : ∀ o, o < 944 → (F m + BitVec.ofNat 64 o).toNat = (F m).toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by omega)
  have hfs : ∀ o < 944, ¬InRange (ptrAt st.data.dmem (F m + 32#64) + BitVec.ofNat 64 (24 * i)) 24
      (F m + BitVec.ofNat 64 o) := fun o ho hin => by
    obtain ⟨j, hj, e⟩ := in_off' hin
    have := frame_some hpre hk0 (o := o) (j := 0) (by omega)
    rw [BitVec.add_zero, e, off2, p6 _ (by omega)] at this
    exact absurd this (by decide)
  -- The store, whichever leaf.
  have post : ∀ st1 : MachineState, Match E u174.S0 st1.data →
      FS m t d0 (i + 1) (i + 1) st1 ∧ reg st1.data .rbp = BitVec.ofNat 64 (i + 1) ∧
        reg st1.data .rbx = ptrAt st1.data.dmem (F m + 104#64) ∧ reg st1.data .r14 = flA t (i + 1) ∧
        reg st1.data .r15 = flA t (nFl t) := by
    intro st1 hm1
    have hX1 : SameOutside st.data.dmem st1.data.dmem
        (X174 m (ptrAt st.data.dmem (F m + 32#64) + BitVec.ofNat 64 (24 * i))) :=
      (hm1.sameOutside_within hwf ww).mono fun a ⟨p, hp', b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl <;> simp at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2
        · exact .inl (by omega)
        · exact .inr (by rw [inRange_iff hsn']; omega)
    have hX1f : ∀ o < 944, (o < 48 ∨ 56 ≤ o) →
        ¬X174 m (ptrAt st.data.dmem (F m + 32#64) + BitVec.ofNat 64 (24 * i)) (F m + BitVec.ofNat 64 o) :=
      fun o ho h1 hx => by
        rcases hx with hx | hx
        · rw [tF o ho] at hx; omega
        · exact hfs o ho hx
    have hap : ∀ q ∈ [((0 : Nat), (64 : Nat), (72 : Nat)), (1, 0, 24)], q.1 ≠ 0 →
        ∀ b sz', [(Fb m, 960), (ptrAt st.data.dmem (F m + 32#64) + BitVec.ofNat 64 (24 * i), 24)][q.1]? =
          some (b, sz') → Apart b q.2.2 (Fb m) 960 := by
      intro q hq hne b sz' hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact absurd rfl hne
      · simp at hb; obtain ⟨rfl, rfl⟩ := hb; exact hsF
    have hav : wordsAvoid (wsh (ws m)) 0 960 [(0, 64, 72), (1, 0, 24)] = true :=
      avoid_of (ws_off m) (by decide) (by decide)
    have hav2 : wordsAvoid (wsh (fws m)) 0 960 [(0, 64, 72), (1, 0, 24)] = true := by
      rw [wordsAvoid_wsh, fws_fst]; decide
    have hcf1 : CallFrame m (F m) (ws m) st1.data :=
      cf_unsh (CallFrame.walk (cf_sh h.fs.fx.cf) hm1 hwf ww rfl hav hap)
    have hfw1 : WordsAt st1.data.dmem (F m) (fws m) :=
      of_wsh (WordsAt.walk (wsh_of h.fs.fx.fw) hm1 hwf ww rfl hav2 hap)
    have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq hX1 fun j hj hx => by
      have hwG := hpre.wG
      have hbw := AllocModel.base_nw
      unfold Apart at hwG p5
      unfold NoWrap at hbw
      unfold X174 at hx
      rw [toNat_add_ofNat _ _ (by omega)] at hx
      rcases hx with hx | hx
      · omega
      · rw [inRange_iff hsn', hsnN, toNat_add_ofNat _ _ (by omega)] at hx; omega
    have hfx1 : TFix m t d0 st1 := TFix.step hpre h.fs.fx hcf1 hfw1 hX1 (fun a ha => by
        rcases ha with ha | ha
        · exact .inl (.inl (by rw [inRange_iff (by omega)]; omega))
        · obtain ⟨j, hj, rfl⟩ := in_off' ha
          exact .inl (.inr (.inr (.inr (hsf0 j hj)))))
      (fun j hj => hX1f _ (by omega) (by omega)) (fun q _ => hlv q) (h.fs.fx.kd.trans (hm1.kept hwf))
    have hW1 : ∀ o v, o + 8 ≤ 944 → loadSym u174.S0.mem 0 (o + 16) 8 = v →
        word st1.data.dmem (F m + BitVec.ofNat 64 o) = v.eval E := fun o v ho hv => by
      rw [← Fb_add, hm1.word hwf (r := 0) (sz := 960) (by rw [rg]; rfl) rfl (by omega), hv]
    have hfs1 := h.fs.pullS hX1 (fun a ha => by
        rcases ha with ha | ha
        · exact .inl (win_some hpre (by rw [inRange_iff (by omega)]; omega))
        · exact .inr (.inr (.inr ha)))
      (fun o ho hne j hj hx => by
        simp only [fsW, List.mem_cons, List.not_mem_nil, or_false] at ho
        rw [off2] at hx
        exact hX1f _ (by omega) (by omega) hx)
      (by
        rw [hW1 48 _ (by decide) w64]
        show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 1) = _
        rw [hr12, addN])
      hroom h.el
      (by
        have := hm1.word hwf (r := 1) (sz := 24) (o := 0) (by rw [rg]; rfl) rfl (by omega)
        rw [BitVec.add_zero] at this
        rw [this, s0]
        exact hF0 80 (by omega))
      (by
        rw [hm1.word hwf (r := 1) (sz := 24) (o := 8) (by rw [rg]; rfl) rfl (by omega), s8, off2 (F m) 80 8]
        exact hF0 88 (by omega))
      (by
        rw [hm1.word hwf (r := 1) (sz := 24) (o := 16) (by rw [rg]; rfl) rfl (by omega), s16, off2 (F m) 80 16]
        exact hF0 96 (by omega))
      (fun q _ => hlv q) (hm1.kept hwf) hfx1 (((reg_of hm1 sp).trans (eval_ptr rfl 16)).trans (fb16 m))
      (((reg_of hm1 r13').trans (eval_ptr rfl 176)).trans (Fb_add m 160))
    refine ⟨hfs1, (reg_all hm1 kp (q := .rbp) (by simp)).trans h.rbp, ?_,
      (reg_all hm1 kp (q := .r14) (by simp)).trans h.r14, (reg_all hm1 kp (q := .r15) (by simp)).trans h.r15⟩
    refine (reg_all hm1 kp (q := .rbx) (by simp)).trans (h.rbx.trans ?_)
    unfold PushKit.ptrAt
    rw [off2]
    exact (hX1.word fun j hj => by rw [off2]; exact hX1f _ (by omega) (by omega)).symm
  have hr14 : st.data.regs.get64 .r14 = flA t (i + 1) := h.r14
  have hr15 : st.data.regs.get64 .r15 = flA t (nFl t) := h.r15
  walk_open hp u174 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hc : (SBool.not (SBool.cmp .eq .W64 (.reg .r14) (.reg .r15))).eval E = true := hc1.of_mem (by simp)
    have e : (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .r14) (st.data.regs.get64 .r15))) = true := hc
    rw [hr14, hr15] at e
    have hlt : i + 1 < nFl t := by
      rcases Nat.lt_or_ge (i + 1) (nFl t) with h1 | h1
      · exact h1
      · have e1 : i + 1 = nFl t := by omega
        rw [e1] at e
        simp [CmpOp.apply] at e
    obtain ⟨hfs1, hbp, hbx, h14, h15⟩ := post st1 hm1
    exact .done _ (.inl ⟨hlt, hpc1, hlt, hfs1, hbp, hbx, h14, h15⟩)
  · have hc : (SBool.not (SBool.cmp .eq .W64 (.reg .r14) (.reg .r15))).eval E = false := hc1.of_mem (by simp)
    have e : (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .r14) (st.data.regs.get64 .r15))) = false := hc
    rw [hr14, hr15] at e
    have heq : i + 1 = nFl t := by
      rcases Nat.lt_or_ge (i + 1) (nFl t) with h1 | h1
      · exfalso
        refine flA_eq hpre ht6 h1 ?_
        simpa [CmpOp.apply] using e
      · omega
    obtain ⟨hfs1, -⟩ := post st1 hm1
    exact .done _ (.inr ⟨heq, hpc1, by rw [← heq]; exact hfs1⟩)

end

end X86.Pilot.LayoutOf
