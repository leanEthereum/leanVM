module

public import X86.Pilot.LayoutOfTurnDefs4
public import X86.Pilot.LayoutOfTurnS107c

/-!
# `cpu::layout::layout_of`: the push side's store, the walk

From the push side's store (146) to the pulled side's `from_iter` (`walk146`): the push side's `Vec<Coord>` stored in
its slot `i`, its length word `i + 1`, the iterator over the frame's slots at 504.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

variable [XHost] [AllocModel]

/-- What the store's walk writes: below the frame, the length word, the iterator, the slot. -/
def X146 (m : MachineData) (q : BitVec 64) (a : BitVec 64) : Prop :=
  ((F m).toNat - 8 ≤ a.toNat ∧ a.toNat < (F m).toNat) ∨
    ((F m).toNat + 120 ≤ a.toNat ∧ a.toNat < (F m).toNat + 128) ∨
    ((F m).toNat + 144 ≤ a.toNat ∧ a.toNat < (F m).toNat + 168) ∨ InRange q 24 a

/-- **The push side's store, the walk** to the pulled side's `from_iter`. -/
theorem walk146 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {i : Nat}
    (st : MachineState) (h : ST k m t d0 i st) {Q : MachineState → Prop}
    (cont : ∀ st1 (env : Env), Stop.Ok env k st1 (.call fiL 169) →
      TFix m t d0 st1 → rspOf st1.data = F m - 8#64 → reg st1.data .rdi = F m + 80#64 →
      reg st1.data .rsi = F m + 144#64 →
      word st1.data.dmem (F m + 144#64) = F m + 504#64 →
      word st1.data.dmem (F m + 152#64) = F m + 504#64 + BitVec.ofNat 64 (24 * (flOf m t i).len) →
      word st1.data.dmem (F m + 160#64) = F m + 136#64 →
      word st1.data.dmem (F m + 120#64) = BitVec.ofNat 64 (i + 1) →
      SameOutside st.data.dmem st1.data.dmem (X146 m (ptrAt st.data.dmem (F m + 104#64) + BitVec.ofNat 64 (24 * i))) →
      (∀ o, o = 0 ∨ o = 8 ∨ o = 16 → word st1.data.dmem (ptrAt st.data.dmem (F m + 104#64) +
        BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) = word st.data.dmem (F m + BitVec.ofNat 64 (80 + o))) →
      Kept st.data.dmem st1.data.dmem → (∀ q, live st1.data.dmem q = live st.data.dmem q) →
      reg st1.data .rbp = BitVec.ofNat 64 (i + 1) →
      (∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], reg st1.data q = reg st.data q) →
      Eventually stepX Q st1) : Eventually stepX Q st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have ht6 := h.fs.t6
  have hil := h.ilt
  have hk := h.fs.fx.cf.kept
  have hk0 := h.fs.fx.k0
  have hroom := h.room
  obtain ⟨hpl, hpush, hlw, hl16, -, -⟩ := hpre.fl t ht6 i hil
  have hc0 : capAt st.data.dmem (F m + 104#64) ≠ 0 := by omega
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h.fs.push.own hc0
  have p4' := p4
  unfold NoWrap at p4'
  have hsm : Mapped st.data.dmem (ptrAt st.data.dmem (F m + 104#64) + BitVec.ofNat 64 (24 * i)) 24 :=
    p3.shift (by omega)
  have hsnN : (ptrAt st.data.dmem (F m + 104#64) + BitVec.ofNat 64 (24 * i)).toNat =
      (ptrAt st.data.dmem (F m + 104#64)).toNat + 24 * i := toNat_add_ofNat _ _ (by omega)
  have hsn : NoWrap (ptrAt st.data.dmem (F m + 104#64) + BitVec.ofNat 64 (24 * i)) 24 := by
    unfold NoWrap; rw [hsnN]; omega
  have hsf0 : ∀ j < 24, d0.get? (ptrAt st.data.dmem (F m + 104#64) + BitVec.ofNat 64 (24 * i) +
      BitVec.ofNat 64 j) = none := fun j hj => by rw [off2]; exact p6 _ (by omega)
  obtain ⟨hFm, hFn⟩ := frameM hpre hk
  have hsF : Apart (ptrAt st.data.dmem (F m + 104#64) + BitVec.ofNat 64 (24 * i)) 24 (Fb m) 960 :=
    fresh_ap hsf0 hsn (by omega) (frameM hpre hk0).1 (by omega)
  have hlm0 : Mapped d0 (flA t i) 456 := by
    have := flMap hpre hk0 ht6 hil (o := 0) (n := 456) (by omega); rwa [BitVec.add_zero] at this
  have hsL : Apart (ptrAt st.data.dmem (F m + 104#64) + BitVec.ofNat 64 (24 * i)) 24 (flA t i) 456 :=
    fresh_ap hsf0 hsn (by omega) hlm0 (by omega)
  have hlm : Mapped st.data.dmem (flA t i) 456 := by
    have := flMap hpre hk ht6 hil (o := 0) (n := 456) (by omega); rwa [BitVec.add_zero] at this
  obtain ⟨hln, hla⟩ := flNw hpre ht6 hil (o := 0) (n := 456) (by omega) (by decide)
  rw [BitVec.add_zero] at hln hla
  have hfw : Apart (lab (flL t)) (456 * flN.getD t 0) (W m) (wN + 8) := hpre.obW (.fl t) ht6
  have hil' : 456 * (i + 1) ≤ 456 * flN.getD t 0 := Nat.mul_le_mul_left 456 hil
  have hsn' := hsn
  unfold NoWrap at hsn'
  let E := Env.ofMachine st.data [(Fb m, 960), (ptrAt st.data.dmem (F m + 104#64) + BitVec.ofNat 64 (24 * i), 24),
    (flA t i, 456)] (fun _ => 0) (Host.addrOf (k + 169)).toBitVec
  have hwf : E.WF := by
    have hFn' := hFn
    have hln' := hln
    have hsF' := hsF
    have hsL' := hsL
    unfold Apart at hfw hsF' hsL'
    unfold NoWrap at hFn' hln'
    env_with [⟨hFm, hFn⟩, ⟨hsm, hsn⟩, ⟨hlm, hln⟩] [hfw, hil', hla, g0, g2, g3, g5, hFn', hln', hsn', hsF', hsL']
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.fs.rsp, fb16]
  have hr13 : st.data.regs.get64 .r13 = Fb m + BitVec.ofNat 64 176 := by rw [Fb_add]; exact h.fs.r13
  have hrbx : st.data.regs.get64 .rbx = ptrAt st.data.dmem (F m + 104#64) := h.rbx
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 i := h.rbp
  have hr12 : st.data.regs.get64 .r12 = flA t i := h.r12
  have hal := fb_al hpre
  have hm : Match E U146 st.data := by match_with using [U146] [hrsp, hr13, hrbx, hrbp, hr12] [hal]
  have hfr : SameOutside m.dmem st.data.dmem (Wr m) := (h.fs.fx.bd.fr.trans h.fs.fx.fr).mono fun a ha =>
    ha.elim id fun hx => (miss_Xk hpre h.fs.fx.bd h.fs.fx.k0 a hx).2.2.2
  have hnwr : ∀ b < 456, ¬Wr m (flA t i + BitVec.ofNat 64 b) := fun b hb hx => by
    obtain ⟨ee, hl⟩ := fl_in hil (o := b) (n := 1) (by omega)
    rw [ee] at hx
    have hnwo := hpre.obNw (.fl t) ht6
    rcases hx with hx | hx | hx | hx
    · exact not_inRange_of_apart (hpre.obO (.fl t) ht6) hnwo hpre.oNw (by omega) hx
    · exact not_inRange_of_apart ((hpre.obW (.fl t) ht6).mono (Nat.le_refl _) (by omega)) hnwo
        (hpre.wNw.mono (by omega)) (by omega) hx
    · exact not_inRange_of_apart (hpre.obG (.fl t) ht6) hnwo AllocModel.base_nw (by omega) hx
    · have := hpre.obMap (.fl t) ht6 (456 * i + b) (by omega); rw [hx] at this; exact absurd this (by decide)
  have hlen : E.load 2 448 8 = BitVec.ofNat 64 (flOf m t i).len := by
    rw [load_eq (r := 2) rfl hlm (by omega), ← hlw]
    exact hfr.word fun j hj => by rw [off2]; exact hnwr (448 + j) (by omega)
  have hbw := AllocModel.base_nw
  unfold NoWrap at hbw
  walk_open hp u146 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have hc : (SBool.not (SBool.cmp .ult .W64 (.load 2 448 8) (.lit 17))).eval E = true := hc1.of_mem (by simp)
    have e : (!(CmpOp.apply .ult .W64 (E.load 2 448 8) (BitVec.ofNat 64 17))) = true := hc
    rw [hlen, ultN, lt64 (by omega), lt64 (by omega)] at e
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at e
    omega
  ok_split u146_ok with kp bp di si sp r13 ra w176 w160 w168 w136 s0 s8 s16 ww rg
  have hX1 : SameOutside st.data.dmem st1.data.dmem
      (X146 m (ptrAt st.data.dmem (F m + 104#64) + BitVec.ofNat 64 (24 * i))) :=
    (hm1.sameOutside_within hwf ww).mono fun a ⟨p, hp', b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl <;> simp at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2
      · exact .inl (by omega)
      · exact .inr (.inl (by omega))
      · exact .inr (.inr (.inl (by omega)))
      · exact .inr (.inr (.inr (by rw [inRange_iff hsn']; omega)))
  have hav : wordsAvoid (wsh (ws m)) 0 960 [(0, 8, 16), (0, 136, 144), (0, 160, 184), (1, 0, 24)] = true :=
    avoid_of (ws_off m) (by decide) (by decide)
  have hav2 : wordsAvoid (wsh (fws m)) 0 960 [(0, 8, 16), (0, 136, 144), (0, 160, 184), (1, 0, 24)] = true := by
    rw [wordsAvoid_wsh, fws_fst]; decide
  have hap : ∀ q ∈ [((0 : Nat), (8 : Nat), (16 : Nat)), (0, 136, 144), (0, 160, 184), (1, 0, 24)], q.1 ≠ 0 →
      ∀ b sz', [(Fb m, 960), (ptrAt st.data.dmem (F m + 104#64) + BitVec.ofNat 64 (24 * i), 24),
        (flA t i, 456)][q.1]? = some (b, sz') → Apart b q.2.2 (Fb m) 960 := by
    intro q hq hne b sz' hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact absurd rfl hne
    · simp at hb; obtain ⟨rfl, rfl⟩ := hb; exact hsF
  have hcf1 : CallFrame m (F m) (ws m) st1.data := cf_unsh (CallFrame.walk (cf_sh h.fs.fx.cf) hm1 hwf ww rfl hav hap)
  have hfw1 : WordsAt st1.data.dmem (F m) (fws m) :=
    of_wsh (WordsAt.walk (wsh_of h.fs.fx.fw) hm1 hwf ww rfl hav2 hap)
  have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq hX1 fun j hj hx => by
    have hwG := hpre.wG
    unfold Apart at hwG p5
    unfold X146 at hx
    rw [toNat_add_ofNat _ _ (by omega)] at hx
    rcases hx with hx | hx | hx | hx
    · omega
    · omega
    · omega
    · rw [inRange_iff hsn', hsnN, toNat_add_ofNat _ _ (by omega)] at hx; omega
  have hfx1 : TFix m t d0 st1 := TFix.step hpre h.fs.fx hcf1 hfw1 hX1 (fun a ha => by
      rcases ha with ha | ha | ha | ha
      · exact .inl (.inl (by rw [inRange_iff (by omega)]; omega))
      · exact .inl (.inl (by rw [inRange_iff (by omega)]; omega))
      · exact .inl (.inl (by rw [inRange_iff (by omega)]; omega))
      · obtain ⟨j, hj, rfl⟩ := in_off' ha
        exact .inl (.inr (.inr (.inr (hsf0 j hj)))))
    (fun j hj hx => by
      rw [X146, toNat_add_ofNat _ _ (by omega)] at hx
      rcases hx with hx | hx | hx | hx
      · omega
      · omega
      · omega
      · have hsF' := hsF
        unfold Apart at hsF'
        rw [inRange_iff hsn', hsnN, toNat_add_ofNat (F m) _ (by omega)] at hx; omega)
    (fun q _ => hlv q) (h.fs.fx.kd.trans (hm1.kept hwf))
  have hsp1 : rspOf st1.data = F m - 8#64 := ((reg_of hm1 sp).trans (eval_ptr rfl 8)).trans (fb8 hpre)
  have hdi1 : reg st1.data .rdi = F m + 80#64 := ((reg_of hm1 di).trans (eval_ptr rfl 96)).trans (Fb_add m 80)
  have hsi1 : reg st1.data .rsi = F m + 144#64 := ((reg_of hm1 si).trans (eval_ptr rfl 160)).trans (Fb_add m 144)
  have hW1 : ∀ o v, o + 8 ≤ 944 → loadSym u146.S1.mem 0 (o + 16) 8 = v →
      word st1.data.dmem (F m + BitVec.ofNat 64 o) = v.eval E := fun o v ho hv => by
    rw [← Fb_add, hm1.word hwf (r := 0) (sz := 960) (by rw [rg]; rfl) rfl (by omega), hv]
  have hF0 : ∀ o, o + 8 ≤ 944 → E.load 0 (o + 16) 8 = word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho => by
    rw [load_eq rfl hFm (by omega), Fb_add]
  have e16 : (Sym.ptr 0 16).eval E = F m := (eval_ptr rfl 16).trans (fb16 m)
  have w152 : word st1.data.dmem (F m + 152#64) = F m + 504#64 + BitVec.ofNat 64 (24 * (flOf m t i).len) := by
    rw [hW1 152 _ (by decide) w168]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 504) (BinOp.apply .add .W64 ((Sym.ptr 0 16).eval E)
      (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.load 2 448 8) (BinOp.apply .mul .W64 (E.load 2 448 8)
        (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8))) = _
    rw [e16, hlen, mulN, addN, mulN]
    unfold BinOp.apply
    simp only [low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega
  refine cont st1 E hpc1 hfx1 hsp1 hdi1 hsi1 ((hW1 144 _ (by decide) w160).trans ((eval_ptr rfl 520).trans
    (Fb_add m 504))) w152 ((hW1 160 _ (by decide) w176).trans ((eval_ptr rfl 152).trans (Fb_add m 136))) ?_ hX1
    (fun o ho => ?_) (hm1.kept hwf) hlv ?_ fun q hq => ?_
  · rw [hW1 120 _ (by decide) w136]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 1) = _
    rw [hrbp, addN]
  · rcases ho with rfl | rfl | rfl
    · rw [hm1.word hwf (r := 1) (sz := 24) (by rw [rg]; rfl) rfl (by omega), s0]
      exact hF0 80 (by omega)
    · rw [hm1.word hwf (r := 1) (sz := 24) (by rw [rg]; rfl) rfl (by omega), s8]
      exact hF0 88 (by omega)
    · rw [hm1.word hwf (r := 1) (sz := 24) (by rw [rg]; rfl) rfl (by omega), s16]
      exact hF0 96 (by omega)
  · refine (reg_of hm1 bp).trans ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 1) = _
    rw [hrbp, addN]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact reg_all hm1 kp (by simp)
    · exact reg_all hm1 kp (by simp)
    · exact ((reg_of hm1 r13).trans (eval_ptr rfl 176)).trans hr13.symm
    · exact reg_all hm1 kp (by simp)
    · exact reg_all hm1 kp (by simp)

end

end X86.Pilot.LayoutOf
