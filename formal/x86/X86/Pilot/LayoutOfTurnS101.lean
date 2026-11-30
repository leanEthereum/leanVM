module

public import X86.Pilot.LayoutOfTurnS94
public import X86.Pilot.LayoutOfTurnDefs3

/-!
# `cpu::layout::layout_of`: a flush's pull entries copied

Back from `memcpy`: the flush's two pull entries (64 bytes from 384) copied to frame 160 (`stepT101`, to `PL i 0`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

/-- Equal words read as equal bytes. -/
theorem bytes_of_wordsN {d d' : DataMem} {p p' : BitVec 64} {W : Nat} (hm : Mapped d p (8 * W))
    (hm' : Mapped d' p' (8 * W))
    (hw : ∀ w < W, word d' (p' + BitVec.ofNat 64 (8 * w)) = word d (p + BitVec.ofNat 64 (8 * w))) :
    ∀ i < 8 * W, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) := by
  intro i hi
  have e : i = 8 * (i / 8) + i % 8 := by omega
  rw [e, add_ofNat_add, add_ofNat_add, get?_of_word (hm'.shift (by omega)) (by omega),
    get?_of_word (hm.shift (by omega)) (by omega), hw _ (by omega)]

variable [XHost] [AllocModel]

/-- **A flush's pull entries copied.** -/
theorem stepT101 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {i : Nat}
    (st : MachineState) (h : MC k m t d0 i st) : Eventually stepX (PL k m t d0 i 0) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have ht6 := h.fs.t6
  have hil := h.ilt
  have hk := h.fs.fx.cf.kept
  obtain ⟨hFm, hFn⟩ := frameM hpre hk
  have hlm : Mapped st.data.dmem (flA t i) 456 := by
    have := flMap hpre hk ht6 hil (o := 0) (n := 456) (by omega); rwa [BitVec.add_zero] at this
  obtain ⟨hln, hla⟩ := flNw hpre ht6 hil (o := 0) (n := 456) (by omega) (by decide)
  rw [BitVec.add_zero] at hln hla
  have hfw : Apart (lab (flL t)) (456 * flN.getD t 0) (W m) (wN + 8) := hpre.obW (.fl t) ht6
  have hil' : 456 * (i + 1) ≤ 456 * flN.getD t 0 := Nat.mul_le_mul_left 456 hil
  have hFn' := hFn
  have hln' := hln
  unfold Apart at hfw
  unfold NoWrap at hFn' hln'
  let E := Env.ofMachine st.data [(Fb m, 960), (flA t i, 456)] (fun _ => 0) (Host.addrOf (k + 107)).toBitVec
  have hwf : E.WF := by env_with [⟨hFm, hFn⟩, ⟨hlm, hln⟩] [hfw, hil', hla, g0, g2, g3, g5, hFn', hln']
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.fs.rsp, fb16]
  have hr13 : st.data.regs.get64 .r13 = Fb m + BitVec.ofNat 64 176 := by rw [Fb_add]; exact h.fs.r13
  have hr12 : st.data.regs.get64 .r12 = flA t i := h.r12
  have hal := fb_al hpre
  have hm : Match E T101 st.data := by
    match_with using [T101] [hrsp, hr13] [hal]
  walk_open hp t101 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split t101_ok with a1kp a1ax a1cx a1sp a1r13 a1w a1ww a1rg
  have hfx1 : TFix m t d0 st1 := TFix.walkR hpre h.fs.fx rfl hm1 hwf a1ww (by decide)
    (by simp [wordsAvoid, wsh, ws]) (by simp [wordsAvoid, wsh, fws]; intro x hx; omega) (by decide)
  have f1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
  have hXw : ∀ a : BitVec 64, (∃ p ∈ [((0 : Nat), (176 : Nat), (240 : Nat))], (Fb m).toNat + p.2.1 ≤ a.toNat ∧
      a.toNat < (Fb m).toNat + p.2.2) → (F m).toNat + 160 ≤ a.toNat ∧ a.toNat < (F m).toNat + 224 :=
    fun a ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      simp only at h1 h2
      omega
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold NoWrap at hwn
  have hfs1 : FS m t d0 i i st1 := h.fs.keep f1 (fun a ha => by
      have := hXw a ha
      exact .inl (win_some hpre (by rw [inRange_iff (by omega)]; omega)))
    (fun o ho j hj hx => by
      have := hXw _ hx
      have hoo : (o + 8 ≤ 160 ∨ 344 ≤ o) ∧ o ≤ 360 := by
        simp only [fsW, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      rw [off2, toNat_add_ofNat _ _ (by omega)] at this
      omega)
    (fun q _ => MallocKit.live_eq f1 (fun j hj hx => by
      have := hXw _ hx
      have hwG := hpre.wG
      have hbw := AllocModel.base_nw
      unfold Apart at hwG
      unfold NoWrap at hbw
      rw [toNat_add_ofNat _ _ (by omega)] at this
      omega) q) hfx1
    (((reg_of hm1 a1sp).trans (eval_ptr rfl 16)).trans (fb16 m))
    (((reg_of hm1 a1r13).trans (eval_ptr rfl 176)).trans (Fb_add m 160))
  have hfr : SameOutside m.dmem st.data.dmem (Wr m) := (h.fs.fx.bd.fr.trans h.fs.fx.fr).mono fun a ha =>
    ha.elim id fun hx => (miss_Xk hpre h.fs.fx.bd h.fs.fx.k0 a hx).2.2.2
  have hob : ∀ b < 456, st.data.dmem.get? (flA t i + BitVec.ofNat 64 b) = m.dmem.get? (flA t i + BitVec.ofNat 64 b) :=
    fun b hb => by
      obtain ⟨ee, hl⟩ := fl_in hil (o := b) (n := 1) (by omega)
      rw [ee]
      exact ob_get hpre hfr (hpre.obMap (.fl t) ht6) (hpre.obNw (.fl t) ht6) (hpre.obW (.fl t) ht6)
        (hpre.obG (.fl t) ht6) (hpre.obO (.fl t) ht6) (456 * i + b) (by omega)
  have hp112 : ptrAt st1.data.dmem (F m + 104#64) = ptrAt st.data.dmem (F m + 104#64) := by
    unfold PushKit.ptrAt; rw [off2]
    exact f1.word fun j hj hx => by
      have := hXw _ hx
      rw [off2, toNat_add_ofNat _ _ (by omega)] at this
      omega
  refine .done _ ⟨hpc1, hil, by decide, hfs1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun b hb => ?_, fun s hs b hb => ?_⟩
  · exact (reg_all hm1 a1kp (q := .rbp) (by simp)).trans h.rbp
  · exact ((reg_all hm1 a1kp (q := .rbx) (by simp)).trans h.rbx).trans hp112.symm
  · exact (reg_all hm1 a1kp (q := .r12) (by simp)).trans h.r12
  · exact (reg_all hm1 a1kp (q := .r14) (by simp)).trans h.r14
  · exact (reg_all hm1 a1kp (q := .r15) (by simp)).trans h.r15
  · exact reg_of hm1 a1cx
  · exact reg_of hm1 a1ax
  · have hm160 : Mapped st1.data.dmem (F m + BitVec.ofNat 64 160) (8 * 8) := by
      have := (frameM hpre hfx1.cf.kept).1.shift (o := 176) (n' := 64) (by omega)
      rwa [Fb_add] at this
    have hs384 : Mapped st.data.dmem (flA t i + BitVec.ofNat 64 384) (8 * 8) := hlm.shift (by omega)
    have := bytes_of_wordsN hs384 hm160 (fun w hw => by
      rw [off2, ← Fb_add, hm1.word hwf (r := 0) (sz := 960) (by rw [a1rg]; rfl) rfl (by omega),
        show 160 + 8 * w + 16 = 176 + 8 * w by omega]
      have hq := List.all_eq_true.mp a1w w (List.mem_range.mpr hw)
      rw [beq_iff_eq] at hq
      rw [hq, off2]
      exact load_eq rfl hlm (by omega)) b hb
    rw [← off2, this, off2, hob _ (by omega)]
  · have hs' : 504 + 24 * s + b = 504 + (24 * s + b) := by omega
    rw [hs', ← off2, f1 _ fun hx => by
      have := hXw _ hx
      rw [off2, toNat_add_ofNat _ _ (by omega)] at this
      omega, off2, h.cp _ (by omega)]
    show _ = m.dmem.get? (flA t i + BitVec.ofNat 64 (24 * s) + BitVec.ofNat 64 b)
    rw [off2]

end

end X86.Pilot.LayoutOf
