module

public import X86.Pilot.LayoutOfFinFree
import all X86.Pilot.LayoutOfFinWalks
import all X86.Pilot.LayoutOfFinWalks2

/-!
# `cpu::layout::layout_of`: the last two `free`s

The committed vector's buffer freed (`stepD473`, to `D478`), the kappas' block freed (`stepD478`, to `D483`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfFinWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

variable [XHost] [AllocModel]

/-- **The committed vector's buffer freed.** -/
theorem stepD473 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) {d0 : DataMem} {q cb : BitVec 64} {cc : Nat} {pb : BitVec 64}
    (st : MachineState) (h : D473 k m d0 q cb cc pb st) : Eventually (stepX) (D478 k m d0 q pb) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hb := h.db
  have hk := hb.ke.cf.kept
  have hk0 := hb.ke.k0
  have hcv := h.cv
  have hcc : 94 ≤ cc := by have := hcv.le; rw [cmt_len] at this; exact this
  have hc0 : cc ≠ 0 := by omega
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hcv.own hc0
  let E := Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) (Host.addrOf (k + 478)).toBitVec
  have hwf : E.WF := wf0 hpre hk
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.rsp, fb16]
  have hal := fb_al hpre
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  have l160 : (E.load 0 160 8).toNat = cc := by
    rw [ld0 hpre hk (o := 144) (by omega)]; exact h.w144
  walk_open hp f473 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have hc : CmpOp.apply .eq .W64 (E.load 0 160 8) (BitVec.ofNat 64 0) = true := hc1.1
    rw [eqN, l160, lt64 (by decide)] at hc
    simp only [decide_eq_true_eq] at hc; omega
  ok_split f473_ok with a1kp a1di a1sp a1ra a1ww a1rg
  have hke1 : KE m d0 st1 := KE.walkR hpre hb.ke (R := [(Fb m, 960)]) rfl hm1 hwf a1ww (by decide)
    (avoid_of (ws_off' m) (by omega) rfl) (avoidE m (by decide))
  have f1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = F m - 8#64 := ((reg_of hm1 a1sp).trans (eval_ptr rfl 8)).trans (fb8 hpre)
  have hlim : ∀ {b : BitVec 64} {n : Nat}, (∀ i < n, d0.get? (b + BitVec.ofNat 64 i) = none) →
      ∀ i < n, ¬∃ x ∈ [((0 : Nat), (8 : Nat), (16 : Nat))],
        (Fb m).toNat + x.2.1 ≤ (b + BitVec.ofNat 64 i).toNat ∧ (b + BitVec.ofNat 64 i).toNat < (Fb m).toNat + x.2.2 :=
    fun hb0 i hi => lim_miss hpre hk0 (by decide) (hb0 i hi)
  have hlv1 : ∀ x, live st1.data.dmem x = live st.data.dmem x := MallocKit.live_eq f1 fun i hi hx => by
    have hwG := hpre.wG
    have hbw := AllocModel.base_nw
    unfold Apart at hwG
    unfold NoWrap at hbw
    obtain ⟨p, hp', a, b⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rw [toNat_add_ofNat _ _ (by omega)] at a b
    subst hp'; dsimp only at a b; omega
  have w1 : ∀ o, o + 8 ≤ 944 →
      word st1.data.dmem (F m + BitVec.ofNat 64 o) = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => f1.word fun i hi hx => by
      obtain ⟨x, hx', a, b⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rw [off2, toNat_add_ofNat _ _ (by omega)] at a b
      subst hx'; dsimp only at a b; omega
  have hkb := h.kb
  have hdb1 : DB m d0 pb st1 := hb.walk hpre hm1 hwf a1ww (reg_all hm1 a1kp (by simp))
  have hn0 : 0 < cc * 8 := by omega
  refine KE.free hfree hpre hke1 hpc1 hsp1 ((reg_of hm1 a1di).trans h.r12) o1 hn0 ((hlv1 _).trans o2)
    (o3.of_kept hk1) o4 o5 o6 fun st2 hpc2 hsp2 hke2 hcs2 hfr hfw hlq => .done _ ?_
  have hqc : q ≠ cb := ne_of_apart o7 hn0 (by decide)
  refine ⟨hpc2, hsp2, hdb1.free hpre hke2 hsp1 hfr hfw o4 (h.apc hc0) (hcs2 .rbx rfl)
      (hlq pb (ne_of_apart (h.apc hc0) (by decide) hn0).symm),
    (hkb.keep f1 (hlim hkb.f0) (hlv1 q)).keep hfr (FX_fresh hpre hk0 hsp1 hkb.f0 hkb.nw hkb.rg o7.symm o4)
      (hlq q hqc), h.apq, (hfw 64 (by omega)).trans ((w1 64 (by omega)).trans h.w64),
    (hcs2 .rbp rfl).trans ((reg_all hm1 a1kp (by simp)).trans h.rbp)⟩

/-- **The kappas' block freed.** -/
theorem stepD478 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) {d0 : DataMem} {q pb : BitVec 64}
    (st : MachineState) (h : D478 k m d0 q pb st) : Eventually (stepX) (D483 k m d0 pb) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hb := h.db
  have hk := hb.ke.cf.kept
  have hk0 := hb.ke.k0
  have hkb := h.kb
  let E := Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) (Host.addrOf (k + 483)).toBitVec
  have hwf : E.WF := wf0 hpre hk
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.rsp, fb16]
  have hal := fb_al hpre
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  have l80 : E.load 0 80 8 = BitVec.ofNat 64 nCols := (ld0 hpre hk (o := 64) (by omega)).trans h.w64
  walk_open hp f478 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have hc : CmpOp.apply .eq .W64 (E.load 0 80 8) (BitVec.ofNat 64 0) = true := hc1.1
    rw [l80] at hc; exact absurd hc (by decide)
  ok_split f478_ok with a1kp a1di a1sp a1ra a1ww a1rg
  have hke1 : KE m d0 st1 := KE.walkR hpre hb.ke (R := [(Fb m, 960)]) rfl hm1 hwf a1ww (by decide)
    (avoid_of (ws_off' m) (by omega) rfl) (avoidE m (by decide))
  have f1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = F m - 8#64 := ((reg_of hm1 a1sp).trans (eval_ptr rfl 8)).trans (fb8 hpre)
  have hlv1 : ∀ x, live st1.data.dmem x = live st.data.dmem x := MallocKit.live_eq f1 fun i hi hx => by
    have hwG := hpre.wG
    have hbw := AllocModel.base_nw
    unfold Apart at hwG
    unfold NoWrap at hbw
    obtain ⟨p, hp', a, b⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rw [toNat_add_ofNat _ _ (by omega)] at a b
    subst hp'; dsimp only at a b; omega
  have hdb1 : DB m d0 pb st1 := hb.walk hpre hm1 hwf a1ww (reg_all hm1 a1kp (by simp))
  refine KE.free hfree hpre hke1 hpc1 hsp1 ((reg_of hm1 a1di).trans h.rbp)
    hkb.ne (by decide) ((hlv1 _).trans hkb.lv) (hkb.map.of_kept hk1) hkb.nw hkb.rg hkb.f0
    fun st2 hpc2 hsp2 hke2 hcs2 hfr hfw hlq => .done _ ⟨hpc2, hsp2,
      hdb1.free hpre hke2 hsp1 hfr hfw hkb.nw h.apq (hcs2 .rbx rfl)
        (hlq pb (ne_of_apart h.apq (by decide) (by decide)).symm)⟩

end

end X86.Pilot.LayoutOf
