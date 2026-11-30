module

public import X86.Pilot.LayoutOfTurnS55
public import X86.Pilot.Memcpy

/-!
# `cpu::layout::layout_of`: a flush's `memcpy`

From a flush's head, its 16 `C`s (384 bytes) copied to the frame's 504 (`stepT94`, to `MC`). The flushes' bytes as
read-only data (`flMap`, `flNw`, `flW`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

/-- Equal byte lists of mapped ranges, byte by byte. -/
theorem get_of_bytesOf {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (h : bytesOf d' a' n = bytesOf d a n)
    (hm : Mapped d a n) (hm' : Mapped d' a' n) :
    ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) := by
  intro i hi
  have e := congrArg (fun l => l[i]?) h
  simp only [bytesOf, List.getElem?_map, List.getElem?_range hi, Option.map_some] at e
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i hi)
  obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.mp (hm' i hi)
  rw [hy, hy'] at e ⊢
  simp only [Option.getD_some, Option.some.injEq] at e
  rw [e]

variable [XHost] [AllocModel]

omit [AllocModel] in
/-- A flush's bytes in the table's flush array. -/
theorem fl_in {t i : Nat} (hi : i < nFl t) {o n : Nat} (hon : o + n ≤ 456) :
    flA t i + BitVec.ofNat 64 o = (oAt (.fl t)).1 + BitVec.ofNat 64 (456 * i + o) ∧
      456 * i + o + n ≤ (oAt (.fl t)).2 := by
  refine ⟨by unfold flA; rw [off2]; rfl, ?_⟩
  show 456 * i + o + n ≤ 456 * flN.getD t 0
  have : i + 1 ≤ flN.getD t 0 := hi
  have := Nat.mul_le_mul_left 456 this
  omega

theorem flMap {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {t i : Nat} (ht : t < 6)
    (hi : i < nFl t) {o n : Nat} (hon : o + n ≤ 456) : Mapped d (flA t i + BitVec.ofNat 64 o) n := by
  obtain ⟨e, hl⟩ := fl_in hi hon
  rw [e]
  exact ((hpre.obMap (.fl t) ht).shift hl).of_kept hk

theorem flNw {m : MachineData} (hpre : Pre m) {t i : Nat} (ht : t < 6) (hi : i < nFl t) {o n : Nat}
    (hon : o + n ≤ 456) (hn : 0 < n) : NoWrap (flA t i + BitVec.ofNat 64 o) n ∧
      (flA t i + BitVec.ofNat 64 o).toNat = (lab (flL t)).toNat + (456 * i + o) := by
  have hnw : (lab (flL t)).toNat + 456 * flN.getD t 0 ≤ 2 ^ 64 := hpre.obNw (.fl t) ht
  have hmul : 456 * (i + 1) ≤ 456 * flN.getD t 0 := Nat.mul_le_mul_left 456 hi
  have e : flA t i + BitVec.ofNat 64 o = lab (flL t) + BitVec.ofNat 64 (456 * i + o) := by unfold flA; rw [off2]
  rw [e]
  unfold NoWrap
  rw [toNat_add_ofNat _ _ (by omega)]
  exact ⟨by omega, rfl⟩

/-- **A flush's `memcpy`.** -/
theorem stepT94 {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {i : Nat} (st : MachineState) (h : HD k m t d0 i st) :
    Eventually stepX (MC k m t d0 i) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have ht6 := h.fs.t6
  have hil := h.ilt
  have hk := h.fs.fx.cf.kept
  let E := Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) (Host.addrOf (k + 101)).toBitVec
  have hwf : E.WF := wf0 hpre hk
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.fs.rsp, fb16]
  have hr13 : st.data.regs.get64 .r13 = Fb m + BitVec.ofNat 64 176 := by rw [Fb_add]; exact h.fs.r13
  have hal := fb_al hpre
  have hm : Match E TF st.data := by match_with using [TF] [hrsp, hr13] [hal]
  walk_open hp t94 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split t94_ok with a1kp a1dx a1si a1di a1sp a1r12 a1r13 a1r14 a1ra a1ww a1rg
  have hfx1 : TFix m t d0 st1 := TFix.walkR hpre h.fs.fx rfl hm1 hwf a1ww (by decide)
    (by simp [wordsAvoid, wsh, ws]) (by simp [wordsAvoid, wsh, fws]; intro x hx; omega) (by decide)
  have hk1 := hfx1.cf.kept
  have f1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = F m - 8#64 := ((reg_of hm1 a1sp).trans (eval_ptr rfl 8)).trans (fb8 hpre)
  have hs1 : (rspOf st1.data).toNat = (F m).toNat - 8 := by
    rw [hsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega)]
  have hdi1 : reg st1.data .rdi = F m + 504#64 := ((reg_of hm1 a1di).trans (eval_ptr rfl 520)).trans (Fb_add m 504)
  have hsi1 : reg st1.data .rsi = flA t i := (reg_of hm1 a1si).trans h.r14
  have hdx1 : reg st1.data .rdx = BitVec.ofNat 64 384 := reg_of hm1 a1dx
  have hwG := hpre.wG
  have hbw := AllocModel.base_nw
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold Apart at hwG
  unfold NoWrap at hbw hwn
  have hFn : (F m + 504#64).toNat = (F m).toNat + 504 := toNat_add_ofNat _ _ (by omega)
  have hzn : (Memcpy.zone st1.data).toNat = (F m).toNat - 48 := by
    unfold Memcpy.zone; rw [toNat_below (by omega), hs1]; omega
  obtain ⟨hfn, hfa⟩ := flNw hpre ht6 hil (o := 0) (n := 384) (by omega) (by decide)
  rw [BitVec.add_zero] at hfn hfa
  have hfw : Apart (lab (flL t)) (456 * flN.getD t 0) (W m) (wN + 8) := hpre.obW (.fl t) ht6
  unfold Apart at hfw
  have hil' : 456 * (i + 1) ≤ 456 * flN.getD t 0 := Nat.mul_le_mul_left 456 hil
  have hP : Memcpy.Pre st1.data := by
    unfold NoWrap at hfn
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfx1.cf.df.trans hpre.df⟩
    · unfold Memcpy.dst Memcpy.len; rw [hdi1, hdx1]
      have := hpre.wMap.shift (o := wN - 936 + 504) (n' := 384) (by omega)
      rw [show W m + BitVec.ofNat 64 (wN - 936 + 504) = F m + BitVec.ofNat 64 504 from
        BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega)] at this
      exact this.of_kept hk1
    · unfold Memcpy.dst Memcpy.len NoWrap; rw [hdi1, hdx1, hFn]; simp; omega
    · unfold Memcpy.src Memcpy.len; rw [hsi1, hdx1]
      have := flMap hpre hk1 ht6 hil (o := 0) (n := 384) (by omega)
      rwa [BitVec.add_zero] at this
    · unfold Memcpy.src Memcpy.len NoWrap; rw [hsi1, hdx1]; simp; omega
    · unfold Memcpy.dst Memcpy.src Memcpy.len Apart; rw [hdi1, hsi1, hdx1, hFn, hfa]; simp; omega
    · have := hpre.wMap.shift (o := wN - 936 - 48) (n' := 48) (by omega)
      rw [show W m + BitVec.ofNat 64 (wN - 936 - 48) = Memcpy.zone st1.data from
        BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega), hzn]; omega)] at this
      exact this.of_kept hk1
    · unfold NoWrap; omega
    · unfold Memcpy.dst Memcpy.len Apart; rw [hdi1, hdx1, hFn, hzn]; simp; omega
    · unfold Memcpy.src Memcpy.len Apart; rw [hsi1, hdx1, hzn, hfa]; simp; omega
    · have := hpre.al; omega
  let X : BitVec 64 → Prop := fun a => InRange (F m + 504#64) 384 a ∨ InRange (Memcpy.zone st1.data) 40 a
  have hXa : ∀ a, X a → (F m).toNat - 48 ≤ a.toNat ∧ a.toNat < (F m).toNat ∨
      (F m).toNat + 504 ≤ a.toNat ∧ a.toNat < (F m).toNat + 888 := by
    intro a ha
    rcases ha with ha | ha
    · rw [inRange_iff (by omega), hFn] at ha; omega
    · rw [inRange_iff (by omega), hzn] at ha; omega
  have hXm : ∀ o, o + 8 ≤ 944 → (o + 8 ≤ 504 ∨ 888 ≤ o) → ∀ j < 8,
      ¬X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun o ho hoo j hj hx => by
    have := hXa _ hx
    rw [off2, toNat_add_ofNat _ _ (by omega)] at this
    omega
  refine CallFrame.step hfx1.cf hpc1 hmc hP (X := X) (fun d' hq => ⟨hq.2.2.1.mono fun a ha => ?_, hq.2.2.2⟩)
    (fun p hp j hj => hXm p.1 (ws_off m p hp).2 (.inr (ws_off m p hp).1) j hj) fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  · unfold Memcpy.dst Memcpy.len at ha
    rw [hdi1, hdx1] at ha
    exact ha
  obtain ⟨c1, -, c3, c4⟩ := hq
  have hf2 : SameOutside st1.data.dmem st2.data.dmem X := c3.mono fun a ha => by
    unfold Memcpy.dst Memcpy.len at ha
    rw [hdi1, hdx1] at ha
    exact ha
  have hlv2 : ∀ q, live st2.data.dmem q = live st1.data.dmem q := MallocKit.live_eq hf2 fun i hi hx => by
    have := hXa _ hx
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega
  have hfw2 : WordsAt st2.data.dmem (F m) (fws m) := hfx1.fw.keep hf2 fun p hp j hj =>
    hXm p.1 (by have := fws_off m p hp; omega) (.inl (fws_off m p hp).2.1) j hj
  have hfx2 : TFix m t d0 st2 := TFix.step hpre hfx1 hcf2 hfw2 hf2 (fun a ha => by
      have := hXa a ha
      refine .inl ?_
      rcases this with h1 | h1
      · exact .inl (by rw [inRange_iff (by omega)]; omega)
      · exact .inr (.inl (by
          rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
          omega)))
    (fun j hj => by have h' := hXm 440 (by decide) (.inl (by decide)) j (by omega); rwa [off2] at h')
    (fun q _ => hlv2 q) (hfx1.kd.trans c4.2.1)
  -- The walk's and the callee's writes together.
  let Xw : BitVec 64 → Prop := fun a => ∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))],
    (Fb m).toNat + p.2.1 ≤ a.toNat ∧ a.toNat < (Fb m).toNat + p.2.2
  have f12 : SameOutside st.data.dmem st2.data.dmem (fun a => Xw a ∨ X a) := f1.trans hf2
  have hXw : ∀ a, Xw a → (F m).toNat - 8 ≤ a.toNat ∧ a.toNat < (F m).toNat := fun a ⟨p, hp, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    simp only at h1 h2
    omega
  have hXk : XOk m st.data.dmem (fun a => Xw a ∨ X a) := by
    intro a ha
    refine .inl (win_some hpre ?_)
    rw [inRange_iff (by omega)]
    rcases ha with ha | ha
    · have := hXw a ha; omega
    · have := hXa a ha; omega
  have hfsw : ∀ o ∈ fsW, ∀ j < 8, ¬(Xw (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := by
    intro o ho j hj hx
    have hoo : o + 8 ≤ 504 := by simp only [fsW, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
    rcases hx with hx | hx
    · have := hXw _ hx
      rw [off2, toNat_add_ofNat _ _ (by omega)] at this
      omega
    · exact hXm o (by omega) (.inl hoo) j hj hx
  have hfs2 : FS m t d0 i i st2 := h.fs.keep f12 hXk hfsw (fun q _ => (hlv2 q).trans (MallocKit.live_eq f1
      (fun j hj hx => by have := hXw _ hx; rw [toNat_add_ofNat _ _ (by omega)] at this; omega) q)) hfx2
    (by rw [hsp2, hsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.sub_add_cancel])
    ((hcs2 .r13 rfl).trans (((reg_of hm1 a1r13).trans (eval_ptr rfl 176)).trans (Fb_add m 160)))
  have hp112 : ptrAt st2.data.dmem (F m + 104#64) = ptrAt st.data.dmem (F m + 104#64) := by
    unfold PushKit.ptrAt; rw [off2]; exact f12.word (hfsw 112 (by simp [fsW]))
  have hfr1 : SameOutside m.dmem st1.data.dmem (Wr m) := (hfx1.bd.fr.trans hfx1.fr).mono fun a ha =>
    ha.elim id fun hx => (miss_Xk hpre hfx1.bd hfx1.k0 a hx).2.2.2
  refine .done _ ⟨hpc2, hil, hfs2, ?_, ?_, ?_, ?_, ?_, fun b hb => ?_⟩
  · exact (hcs2 .rbp rfl).trans ((reg_all hm1 a1kp (by simp)).trans h.rbp)
  · exact (hcs2 .rbx rfl).trans (((reg_all hm1 a1kp (q := .rbx) (by simp)).trans h.rbx).trans hp112.symm)
  · exact (hcs2 .r12 rfl).trans ((reg_of hm1 a1r12).trans h.r14)
  · refine (hcs2 .r14 rfl).trans ((reg_of hm1 a1r14).trans ?_)
    show BinOp.apply .add .W64 (BitVec.ofNat 64 456) (reg st.data .r14) = _
    rw [h.r14]
    unfold flA
    show BitVec.ofNat 64 456 + (lab (flL t) + BitVec.ofNat 64 (456 * i)) = _
    rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  · exact (hcs2 .r15 rfl).trans ((reg_all hm1 a1kp (by simp)).trans h.r15)
  · have hsrc : Mapped st1.data.dmem (flA t i) 384 := by
      have := flMap hpre hk1 ht6 hil (o := 0) (n := 384) (by omega)
      rwa [BitVec.add_zero] at this
    have hdst : Mapped st2.data.dmem (F m + 504#64) 384 := by
      have := hpre.wMap.shift (o := wN - 936 + 504) (n' := 384) (by omega)
      rw [show W m + BitVec.ofNat 64 (wN - 936 + 504) = F m + BitVec.ofNat 64 504 from
        BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega)] at this
      exact this.of_kept hcf2.kept
    unfold Memcpy.dst Memcpy.src Memcpy.len at c1
    rw [hdi1, hsi1, hdx1] at c1
    have e := get_of_bytesOf c1 hsrc hdst b hb
    rw [← off2, e]
    obtain ⟨ee, hl⟩ := fl_in hil (o := b) (n := 1) (by omega)
    rw [ee]
    have := ob_get hpre hfr1 (hpre.obMap (.fl t) ht6) (hpre.obNw (.fl t) ht6) (hpre.obW (.fl t) ht6)
      (hpre.obG (.fl t) ht6) (hpre.obO (.fl t) ht6) (456 * i + b) (by omega)
    exact this

end

end X86.Pilot.LayoutOf
