module

public import X86.Pilot.LayoutOfTurnS227a

/-!
# `cpu::layout::layout_of`: into the count columns

Back from the count columns' `__rust_alloc` to the first column's head (`stepT227`, to `CL 0`): the buffer tested
(nonnull), its header at 504 (capacity `n`, length 0), the base plus the first count column at 16. The flushes' state
with the count buffer among the headers its coordinates' bytes miss (`fsc3`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (nCc ccE ccS ralL T227 ok227 t227_ok famLW tc3)
open X86.Code.F.Layout_layout_of (code jumps)

@[expose] public section

/-- `test x, x` of a nonzero word. -/
theorem andSelf_ne2 {x : BitVec 64} (hx : x ≠ 0) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = false := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_eq_false_iff_ne, ne_eq]
  exact hx

theorem addB2 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem none_kept {d0 d : DataMem} (hk : Kept d0 d) {a : BitVec 64} (h : d.get? a = none) : d0.get? a = none := by
  cases e : d0.get? a with
  | none => rfl
  | some _ =>
    have := hk a (by rw [e]; rfl)
    rw [h] at this; exact absurd this (by decide)

variable [XHost] [AllocModel]

/-- `__rust_alloc`'s writes miss the frame. -/
theorem xa_frame {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {o : Nat} (ho : o + 8 ≤ 944) :
    ∀ j < 8, ¬XA m d (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun j hj hx => by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  rcases hx with hx | hx | hx
  · have := frame_some hpre hk (o := o) (j := j) (by omega); rw [hx] at this; exact absurd this (by decide)
  · exact word_reg hpre ho j hj hx
  · have := (xa_win hpre hx).2
    rw [off2, toNat_add_ofNat _ _ (by omega)] at this
    omega

/-- **The flushes' state with the count buffer**: a change whose bytes are the entry's data bytes, the registry or
not data memory before it, the count header at 504 a block not data memory before it. -/
theorem fsc3 {m : MachineData} {t : Nat} {d0 : DataMem} {st st' : MachineState} (h : FSC m t d0 (hs1 m) st)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : XOk m st.data.dmem X)
    (hw : ∀ o ∈ fcW, ∀ j < 8, ¬X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) {n : Nat} {p : BitVec 64}
    (h504 : capAt st'.data.dmem (F m + 504#64) = n) (h512 : ptrAt st'.data.dmem (F m + 504#64) = p)
    (hp0 : ∀ i < 24 * n, st.data.dmem.get? (p + BitVec.ofNat 64 i) = none)
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hk : Kept st.data.dmem st'.data.dmem) (hfx : TFix m t d0 st') (h13 : reg st'.data .r13 = F m + 160#64) :
    FSC m t d0 (hs3 m) st' := by
  have hk0 := h.fx.k0
  have wk : ∀ o ∈ fcW, word st'.data.dmem (F m + BitVec.ofNat 64 o) = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word (hw o ho)
  have hc : rowC m st'.data.dmem = rowC m st.data.dmem := by
    unfold rowC; have := wk 344 (by simp [fcW]); rw [this]
  have hp : rowP m st'.data.dmem = rowP m st.data.dmem := by
    unfold rowP; exact wk 352 (by simp [fcW])
  have h32 := hdr3 hf (fhdr (m := m) (X := X) (v := 32) fun o ho => hw o (by
    rcases ho with rfl | rfl | rfl <;> simp [fcW]))
  have h80 := hdr3 hf (fhdr (m := m) (X := X) (v := 80) fun o ho => hw o (by
    rcases ho with rfl | rfl | rfl <;> simp [fcW]))
  refine h.keepG hf (fun a ha => ha.miss hX hk0) (fun a ha => ?_) (fun v hv z => ?_)
    (hX.missB hk0 h.row.f0 h.row.nw h.row.rg h.row.map) hw hlv hk hfx h13
  · obtain ⟨y1, y2, y3, y4, y5⟩ := ha
    refine ⟨y1, by rw [hf a (Yn.miss hX hk0 ⟨y1, y2, y3, y4, y5⟩)]; exact y2, y3, by rw [hp, hc]; exact y4,
      fun v hv => ?_⟩
    simp only [hs3, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · rw [h32.1, h32.2.1]; exact y5 _ (by simp [hs1])
    · rw [h80.1, h80.2.1]; exact y5 _ (by simp [hs1])
    · rw [h504, h512]
      intro _ hin
      obtain ⟨i, hi, rfl⟩ := in_off' hin
      rw [hp0 i (by omega)] at y2
      exact absurd y2 (by decide)
  · simp only [hs1, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · obtain ⟨-, -, o3, o4, o5, o6⟩ := h.push.own z
      exact hX.missB hk0 o6 o4 o5 o3
    · obtain ⟨-, -, o3, o4, o5, o6⟩ := h.pull.own z
      exact hX.missB hk0 o6 o4 o5 o3

/-- **Into the count columns.** -/
theorem stepT227 {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label ralL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post)) {m : MachineData}
    (hpre : Pre m) {t : Nat} {d0 : DataMem} (st : MachineState) (h : AC k m t d0 st) :
    Eventually stepX (fun s => ∃ p, CL k m t d0 p 0 s) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have ht6 := h.fs.t6
  have hn := nCc_pos ht6
  have hk0 := h.fs.fx.k0
  have hk1 := h.fs.fx.cf.kept
  refine call227 hra hpre st h fun st2 hpc2 hsp2 hfx2 hcs2 hne hfr hnw hmap hrg hlv1 hlv hf2 hk2 => ?_
  have hk := hfx2.cf.kept
  obtain ⟨ls, hw, hok⟩ := famLW (n := 6) (f := fun t => run code jumps tc3 227 (T227 t)) (P := ok227) t227_ok ht6
  rcases ls with _ | ⟨⟨q0, S0, z0⟩, _ | ⟨⟨q1, S, z1⟩, _ | ⟨_, _⟩⟩⟩
  · simp [ok227] at hok
  · simp [ok227] at hok
  rotate_left
  · simp [ok227] at hok
  ok_split (show _ from by simp only [ok227] at hok; exact hok) with c0 s0 c1 s1 a1bx a1bp a1sp a1r12 a1r13 a1r14
    a1r15 a1m32 a1m520 a1m528 a1m536 a1ww a1rg
  change z0 = _ at s0
  change z1 = _ at s1
  change q0 = _ at c0
  change q1 = _ at c1
  subst s0 s1 c0 c1
  let E := Env.ofMachine st2.data [(Fb m, 960)] (fun _ => 0) 0
  have hwf : E.WF := wf0 hpre hk
  have hrsp : st2.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, hsp2, fb16]
  have hr12 : st2.data.regs.get64 .r12 = BitVec.ofNat 64 (ccE t) := (hcs2 .r12 rfl).trans h.r12
  have hr15 : st2.data.regs.get64 .r15 = BitVec.ofNat 64 (ccS t) := (hcs2 .r15 rfl).trans h.r15
  have hrbp : st2.data.regs.get64 .rbp = BitVec.ofNat 64 (nCc t) := (hcs2 .rbp rfl).trans h.rbp
  have hrbx : st2.data.regs.get64 .rbx = BitVec.ofNat 64 (nCc t) := (hcs2 .rbx rfl).trans h.rbx
  have hr13 : st2.data.regs.get64 .r13 = Fb m + BitVec.ofNat 64 176 := by
    rw [Fb_add]; exact (hcs2 .r13 rfl).trans h.fs.r13
  have hal := fb_al hpre
  have hm : Match E (T227 t) st2.data := by match_with using [T227] [hrsp, hr12, hr15, hrbp, hrbx, hr13] [hal]
  have hnz : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st2.data.regs.get64 .rax) (st2.data.regs.get64 .rax))
      (BitVec.ofNat 64 0) = false := andSelf_ne2 hne
  walk_open hp hw hwf hpc2 hm [] [] as st3 hm1 hc1 hpc1
  · exfalso
    have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st2.data.regs.get64 .rax) (st2.data.regs.get64 .rax))
      (BitVec.ofNat 64 0) = true := hc1.1
    rw [hnz] at hc; exact absurd hc (by decide)
  have hfx3 : TFix m t d0 st3 := TFix.walkR hpre hfx2 rfl hm1 hwf a1ww (by decide)
    (by simp [wordsAvoid, wsh, ws]) (by simp [wordsAvoid, wsh, fws]; intro x hx; omega) (by decide)
  have f1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
  have hW : ∀ o, o + 8 ≤ 944 → word st3.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 (o + 16) 8).eval E := fun o ho => by
    rw [← Fb_add]; exact hm1.word hwf (r := 0) (sz := 960) (by rw [a1rg]; rfl) rfl (by omega)
  have wk2 : ∀ o, o + 8 ≤ 944 → word st2.data.dmem (F m + BitVec.ofNat 64 o) =
      word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho => hf2.word (xa_frame hpre hk1 ho)
  have hwX : ∀ a : BitVec 64, (∃ p ∈ [((0 : Nat), (32 : Nat), (40 : Nat)), (0, 520, 544)],
      (Fb m).toNat + p.2.1 ≤ a.toNat ∧ a.toNat < (Fb m).toNat + p.2.2) →
      ((F m).toNat + 16 ≤ a.toNat ∧ a.toNat < (F m).toNat + 24) ∨
        ((F m).toNat + 504 ≤ a.toNat ∧ a.toNat < (F m).toNat + 528) := fun a ⟨p, hp', h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl <;> simp only at h1 h2
    · exact .inl (by omega)
    · exact .inr (by omega)
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold NoWrap at hwn
  have hlv3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q := MallocKit.live_eq f1 fun i hi hx => by
    have := hpre.wG
    unfold Apart at this
    have hbw := AllocModel.base_nw
    unfold NoWrap at hbw
    rcases hwX _ hx with hx | hx <;> rw [toNat_add_ofNat _ _ (by omega)] at hx <;> omega
  let X : BitVec 64 → Prop := fun a => XA m st.data.dmem a ∨ ∃ p ∈ [((0 : Nat), (32 : Nat), (40 : Nat)), (0, 520, 544)],
    (Fb m).toNat + p.2.1 ≤ a.toNat ∧ a.toNat < (Fb m).toNat + p.2.2
  have hf : SameOutside st.data.dmem st3.data.dmem X := hf2.trans f1
  have hXm : ∀ o, o + 8 ≤ 944 → (o + 8 ≤ 16 ∨ 24 ≤ o) → (o + 8 ≤ 504 ∨ 528 ≤ o) →
      ∀ j < 8, ¬X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun o ho h1 h2 j hj hx => by
    rcases hx with hx | hx
    · exact xa_frame hpre hk1 ho j hj hx
    · have := hwX _ hx
      rw [off2, toNat_add_ofNat _ _ (by omega)] at this
      omega
  have hXok : XOk m st.data.dmem X := fun a ha => by
    rcases ha with (ha | ha | ha) | ha
    · exact .inr (.inr ha)
    · exact .inr (.inl ha)
    · exact .inl (win_some hpre (xa_win hpre ha).1)
    · refine .inl (win_some hpre ?_)
      rw [inRange_iff (by omega)]
      rcases hwX _ ha with h1 | h1 <;> omega
  have hp := reg st2.data .rax
  have h504 : word st3.data.dmem (F m + 504#64) = BitVec.ofNat 64 (nCc t) := by
    rw [hW 504 (by omega), a1m520]; rfl
  have h512 : word st3.data.dmem (F m + 512#64) = reg st2.data .rax := by
    rw [hW 512 (by omega), a1m528]; rfl
  have hn64 : nCc t < 2 ^ 64 := by omega
  have hfs3 : FSC m t d0 (hs3 m) st3 := fsc3 h.fs hf hXok
    (fun o ho => hXm o (by simp [fcW] at ho; omega) (by simp [fcW] at ho; omega) (by simp [fcW] at ho; omega))
    (n := nCc t) (p := reg st2.data .rax) (by unfold capAt; rw [h504]; exact lt64 hn64)
    (by unfold PushKit.ptrAt; rw [off2]; exact h512) hfr (fun q hq => (hlv3 q).trans (hlv q hq))
    (hk2.trans (hm1.kept hwf)) hfx3 (((reg_of hm1 a1r13).trans (eval_ptr rfl 176)).trans (Fb_add m 160))
  have e32 := hdr3 hf (fhdr (m := m) (X := X) (v := 32) fun o ho => hXm o (by omega) (by omega) (by omega))
  have e80 := hdr3 hf (fhdr (m := m) (X := X) (v := 80) fun o ho => hXm o (by omega) (by omega) (by omega))
  have e344 := hdr3 hf (fhdr (m := m) (X := X) (v := 344) fun o ho => hXm o (by omega) (by omega) (by omega))
  have hrc : rowC m st3.data.dmem = rowC m st.data.dmem := e344.1
  have hrp : rowP m st3.data.dmem = rowP m st.data.dmem := by
    have := e344.2.1; unfold PushKit.ptrAt at this; rwa [off2] at this
  have hnp : 0 < 24 * nCc t := by omega
  refine .done _ ⟨reg st2.data .rax, hpc1, hn.1, hfs3, ((reg_of hm1 a1sp).trans (eval_ptr rfl 16)).trans (fb16 m),
    ⟨hne, hnw, fun i hi => none_kept h.fs.fx.kd (hfr i hi), hmap.of_kept (hm1.kept hwf), hrg,
      (hlv3 _).trans hlv1⟩, ⟨fun v hv z => ?_, ?_⟩, h504, h512, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_⟩
  · have e : capAt st3.data.dmem v = capAt st.data.dmem v ∧ ptrAt st3.data.dmem v = ptrAt st.data.dmem v := by
      simp only [hs1, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨e32.1, e32.2.1⟩
      · exact ⟨e80.1, e80.2.1⟩
    rw [e.1] at z
    rw [e.1, e.2]
    have hmb : Mapped st.data.dmem (ptrAt st.data.dmem v) (capAt st.data.dmem v * 24) := by
      simp only [hs1, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact (h.fs.push.own z).2.2.1
      · exact (h.fs.pull.own z).2.2.1
    exact (fresh_ap hfr hnw hnp hmb (by omega)).symm
  · rw [hrc, hrp]
    have := h.fs.row.cap
    have := widths_pos ht6
    exact fresh_ap hfr hnw hnp h.fs.row.map (by omega)
  · rw [hW 520 (by omega), a1m536]; rfl
  · rw [hW 16 (by omega), a1m32]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 (ccS t)) (E.load 0 32 8) = _
    rw [addB2, ld0 hpre hk (o := 16) (by omega), wk2 16 (by omega), BitVec.add_comm]
    exact congrArg (· + _) h.w16
  · exact reg_of hm1 a1bx
  · refine (reg_of hm1 a1bp).trans ?_
    show E.load 0 80 8 = _
    rw [ld0 hpre hk (o := 64) (by omega), wk2 64 (by omega)]
    exact h.fs.tw (64, BitVec.ofNat 64 t) (by simp [twW])
  · exact reg_of hm1 a1r12
  · refine (reg_of hm1 a1r14).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st2.data.regs.get64 .rax) = _
    rw [addB2, BitVec.add_comm]
  · exact reg_of hm1 a1r15
  · exact absurd hc (Nat.not_lt_zero _)

end

end X86.Pilot.LayoutOf
