module

public import X86.Pilot.LayoutOfKappaS306
public import X86.Pilot.RustAlloc
import all X86.Pilot.LayoutOfKappaWalks

/-!
# `cpu::layout::layout_of`: `__rust_alloc` for the kappas

From back at `col_kappa_sources` (318): the sources' length 158 tested, `__rust_alloc(16 * 158, 8)`
(`stepK318`, to `A327`). The sources and a block kept by writes that miss them (`Src.keep`, `Kb.keep`), a window
below the frame inside `Xk` (`xk_win`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfKappaWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

/-- `__rust_alloc`'s label. -/
def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"

/-- A source entry kept by the block's words. -/
theorem entOk_keep {d d' : DataMem} {blk lb : BitVec 64} {j : Nat} (hj : j < ColKappa.nColumns)
    (wb : ∀ x, x + 8 ≤ 3792 → word d' (blk + BitVec.ofNat 64 x) = word d (blk + BitVec.ofNat 64 x))
    (h : ColKappa.entOk d blk lb j) : ColKappa.entOk d' blk lb j := by
  have hj' : j < 158 := hj
  unfold ColKappa.entOk at h ⊢
  generalize ColKappa.colKappaSources[j]? = e at h ⊢
  rcases e with _ | _ | ⟨s, a⟩
  · exact (wb _ (by omega)).trans h
  · exact (wb _ (by omega)).trans h
  · obtain ⟨e1, e2, e3⟩ := h
    exact ⟨(wb _ (by omega)).trans e1, (wb _ (by omega)).trans e2, (wb _ (by omega)).trans e3⟩

/-- The sources' entries kept by the block's words (in term mode: a tactic `have` of an `entOk` evaluates the
table). -/
theorem ents_keep [AllocModel] {m : MachineData} {d0 : DataMem} {blk : BitVec 64} {d d' : DataMem}
    (wb : ∀ x, x + 8 ≤ 3792 → word d' (blk + BitVec.ofNat 64 x) = word d (blk + BitVec.ofNat 64 x))
    (h : Src m d0 blk d) : ∀ j < ColKappa.nColumns, ColKappa.entOk d' blk (lbOf m) j :=
  fun j hj => entOk_keep hj wb (h.ent j hj)

theorem Src.keep [AllocModel] {m : MachineData} {d0 : DataMem} {blk : BitVec 64} {d d' : DataMem}
    (h : Src m d0 blk d) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hw : ∀ o, 144 ≤ o → o ≤ 160 → ∀ j < 8, ¬X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j))
    (hb : ∀ i < 3792, ¬X (blk + BitVec.ofNat 64 i)) (hlv : live d' blk = live d blk) : Src m d0 blk d' :=
  have wb : ∀ x, x + 8 ≤ 3792 → word d' (blk + BitVec.ofNat 64 x) = word d (blk + BitVec.ofNat 64 x) := fun x hx =>
    hf.word fun i hi => by rw [off2]; exact hb _ (by omega)
  ⟨(hf.word (hw 144 (by omega) (by omega))).trans h.cap, (hf.word (hw 152 (by omega) (by omega))).trans h.ptr,
    (hf.word (hw 160 (by omega) (by omega))).trans h.len, h.ne, h.nw, h.f0, fun i hi => by
      rw [hf _ (hb i hi)]; exact h.map i hi, h.rg, hlv.trans h.lv, ents_keep wb h⟩

theorem Kb.keep [AllocModel] {m : MachineData} {d0 : DataMem} {q : BitVec 64} {d d' : DataMem}
    (h : Kb m d0 q d) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hb : ∀ i < 16 * nCols, ¬X (q + BitVec.ofNat 64 i)) (hlv : live d' q = live d q) : Kb m d0 q d' :=
  ⟨h.ne, h.nw, h.f0, fun i hi => by rw [hf _ (hb i hi)]; exact h.map i hi, h.rg, hlv.trans h.lv⟩

variable [XHost] [AllocModel]

/-- A window below the frame's base, inside the function's window, is in `Xk`. -/
theorem xk_win {m : MachineData} (hpre : Pre m) (d0 : DataMem) {a w : BitVec 64} {n : Nat}
    (hw1 : (W m).toNat ≤ w.toNat) (hw2 : w.toNat + n ≤ (F m).toNat) (ha : InRange w n a) : Xk m d0 a := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold NoWrap at hwn
  rw [inRange_iff (by omega)] at ha
  exact .inl (by rw [inRange_iff (by omega)]; omega)

/-- A block fresh at `d0` misses every frame word, being apart from the frame. -/
theorem fresh_frame {m : MachineData} (hpre : Pre m) {d0 : DataMem} (hk0 : Kept m.dmem d0) {o j : Nat}
    (hoj : o + j < 944) : (d0.get? (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)).isSome :=
  frame_some hpre hk0 hoj

/-- **`__rust_alloc` for the kappas.** -/
theorem stepK318 {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post))
    {m : MachineData} (hpre : Pre m) {d0 : DataMem} {blk : BitVec 64} (st : MachineState) (h : A318 k m d0 blk st) :
    Eventually (stepX) (A327 k m d0 blk) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk := h.fx.cf.kept
  let E := Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) (Host.addrOf (k + 327)).toBitVec
  have hwf : E.WF := wf0 hpre hk
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.rsp, fb16]
  have hrbx : st.data.regs.get64 .rbx = Fb m + BitVec.ofNat 64 160 := by rw [Fb_add]; exact h.rbx
  have hal := fb_al hpre
  have hm : Match E SB st.data := by match_with using [SB] [hrsp, hrbx] [hal]
  have l176 : E.load 0 176 8 = BitVec.ofNat 64 158 := (ld0 hpre hk (o := 160) (by omega)).trans h.src.len
  have l168 : E.load 0 168 8 = blk := (ld0 hpre hk (o := 152) (by omega)).trans h.src.ptr
  walk_open hp k318 hwf h.pc hm [l176] [] as st1 hm1 hc1 hpc1
  ok_split k318_ok with a1kp a1bx a1di a1si a1r14 a1r15 a1sp a1ra a1ww a1rg
  have hfx1 : KFix m d0 st1 := KFix.walk hpre h.fx hm1 hwf a1ww (by decide)
    (by simp [wordsAvoid, wsh, ws]) (by simp [wordsAvoid, wsh, fws]; intro x hx; omega)
  have hk1 := hfx1.cf.kept
  have f1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = F m - 8#64 := ((reg_of hm1 a1sp).trans (eval_ptr rfl 8)).trans (fb8 hpre)
  have hs1 : (rspOf st1.data).toNat = (F m).toNat - 8 := by
    rw [hsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega)]
  have hWn : (RustAlloc.W st1.data).toNat = (F m).toNat - 8 - (stack + 32) := by
    unfold RustAlloc.W; rw [toNat_below (by omega), hs1]
  have hdi1 : reg st1.data .rdi = BitVec.ofNat 64 (16 * nCols) := by
    refine (reg_of hm1 a1di).trans ?_
    show BinOp.apply .shl .W64 (E.load 0 176 8) (BitVec.ofNat 64 4) = _; rw [l176]; rfl
  have hsi1 : reg st1.data .rsi = BitVec.ofNat 64 8 := reg_of hm1 a1si
  have hwG := hpre.wG
  have hbw := AllocModel.base_nw
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold Apart at hwG
  unfold NoWrap at hbw hwn
  have hP : RustAlloc.Pre st1.data := by
    refine ⟨by unfold RustAlloc.alignOf; rw [hsi1]; decide, by omega, ?_, by unfold NoWrap; omega,
      by unfold Apart; omega, hfx1.cf.df.trans hpre.df⟩
    have he : RustAlloc.W st1.data = W m + BitVec.ofNat 64 3120 :=
      BitVec.eq_of_toNat_eq (by rw [hWn, toNat_add_ofNat _ _ (by omega)]; omega)
    rw [he]
    exact (hpre.wMap.shift (by omega)).of_kept hk1
  let X : BitVec 64 → Prop := fun a => st1.data.dmem.get? a = none ∨ InRange base size a ∨
    InRange (RustAlloc.W st1.data) (stack + 32) a
  have hW1 : (RustAlloc.W st1.data).toNat + (stack + 32) ≤ (F m).toNat - 8 := by omega
  have hXm : ∀ o, o + 8 ≤ 944 → ∀ j < 8, ¬X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun o ho j hj hx => by
    rcases hx with hx | hx | hx
    · have := frame_some hpre hk1 (o := o) (j := j) (by omega); rw [hx] at this; exact absurd this (by decide)
    · exact word_reg hpre ho j hj hx
    · exact word_low hpre ho hW1 j hj hx
  -- The sources' block at `st1`: data memory, off the registry.
  have hsrc1 : Src m d0 blk st1.data.dmem := h.src.keep f1
    (fun o h1 h2 j hj hx => by
      obtain ⟨p, hp, a, b⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at a b
      rw [off2, toNat_add_ofNat _ _ (by omega)] at a b
      omega)
    (fun i hi hx => by
      obtain ⟨p, hp, a, b⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at a b
      have := h.fx.k0 _ (win_some hpre (a := blk + BitVec.ofNat 64 i) (by rw [inRange_iff (by omega)]; omega))
      rw [h.src.f0 i hi] at this; exact absurd this (by decide))
    (MallocKit.live_eq f1 (fun i hi hx => by
      obtain ⟨p, hp, a, b⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at a b
      rw [toNat_add_ofNat _ _ (by omega)] at a b
      omega) blk)
  refine CallFrame.step hfx1.cf hpc1 hra hP (X := X) (fun d' hq => ⟨(hq.1.2.1 hq.2).2.2.2.mono fun a ha => ?_,
    hq.1.2.2⟩) (fun p hp j hj => hXm p.1 (ws_off m p hp).2 j hj) fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  · rcases ha with ha | ha | ha
    · obtain ⟨i, hi, rfl⟩ := in_off' ha
      exact .inl ((hq.1.2.1 hq.2).1.2.1 i hi)
    · exact .inr (.inl ha)
    · exact .inr (.inr ha)
  obtain ⟨⟨-, hq1, hsv⟩, hne⟩ := hq
  obtain ⟨c5, -, c6, c8⟩ := hq1 hne
  have hsz : RustAlloc.sizeOf st1.data = 16 * nCols := by
    unfold RustAlloc.sizeOf; rw [hdi1]; rfl
  rw [hsz] at c5 c6 c8
  have hf2 : SameOutside st1.data.dmem st2.data.dmem X := c8.mono fun a ha => by
    rcases ha with ha | ha | ha
    · obtain ⟨i, hi, rfl⟩ := in_off' ha
      exact .inl (c5.2.1 i hi)
    · exact .inr (.inl ha)
    · exact .inr (.inr ha)
  have hnn : ∀ q, (st1.data.dmem.get? q).isSome → q ≠ reg st2.data .rax := fun q hq e => by
    have := c5.2.1 0 (by decide)
    rw [BitVec.add_zero, ← e] at this
    rw [this] at hq; exact absurd hq (by decide)
  refine .done _ ⟨hpc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsp2, hsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← fb8 hpre, off2, fb16]
  · refine KFix.step hpre hfx1 hcf2 (hfx1.fw.keep hf2 fun p hp j hj => hXm p.1 (by
      have := fws_off m p hp; omega) j hj) hf2 (fun a ha => ?_) (fun q hq => c6.2 q (hnn q hq))
      (hfx1.kd.trans hsv.2.1)
    rcases ha with ha | ha | ha
    · exact .inr ha
    · exact .inl (.inr (.inr (.inl ha)))
    · exact .inl (xk_win hpre d0 (by omega) (by omega) ha)
  · have hvw1 : WordsAt st1.data.dmem (F m) (valW m) := of_wsh (WordsAt.walk1 (wsh_of h.vw) hm1 hwf a1ww rfl
      (avoid_of (valW_off m) (by omega) (by decide)) (by decide))
    exact hvw1.keep hf2 fun p hp j hj => hXm p.1 (by have := valW_off m p hp; omega) j hj
  · exact (hcs2 .rbx rfl).trans ((reg_of hm1 a1bx).trans l176)
  · refine (hcs2 .r14 rfl).trans ((reg_of hm1 a1r14).trans ?_)
    show BinOp.apply .shl .W64 (E.load 0 176 8) (BitVec.ofNat 64 4) = _
    rw [l176]; rfl
  · exact (hcs2 .r15 rfl).trans ((reg_of hm1 a1r15).trans l168)
  · refine hsrc1.keep hf2 (fun o h1 h2 j hj => hXm o (by omega) j hj) (fun i hi hx => ?_)
      (c6.2 blk (hnn blk (by have := hsrc1.map 0 (by omega); rwa [BitVec.add_zero] at this)))
    rcases hx with hx | hx | hx
    · have := hsrc1.map i hi; rw [hx] at this; exact absurd this (by decide)
    · exact not_inRange_of_apart hsrc1.rg hsrc1.nw hbw hi hx
    · rw [inRange_iff (by omega)] at hx
      have hnw := hsrc1.nw
      unfold NoWrap at hnw
      have := h.fx.k0 _ (win_some hpre (a := blk + BitVec.ofNat 64 i) (by
        rw [inRange_iff (by omega)]; omega))
      rw [h.src.f0 i hi] at this; exact absurd this (by decide)
  · refine ⟨hne, c5.1, fun i hi => fresh0 hpre hfx1.fr hk1 (not_inRange_of_apart c5.2.2.2 c5.1 hbw hi) (c5.2.1 i hi),
      c5.2.2.1, c5.2.2.2, c6.1⟩
  · exact fresh_ap c5.2.1 c5.1 (by decide) hsrc1.map (by decide)

end

end X86.Pilot.LayoutOf
