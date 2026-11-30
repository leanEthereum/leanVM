module

public import X86.Pilot.AHxCaTail
public import X86.Pilot.GPowNoteGoi
public import X86.Pilot.GPowNoteTail
public import X86.Pilot.GPowNoteShort

/-!
# `apply_hint`, arm 5: through `GPow::extend`

`powM_lt`, `powM_congr`: the model's powers below the old length are the old ones, and depend on them only. `extPre`:
`extend`'s precondition at its call (`ECall`), from `BP` (`GPowN.GPowOk.frame`, `GPowN.awaySub`). `extMem`: the
`Mem`'s facts and model at `extend`'s return (`AHx.MemAt.foreign`, the change `GPowX.Chg` missing the `Mem` by `BP.sep`
and `BP.aw`).
-/

namespace X86.Pilot.AHxCa

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv X86.Pilot.ExtKit
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (withMem)

@[expose] public section

theorem powM_lt {p : Nat → BitVec 64} {a k : Nat} (hk : k < a) : GPowX.powM p a k = p k := by
  cases k with
  | zero => rfl
  | succ k => simp only [GPowX.powM, hk, ↓reduceIte]

theorem powM_congr {p p' : Nat → BitVec 64} {a : Nat} (h : ∀ j < a, p j = p' j) (ha : 0 < a) :
    ∀ k, GPowX.powM p a k = GPowX.powM p' a k
  | 0 => h 0 ha
  | k + 1 => by
    simp only [GPowX.powM]
    by_cases hk : k + 1 < a
    · simp only [hk, ↓reduceIte]; exact h _ hk
    · simp only [hk, ↓reduceIte]; rw [powM_congr h ha k]

variable [AllocModel]

/-- The bytes `extend` may free are outside the arm's window. -/
theorem fr_notWin {m : MachineData} (hb : BP m) {q : BitVec 64} (h : GPowX.Fr m.dmem (gOf m) q) : ¬WinN N m q :=
  fun hw => by
  have wn := hb.mem.stk.wNw
  rcases h with h | h
  · obtain ⟨i1, i2⟩ := inRange_eq h
    rw [← i2] at hw
    exact not_inRange_of_apart hb.aw.hp hb.gp.pNw wn i1 hw
  · by_cases hn : GPowX.mN m.dmem (gOf m + BitVec.ofNat 64 56) = 0
    · rw [hn] at h; unfold InRange at h; omega
    · obtain ⟨i1, i2⟩ := inRange_eq h
      rw [← i2] at hw
      exact not_inRange_of_apart (hb.aw.hc hn) (hb.gp.crs.tbl hn).2.1 wn i1 hw

/-- The `GPow`'s headers are outside the arm's window. -/
theorem hdr_notWin {m : MachineData} (hb : BP m) {q : BitVec 64} (h : InRange (gOf m) 88 q) : ¬WinN N m q :=
  fun hw => by
  obtain ⟨i1, i2⟩ := inRange_eq h
  rw [← i2] at hw
  exact not_inRange_of_apart hb.aw.hs hb.gp.sNw hb.mem.stk.wNw i1 hw

/-- **`extend`'s precondition at its call**, and the `GPow`'s headers and powers there the entry's. -/
theorem extPre {m : MachineData} (hb : BP m) (hcc : cc m < 2 ^ 28) {d : MachineData} (hE : ECall m d) :
    GPowX.Pre d ∧ ptrW d.dmem (gOf m) = ptrW m.dmem (gOf m) ∧ capW d.dmem (gOf m) = capW m.dmem (gOf m) ∧
      lenW d.dmem (gOf m) = lenW m.dmem (gOf m) ∧
      (∀ j < capW m.dmem (gOf m), GPowX.pw d.dmem (gOf m) j = GPowX.pw m.dmem (gOf m) j) ∧
      GPowX.mP d.dmem (gOf m + BitVec.ofNat 64 56) = GPowX.mP m.dmem (gOf m + BitVec.ofNat 64 56) ∧
      GPowX.mN d.dmem (gOf m + BitVec.ofNat 64 56) = GPowX.mN m.dmem (gOf m + BitVec.ofNat 64 56) := by
  obtain ⟨g1, g2, g3, g4⟩ := AHxLimb.geo hb.mem
  have hNc : N = 4296 := rfl
  have hal := hb.mem.al
  have hwn := hb.mem.stk.wNw
  obtain ⟨gp1, e8, ec, el, epw, hiIs1, hiP1, hcIs1, hcP1⟩ :=
    GPowN.GPowOk.frame hb.gp hb.aw hwn hb.mem.stk.wG hE.so hE.kp
  have hiN1 : GPowX.mN d.dmem (gOf m + BitVec.ofNat 64 24) = GPowX.mN m.dmem (gOf m + BitVec.ofNat 64 24) := hiIs1.1
  have hcN1 : GPowX.mN d.dmem (gOf m + BitVec.ofNat 64 56) = GPowX.mN m.dmem (gOf m + BitVec.ofNat 64 56) := hcIs1.1
  have aw1 := GPowN.awayCongr hb.aw e8 ec hiP1 hiN1 hcP1 hcN1
  have eWE : (GPowX.WE d).toNat = (rspOf m).toNat - 208 - (stack + 280) := by
    unfold GPowX.WE; rw [hE.rsp, toNat_below (by rw [g2]; omega_only [g3, hNc]), g2]
  have wM : Mapped d.dmem (W N m) (stack + N + 8) := hb.mem.stk.wMap.of_kept hE.kp
  have hs : GPowX.selfOf d = gOf m := hE.rdi
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hE.df, ?_, ?_, ?_, ?_⟩, e8, ec, el, epw, hcP1, hcN1⟩
  · rw [hE.rsp, g2]; omega_only [g3, hNc]
  · rw [hE.rsp, g2]; omega_only [hal, g3, hNc]
  · exact mapped_sub wM hwn (by rw [eWE, g1]; omega_only [g3, hNc]) (by rw [eWE, g1]; omega_only [g3, hNc])
  · unfold NoWrap; rw [eWE]; omega_only [g3, g4, g1, hNc]
  · exact apart_symm (LogBelow.apart_in (apart_symm hb.mem.stk.wG) (by rw [eWE, g1]; omega_only [g3, hNc])
      (by rw [eWE, g1]; omega_only [g3, hNc]))
  · rw [hs]; exact gp1
  · rw [hs]; exact GPowN.awaySub aw1 (by rw [eWE, g1]; omega_only [g3, hNc]) (by rw [eWE, g1]; omega_only [g3, hNc])
  · show (reg d .rsi).toNat < 2 ^ 30
    rw [hE.rsi, BitVec.toNat_ofNat]; omega
  · rw [hs, hcIs1.2.1]; exact hb.cl

/-- **The `Mem` at `extend`'s return**: its facts and model the entry's. -/
theorem extMem {m : MachineData} (hb : BP m) (hcc : cc m < 2 ^ 28) {d e : MachineData} (hE : ECall m d)
    (hq : GPowX.Post d e) : MemAt N (withMem m e.dmem) (MOf m) ∧ memOf e.dmem (MOf m) = memOf m.dmem (MOf m) := by
  obtain ⟨g1, g2, g3, g4⟩ := AHxLimb.geo hb.mem
  have hNc : N = 4296 := rfl
  obtain ⟨-, e8, ec, -, -, hcP, hcN⟩ := extPre hb hcc hE
  obtain ⟨-, -, -, -, -, -, hgl, -, -⟩ := hq
  have hs : GPowX.selfOf d = gOf m := hE.rdi
  rw [hs] at hgl
  have frE : ∀ q, GPowX.Fr d.dmem (gOf m) q ↔ GPowX.Fr m.dmem (gOf m) q := fun q => by
    unfold GPowX.Fr; rw [e8, ec, hcP, hcN]
  have sNw := hb.gp.sNw
  unfold NoWrap at sNw
  have eWE : (GPowX.WE d).toNat = (rspOf m).toNat - 208 - (stack + 280) := by
    unfold GPowX.WE; rw [hE.rsp, toNat_below (by rw [g2]; omega_only [g3, hNc]), g2]
  have weW : ∀ q, InRange (GPowX.WE d) (stack + 280) q → WinN N m q := fun q h => by
    unfold WinN
    rw [X86.Sym.inRange_iff (by rw [eWE]; omega_only [g3, g4, g1, hNc]), eWE] at h
    rw [X86.Sym.inRange_iff g4, g1]
    omega_only [h, g3, hNc]
  have hdrM : ∀ q, WinN N m q → ¬InRange (MOf m) 144 q := fun q hw hM => by
    obtain ⟨i1, i2⟩ := inRange_eq hM
    rw [← i2] at hw
    exact not_inRange_of_apart hb.mem.hW hb.mem.hNw hb.mem.stk.wNw i1 hw
  have nonM : ∀ q, m.dmem.get? q = none → ¬InRange (MOf m) 144 q ∧ ¬InMem m.dmem (MOf m) q := fun q h =>
    ⟨fun hM => by
      obtain ⟨i1, i2⟩ := inRange_eq hM
      have := hb.mem.hMap _ i1
      rw [i2, h] at this
      exact absurd this (by decide), AHxBd.notMem_reg hb.mem.inv (.inr h)⟩
  have hY : ∀ q, (WinN N m q ∨ GPowX.Chg d.dmem (gOf m) (GPowX.WE d) (stack + 280) q) →
      ¬InRange (MOf m) 144 q ∧ ¬InMem m.dmem (MOf m) q := fun q h => by
    rcases h with h | h | h | h | h | h | h
    · exact ⟨hdrM q h, hb.mem.notMemQ h⟩
    · exact hb.sep q (.inl (by unfold InRange at h ⊢; omega))
    · refine hb.sep q (.inl ?_)
      rw [X86.Sym.inRange_iff (by rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]; omega),
        X86.Sym.toNat_add_ofNat _ _ (by omega)] at h
      rw [X86.Sym.inRange_iff sNw]
      omega
    · exact hb.sep q (.inr ((frE q).1 h))
    · refine ⟨fun hM => ?_, AHxBd.notMem_reg hb.mem.inv (.inl h)⟩
      obtain ⟨i1, i2⟩ := inRange_eq hM
      rw [← i2] at h
      exact not_inRange_of_apart hb.mem.hG hb.mem.hNw base_nw i1 h
    · exact ⟨hdrM q (weW q h), hb.mem.notMemQ (weW q h)⟩
    · refine nonM q ?_
      rcases hm : m.dmem.get? q with _ | x
      · rfl
      · have := hE.kp q (by rw [hm]; rfl)
        rw [h] at this
        exact absurd this (by decide)
  have notFr : ∀ q, ¬GPowX.Fr m.dmem (gOf m) q → ¬GPowX.Fr d.dmem (gOf m) q := fun q h h' => h ((frE q).1 h')
  have inM : ∀ b ∈ memBlocks m.dmem (MOf m), b.2 ≠ 0 → ∀ i < b.2,
      ¬GPowX.Fr m.dmem (gOf m) (b.1 + BitVec.ofNat 64 i) :=
    fun b hb' _ i hi hF => (hb.sep _ (.inr hF)).2 ⟨b, hb', AHxBh.inRn b.1 hi⟩
  have mpd : ∀ b ∈ memBlocks m.dmem (MOf m), b.2 ≠ 0 → Mapped d.dmem b.1 b.2 := fun b hb' h0 =>
    (hb.mem.inv.own b hb' h0).1.of_kept hE.kp
  have hlv : ∀ q, live d.dmem q = live m.dmem q := live_eq hE.so (AHxBd.base_notWinN (a := m) hb.mem rfl)
  exact AHx.MemAt.foreign hb.mem (d := withMem m e.dmem) rfl rfl (hE.so.trans hgl.so) hY
    (fun b hb' h0 => by
      have h1 := inM b hb' h0 0 (Nat.pos_of_ne_zero h0)
      rw [BitVec.add_zero] at h1
      have h2 := mpd b hb' h0 0 (Nat.pos_of_ne_zero h0)
      rw [BitVec.add_zero] at h2
      show live e.dmem b.1 = _
      rw [hgl.lv _ (notFr _ h1) h2, hlv])
    (fun b hb' h0 i hi => hgl.mp _ (notFr _ (inM b hb' h0 i hi)) (mpd b hb' h0 i hi))
    (fun i hi => hgl.mp _ (notFr _ (fun hF => fr_notWin hb hF (by
        unfold WinN
        exact AHxBh.inRn _ hi)))
      ((hb.mem.stk.wMap.of_kept hE.kp) i hi))
    (fun i hi => hgl.mp _ (notFr _ (fun hF => (hb.sep _ (.inr hF)).1 (AHxBh.inRn _ hi)))
      ((hb.mem.hMap.of_kept hE.kp) i hi))

end

end X86.Pilot.AHxCa
