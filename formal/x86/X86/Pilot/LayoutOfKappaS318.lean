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
open X86.Code.F.Layout_layout_of_b7fbef7d (code)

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

variable [XHostV] [AllocModel]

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

end

end X86.Pilot.LayoutOf
