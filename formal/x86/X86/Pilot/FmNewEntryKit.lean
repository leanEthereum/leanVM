module

public import X86.Pilot.FmNewInv
public import X86.Pilot.RustAllocKit

/-!
# `leaf::Formula::new`: the entry's lemmas

The branch conditions as numbers (`eqz_true`, `eqz_false`, `ite_toNat`), the entry's environment (`EE`: the frame and
the `Block`), `__rust_alloc`'s stack below the frame (`rstk`), and the bytes the allocator keeps: the frame below the
stack arguments (`alloc_frame`) and those the call only reads (`alloc_ro`).
-/

namespace X86.Pilot.FmNew

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg X86.Pilot.RustAllocKit
open X86.Pilot.LeafBalanceModel (Tm Blk Fm)

@[expose] public section

section
variable [XHostV]

theorem eqz_true {E : Env} {s : Sym} (h : (SBool.cmp .eq .W64 (.bin .and .W64 s s) (.lit 0)).eval E = true) :
    (s.eval E).toNat = 0 := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
  rw [h]
  rfl

theorem eqz_false {E : Env} {s : Sym} (h : (SBool.cmp .eq .W64 (.bin .and .W64 s s) (.lit 0)).eval E = false) :
    (s.eval E).toNat ≠ 0 := fun h0 => by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
    beq_eq_false_iff_ne] at h
  exact h (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))

theorem ite_toNat (E : Env) (a b : Sym) :
    ((Sym.ite (.cmp .ult .W64 a b) a b).eval E).toNat = min (a.eval E).toNat (b.eval E).toNat := by
  simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq]
  split <;> omega

end

theorem shl4 (n : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

variable [XHostV] [AllocModel] {K : Nat} {b : Blk}

omit [AllocModel] in
theorem accN_zero (m : MachineData) : accN b m 0 = ([], betaOf m) := rfl

/-- The entry's environment: the frame, the `Block`. -/
noncomputable abbrev EE (m : MachineData) (r : BitVec 64) : Env :=
  Env.ofMachine m [(F m, 152), (blkP m, 80)] (fun _ => 0) r

theorem blkGeo {m : MachineData} (hpre : Pre K b m) :
    (F m).toNat + 152 ≤ (blkP m).toNat ∨ (blkP m).toNat + 80 ≤ (F m).toNat := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geoN hpre
  have hbw : Apart (W K m) (stack + K + 8) (blkP m) 80 :=
    apart_of_out hpre.stk.wNw (by omega) (by decide) fun i hi => (hpre.blk i hi).2.1
  have hba := hpre.bArgs
  unfold Apart at hbw hba
  rw [g5] at hba
  omega

theorem ee_wf {m : MachineData} (hpre : Pre K b m) {r : BitVec 64} : (EE m r).WF := by
  have hfm := frameN hpre (Kept.refl _)
  have hblm : Mapped m.dmem (blkP m) 80 := fun i hi => (hpre.blk i hi).1
  have hfn := fNw hpre
  have hbn := hpre.blkNw
  have hfb := blkGeo hpre
  unfold NoWrap at hfn hbn
  env_auto

omit [AllocModel] in
theorem ee_match {m : MachineData} {r : BitVec 64} : Match (EE m r) SE m :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 128).trans (f128 m)).symm,
    ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial

theorem ee_load0 {m : MachineData} (hpre : Pre K b m) {r : BitVec 64} {o : Nat} (ho : o + 8 ≤ 152) :
    (EE m r).load 0 o 8 = word m.dmem (F m + BitVec.ofNat 64 o) :=
  load_eq (r := 0) rfl (frameN hpre (Kept.refl _)) ho

theorem ee_load1 {m : MachineData} (hpre : Pre K b m) {r : BitVec 64} {o : Nat} (ho : o + 8 ≤ 80) :
    (EE m r).load 1 o 8 = word m.dmem (blkP m + BitVec.ofNat 64 o) :=
  load_eq (r := 1) rfl (fun i hi => (hpre.blk i hi).1) ho

theorem ee_len {m : MachineData} (hpre : Pre K b m) {r : BitVec 64} :
    (EE m r).load 1 32 8 = BitVec.ofNat 64 b.coords.length := by
  rw [ee_load1 hpre (by decide)]
  have := hpre.coords.nc
  unfold lenAt at this
  rw [← add_ofNat_add] at this
  rw [← this, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `__rust_alloc`'s stack below the frame. -/
theorem rstk {m : MachineData} (hpre : Pre K b m) : RStk 128 m := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geoN hpre
  have hwn := hpre.stk.wNw
  have hwG := hpre.stk.wG
  unfold NoWrap at hwn
  unfold Apart at hwG
  have hW : (WR 128 m).toNat = (rspOf m).toNat - (stack + 32 + 128) := toNat_below (by omega)
  obtain ⟨m1, n1⟩ := part_ok hpre.stk.wMap hpre.stk.wNw (Kept.refl _) (b := WR 128 m) (n := stack + 40 + 128)
    (by omega) (by omega)
  refine ⟨by omega, m1, n1, ?_, hpre.stk.df⟩
  unfold Apart
  omega

omit [XHostV] in
theorem fresh_none {d d' : DataMem} {p a : BitVec 64} {n : Nat} (hF : Fresh d d' p n) (h : InRange p n a) :
    d.get? a = none := by
  have hnw := hF.1
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at h
  have := hF.2.1 (a.toNat - p.toNat) (by omega)
  rwa [show p + BitVec.ofNat 64 (a.toNat - p.toNat) = a by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this

theorem frame_win {m : MachineData} (hpre : Pre K b m) {q : BitVec 64} (h1 : (F m).toNat ≤ q.toNat)
    (h2 : q.toNat < (F m).toNat + 128) : InRange (W K m) (stack + K) q := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geoN hpre
  rw [inRange_iff (by omega)]
  omega

/-- **The frame below the stack arguments**, kept by `__rust_alloc`. -/
theorem alloc_frame {m : MachineData} (hpre : Pre K b m) {d1 d2 : DataMem} {p : BitVec 64} {n : Nat}
    (hF : Fresh m.dmem d2 p n)
    (hf : SameOutside d1 d2 fun q => InRange p n q ∨ InRange base size q ∨ InRange (WR 128 m) (stack + 32) q)
    {o : Nat} (ho : o < 136) : d2.get? (F m + BitVec.ofNat 64 o) = d1.get? (F m + BitVec.ofNat 64 o) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geoN hpre
  have hfn := fNw hpre
  have hwG := hpre.stk.wG
  have hbN := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hfn hbN
  unfold Apart at hwG
  have hW : (WR 128 m).toNat = (rspOf m).toNat - (stack + 32 + 128) := toNat_below (by omega)
  refine hf _ fun h => ?_
  rcases h with h | h | h
  · exact RustAlloc.not_fresh hF (frameN hpre (Kept.refl _) o (by omega)) h
  · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
  · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega

/-- **A byte the call only reads**, kept by `__rust_alloc`. -/
theorem alloc_ro {m : MachineData} (hpre : Pre K b m) {d1 d2 : DataMem} {p : BitVec 64} {n : Nat}
    (hF : Fresh m.dmem d2 p n)
    (hf : SameOutside d1 d2 fun q => InRange p n q ∨ InRange base size q ∨ InRange (WR 128 m) (stack + 32) q)
    {q : BitVec 64} (h : RoN K m q) : d2.get? q = d1.get? q := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geoN hpre
  have hwn := hpre.stk.wNw
  unfold NoWrap at hwn
  have hW : (WR 128 m).toNat = (rspOf m).toNat - (stack + 32 + 128) := toNat_below (by omega)
  refine hf _ fun h' => ?_
  rcases h' with h' | h' | h'
  · exact RustAlloc.not_fresh hF h.1 h'
  · exact h.2.2.1 h'
  · rw [inRange_iff (by omega)] at h'
    exact h.2.1 (by rw [inRange_iff (by omega)]; exact ⟨by omega, by omega⟩)

end

end X86.Pilot.FmNew
