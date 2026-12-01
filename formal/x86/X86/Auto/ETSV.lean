module

public import X86.Auto.ETSDefs
public import X86.Auto.ViewSpec

/-!
# `multilinear::eq_table_serial`'s contract as views

`PreV`: the window (with the return slot) and the output's header owned, `r` and `mul`'s table read-only, and pure
facts. `PostV`: `PostB` over the window and the header with the result's block, the block 16-byte aligned, the output a
vector view of `eqT r n`. `specV` is the bridge from the program theorem's contract (`Pre`/`Post`, kept for
`eqTableSerialAuto` and its callers `BasisEq*`, `FromSums*`, `SweepBS`, `SweepHP*`).
-/

namespace X86.Auto.ETS

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Auto.V
open X86.Pilot.EqTableSerial (outOf rP nOf rV lenOf szOf blk eqT TblAt)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

section
variable [XHost] [AllocModel] {m m' : MachineData}

/-- The owned cells: the window with the return slot, the output's header. -/
def own (m : MachineData) : List Rng := [(W 96 m, stack + 104), (EqTableSerial.outOf m, 24)]

/-- The read-only cells: `r`, `mul`'s table. -/
def ro (m : MachineData) : List Rng := [(rP m, 16 * nOf m), (T, 16)]

/-- **The precondition as views.** -/
structure PreV (m : MachineData) : Prop where
  sep : Sep m.dmem (own m) (ro m)
  sp : stack + 96 ≤ (rspOf m).toNat
  df : m.df = false
  n0 : 0 < nOf m
  n58 : nOf m ≤ 58
  tAl : T.toNat % 16 = 0
  t0 : word m.dmem T = BitVec.ofNat 64 G0
  t1 : word m.dmem (T + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1

/-- **The postcondition as views.** -/
def PostV (m m' : MachineData) : Prop :=
  PostB m m' [(W 96 m, stack + 96), (EqTableSerial.outOf m, 24)] (blk m m') (szOf m) ∧ (blk m m').toNat % 16 = 0 ∧
    VecV decPair m'.dmem (EqTableSerial.outOf m) (blk m m') (lenOf m) (lenOf m) (eqT (rV m) (nOf m))

theorem PreV.pre (h : PreV m) : Pre m := by
  have mw : (W 96 m, stack + 104) ∈ own m := List.mem_cons_self ..
  have mo : (EqTableSerial.outOf m, 24) ∈ own m := List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have mr : (rP m, 16 * nOf m) ∈ ro m := List.mem_cons_self ..
  have mt : (T, 16) ∈ ro m := List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have cw := h.sep.cell (List.mem_append_left _ mw)
  have co := h.sep.cell (List.mem_append_left _ mo)
  have cr := h.sep.cell (List.mem_append_right _ mr)
  have ct := h.sep.cell (List.mem_append_right _ mt)
  have hp : 0 < 16 * nOf m := by have := h.n0; omega
  have s1 : 0 < stack + 104 := Nat.succ_pos _
  exact ⟨⟨h.sp, cw.1, cw.2.1, cw.2.2, h.df⟩, h.n58, co.1, co.2.1,
    ((h.sep.ap_own (i := 1) (j := 0) rfl rfl (by decide)).apart (Nat.succ_pos _) s1), co.2.2, cr.1, cr.2.1,
    h.sep.apart_ro mw mr s1 hp, cr.2.2, h.sep.apart_ro mo mr (Nat.succ_pos _) hp, ct.1, ct.2.1, h.tAl, h.t0, h.t1,
    h.sep.apart_ro mw mt s1 (Nat.succ_pos _), ct.2.2, h.sep.apart_ro mo mt (Nat.succ_pos _) (Nat.succ_pos _)⟩

omit [XHost] in
theorem Post.v (hq : Post m m') : PostV m m' := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := hq
  refine ⟨⟨⟨p8.mono fun a h => ?_, p9.2.1⟩, p9, p5, p6⟩, p4,
    VecV.ofWords p3 p1 rfl p2 (by have := p5.1; unfold NoWrap szOf at this; omega) (Nat.le_refl _)
      fun i hi => Prod.ext (p7 i hi).1 (p7 i hi).2⟩
  rcases h with h | h | h | h
  · exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), h⟩
  · exact .inr (.inr (fresh_none p5.1 p5.2.1 h))
  · exact .inr (.inl h)
  · exact .inl ⟨_, List.mem_cons_self .., h⟩

/-- **The contract as views**, from the program theorem's. -/
theorem specV {e : Int64} (h : Spec e Pre Post) : Spec e PreV PostV := fun m hp =>
  (h m hp.pre).mono fun _ ⟨a, b, c⟩ => ⟨a, b, Post.v c⟩

end

end

end X86.Auto.ETS
