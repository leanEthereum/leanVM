module

public import X86.Auto.ETWDefs
public import X86.Auto.ViewSpec

/-!
# `map_collect` for `eq_table` (`ETW`): the contract as views

`PreV`: the window (with the return slot) and the output's header owned; both headers, both slices, `mul`'s table and
`dispatch`'s statics read-only; pure facts. `PostV`: `PostB` over the window and the header with the result's block,
the block 16-byte aligned, the output a vector view of `val`. `specV` is the bridge from the contract `MCSpec` states
(`Pre`/`Post`, kept for `eqTableAutoS`'s hypothesis).
-/

namespace X86.Auto.ETW

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Auto.V
open X86.Pilot.EqTableSerial (El mulEl TblAt)
open X86.Pilot.VecLanes (G0 G1)
open X86.End (inTaskAddr)

@[expose] public section

section
variable [XHostV] [AllocModel] {D : Nat} {m m' : MachineData}

/-- The owned cells: the window with the return slot, the output's header. -/
def own (D : Nat) (m : MachineData) : List Rng := [(W (Kw D) m, stack + Kw D + 8), (outOf m, 24)]

/-- **The precondition as views.** -/
structure PreV (D : Nat) (m : MachineData) : Prop where
  sep : Sep m.dmem (own D m) (ro m ++ statics m)
  sp : stack + Kw D ≤ (rspOf m).toNat
  df : m.df = false
  al : (rspOf m).toNat % 16 = 8
  n0 : 0 < nOf m
  nB : 16 * nOf m ≤ 2 ^ 62
  hB : (nOf m - 1) / 1024 < lenV m.dmem (hOf m)
  lB : 0 < lenV m.dmem (lOf m)
  tAl : FieldMul.tableAddr.toNat % 16 = 0
  t0 : word m.dmem FieldMul.tableAddr = BitVec.ofNat 64 G0
  t1 : word m.dmem (FieldMul.tableAddr + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1
  z32 : (Labels.label X86.Code.F.New_call_4da59e2b.sym).toBitVec.toNat < 2 ^ 32
  it : ∀ x ∈ ro m, ¬ InRange x.1 x.2 (inTaskAddr m)

/-- **The postcondition as views.** -/
def PostV (D : Nat) (m m' : MachineData) : Prop :=
  PostB m m' [(W (Kw D) m, stack + Kw D), (outOf m, 24)] (blk m m') (16 * nOf m) ∧ (blk m m').toNat % 16 = 0 ∧
    VecV decPair m'.dmem (outOf m) (blk m m') (nOf m) (nOf m) (val m)

omit [XHostV] in
theorem inW {ro' : List Rng} (hS : Sep m.dmem (own D m) ro') {x : Rng} (hx : x ∈ ro') (hp : 0 < x.2) :
    In D m x.1 x.2 :=
  ⟨(hS.cell (List.mem_append_right _ hx)).1, (hS.cell (List.mem_append_right _ hx)).2.1,
    (hS.apart_ro (List.mem_cons_self ..) hx (Nat.succ_pos _) hp), (hS.cell (List.mem_append_right _ hx)).2.2,
    (hS.apart_ro (List.mem_cons_of_mem _ (List.mem_singleton_self _)) hx (Nat.succ_pos _) hp)⟩

theorem PreV.pre (h : PreV D m) : Pre D m := by
  have hS := h.sep
  have mw : (W (Kw D) m, stack + Kw D + 8) ∈ own D m := List.mem_cons_self ..
  have mo : (outOf m, 24) ∈ own D m := List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have cw := hS.cell (List.mem_append_left _ mw)
  have co := hS.cell (List.mem_append_left _ mo)
  have hhb : 0 < lenV m.dmem (hOf m) := by have := h.hB; omega
  have hr : ∀ i x, (ro m)[i]? = some x → x ∈ ro m ++ statics m := fun _ _ hx =>
    List.mem_append_left _ (List.mem_of_getElem? hx)
  exact ⟨⟨h.sp, cw.1, cw.2.1, cw.2.2, h.df⟩, h.al, h.n0, h.nB, co.1, co.2.1,
    ((hS.ap_own (i := 1) (j := 0) rfl rfl (by decide)).apart (Nat.succ_pos _) (Nat.succ_pos _)), co.2.2,
    inW hS (hr 0 _ rfl) (Nat.succ_pos _), inW hS (hr 1 _ rfl) (Nat.succ_pos _),
    inW hS (hr 2 _ rfl) (Nat.mul_pos (by decide) hhb), inW hS (hr 3 _ rfl) (Nat.mul_pos (by decide) h.lB), h.hB, h.lB,
    inW hS (hr 4 _ rfl) (Nat.succ_pos _), h.tAl, h.t0, h.t1, h.z32,
    hS.apart_ro mo (List.mem_append_right _ (statics_nt m)) (Nat.succ_pos _) (Nat.succ_pos _),
    hS.notIn (List.mem_append_right _ (statics_it m)) mo, h.it⟩

omit [XHostV] in
theorem Post.v (hq : Post D m m') : PostV D m m' := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := hq
  refine ⟨⟨⟨p8.mono fun a h => ?_, p9.2.1⟩, p9, p5, p6⟩, p4,
    VecV.ofWords p3 p1 rfl p2 (by have := p5.1; unfold NoWrap at this; omega) (Nat.le_refl _)
      fun i hi => Prod.ext (p7 i hi).1 (p7 i hi).2⟩
  rcases h with h | h | h | h
  · exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), h⟩
  · exact .inr (.inr (fresh_none p5.1 p5.2.1 h))
  · exact .inr (.inl h)
  · exact .inl ⟨_, List.mem_cons_self .., h⟩

/-- **The contract as views**, from the one `MCSpec` states. -/
theorem specV {e : Int64} (h : Spec e (fun d => Pre D d ∧ Amb (stack + Kw D) d) (Post D)) :
    Spec e (fun d => PreV D d ∧ Amb (stack + Kw D) d) (PostV D) := fun m hp =>
  (h m ⟨hp.1.pre, hp.2⟩).mono fun _ ⟨a, b, c⟩ => ⟨a, b, Post.v c⟩

end

end

end X86.Auto.ETW
