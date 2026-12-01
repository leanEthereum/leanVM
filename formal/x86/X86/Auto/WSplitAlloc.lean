module

public import X86.Auto.WSplitEntry
public import X86.Cfg.Sim2HeapLib
public import X86.Auto.EvArith
public import X86.Auto.VcL
public meta import X86.Auto.WSplitWalks
public meta import X86.Sym

/-!
# `split_stack`: `__rust_alloc`

`Keep`: the named values are the entry's registers. `InvA`: the block `g 19` (nonnull, 8-aligned, `16 n` bytes) fresh
since the entry and in the registry, the writes so far inside the window, `out` and the registry (`Eff`).
-/

namespace X86.Auto.WSplit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Auto.V
  X86.Code.F.Witness_split_stack_7bdb14c1

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- The named values at the entry. -/
def Keep (m : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 18 = reg m .r8 ∧ g 20 = plP m ∧ g 21 = qP m ∧ g 22 = reg m .rdx

/-- The writes so far: the window, `out`, the registry. -/
abbrev Wr (m : MachineData) (d : MachineData) : Prop :=
  Eff m.dmem d.dmem [(W 112 m, stack + 112), (outP m, 24)]

/-- The block. -/
def BlkA (m : MachineData) (d : MachineData) (p : BitVec 64) : Prop :=
  p ≠ 0 ∧ Fresh m.dmem d.dmem p (16 * nOf m) ∧ Adds m.dmem d.dmem p (16 * nOf m) ∧ p.toNat % 8 = 0

/-- After `__rust_alloc`. -/
def InvA (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Keep m g ∧ Wr m d ∧ BlkA m d (g 19)

omit [XHostV] [AllocModel] in
theorem none_of_kept' {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (h : d'.get? q = none) : d.get? q = none := by
  cases hq : d.get? q with
  | none => rfl
  | some x =>
    have := hk q (by rw [hq]; rfl)
    rw [h] at this
    exact absurd this (by decide)

omit [XHostV] in
/-- **`Eff` through the allocation**: the frame's writes, then the block and the allocator's window. -/
theorem effA (hv : PreV m) {d1 d2 : MachineData} (hk : Kept m.dmem d1.dmem)
    (hw : SameOutside m.dmem d1.dmem fun a => InRange (W 112 m) (stack + 112) a) {p : BitVec 64} {n : Nat}
    (hr : rspOf d1 = rspOf m - BitVec.ofNat 64 80) (hnw : NoWrap p n)
    (hnone : ∀ i < n, d1.dmem.get? (p + BitVec.ofNat 64 i) = none) (hsv : Kept d1.dmem d2.dmem)
    (hfr : SameOutside d1.dmem d2.dmem fun q => InRange p n q ∨ InRange base size q ∨
      InRange (X86.Pilot.RustAlloc.W d1) (stack + 32) q) :
    Eff m.dmem d2.dmem [(W 112 m, stack + 112), (outP m, 24)] := by
  have hsp := hv.sp
  have hrl := (rspOf m).isLt
  have hW : (X86.Pilot.RustAlloc.W d1).toNat = (rspOf m).toNat - (stack + 112) := by
    unfold X86.Pilot.RustAlloc.W
    rw [hr, BitVec.sub_sub, ← BitVec.ofNat_add, toNat_below (by omega)]
    omega
  have hWm : (W 112 m).toNat = (rspOf m).toNat - (stack + 112) := toNat_below hsp
  refine ⟨fun a ha => ?_, hk.trans hsv⟩
  have h1 : d1.dmem.get? a = m.dmem.get? a := hw a fun h => ha (.inl ⟨_, List.mem_cons_self .., h⟩)
  have h2 : d2.dmem.get? a = d1.dmem.get? a := hfr a (by
    rintro (h | h | h)
    · refine ha (.inr (.inr ?_))
      obtain ⟨i, hi, rfl⟩ := addr_of_range ((inRange_iff hnw).mp h).1 ((inRange_iff hnw).mp h).2
      exact none_of_kept' hk (hnone i hi)
    · exact ha (.inr (.inl h))
    · exact ha (.inl ⟨_, List.mem_cons_self .., by
        show InRange (W 112 m) (stack + 112) a
        rw [inRange_iff (by omega)] at h
        rw [inRange_iff (by omega)]
        omega⟩))
  exact h2.trans h1

/-- **`__rust_alloc`**: the block, from the entry (`n = 0` refuted). -/
theorem allocStep (hp : Placed code k)
    (hra : Spec (Labels.label X86.Code.F.Rustc_rust_alloc_f38707ec.sym) X86.Pilot.RustAlloc.Pre
      (NonNull X86.Pilot.RustAlloc.Post)) (hv : PreV m) :
    Eventually (stepX) (fun st => ∃ g, At2H k m 80 (Ow m) cA (InvA m) g st) ⟨m, Host.addrOf k⟩ := by
  have hE := entryH (k := k) hv
  have h0 := hv.n0
  unfold nOf at h0
  refine hE.walk hp wH (by walk_ret) ?_
  have hne : m.regs.get64 .r8 ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h
    unfold reg at h0
    have h00 : (0#64).toNat = 0 := rfl
    omega
  auto_leaves (fail "no ret") (auto_no [h0]) (
    refine fun st1 ⟨hm, hc, hpc⟩ => Eventually.mono (At2H.rustAlloc hE (win hv) (by omega)
      (relinE_match named cH.toCut cA.toCut hm) hpc hra rfl (σ0 := named) (res := [(.rax, 19)]) (resM := [])
      (lim := limOf wH.S1) allocOk allocFc ?_ fun st2 hq => ?_) fun st2 h => ⟨_, h⟩
    · rw [X86.Pilot.RustAlloc.alignOf, reg, hm.regs .rsi (.lit 8) (by decide +kernel), ev_lit]
      rfl
    · have hk1 := hE.kept.trans (hm.kept hE.wf)
      reg_of hm .rdi as hdi
      simp only [Fixed.r8 hE.fixed] at hdi
      have hn59 := hv.n59
      have hsz : X86.Pilot.RustAlloc.sizeOf st1.data = 16 * nOf m := by
        unfold X86.Pilot.RustAlloc.sizeOf reg
        rw [hdi, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
        · unfold nOf reg; omega
        · unfold nOf reg at hn59; omega
      have hrax : st2.data.regs.get64 .rax ≠ 0 := hq.2
      obtain ⟨⟨-, hok2, hsv⟩, h0'⟩ := hq
      obtain ⟨⟨hnw, hnone, hmap, hreg⟩, hal, hadds, hfr⟩ := hok2 h0'
      have hal8 : X86.Pilot.RustAlloc.alignOf st1.data = 8 := by
        rw [X86.Pilot.RustAlloc.alignOf, reg, hm.regs .rsi (.lit 8) (by decide +kernel), ev_lit]
        rfl
      rw [hsz] at hnw hnone hmap hreg hadds hfr
      rw [hal8] at hal
      have hwr := At2H.leafFr hE rfl hm (by decide +kernel)
      have hrsp : rspOf st1.data = rspOf m - BitVec.ofNat 64 80 := by
        rw [show rspOf st1.data = _ from At2H.argP hm (r := 0) (j := 17) (sz := 88) rfl .rsp 0 (by decide +kernel),
          At2H.frameBase hE, BitVec.add_zero]
      have hw' : SameOutside m.dmem st1.data.dmem fun a => InRange (W 112 m) (stack + 112) a := hwr.mono fun a h => by
        obtain ⟨c, hc, h⟩ := h
        rw [List.mem_singleton.mp hc] at h
        have hsp := hv.sp
        have hrl := (rspOf m).isLt
        have hn := hv.cell0.2.1
        unfold NoWrap at hn
        have hF : (Fb m).toNat = (rspOf m).toNat - 80 := toNat_below (by omega)
        have hWm : (W 112 m).toNat = (rspOf m).toNat - (stack + 112) := toNat_below hsp
        have h' : InRange (Fb m) 80 a := h
        rw [inRange_iff (by omega)] at h'
        show InRange (W 112 m) (stack + 112) a
        rw [inRange_iff (by omega)]
        omega
      have heff := effA hv hk1 hw' hrsp hnw hnone hsv.2.1 hfr
      have hlive : live st1.data.dmem = live m.dmem := AllocModel.live_congr fun i hi => hw' _ fun h =>
        not_in_apart hv.cell0.2.1 AllocModel.base_nw hv.cell0.2.2 (InRange.mono h (by omega)) (in_off base hi)
      have hfresh : Alloc.Fresh m.dmem st2.data.dmem (st2.data.regs.get64 .rax) (16 * nOf m) :=
        ⟨hnw, fun i hi => none_of_kept' hk1 (hnone i hi), hmap, hreg⟩
      have hadds' : Adds m.dmem st2.data.dmem (st2.data.regs.get64 .rax) (16 * nOf m) :=
        ⟨hadds.new, fun q hq => (hadds.keep q hq).trans (congrFun hlive q), (congrFun hlive _).symm.trans hadds.was⟩
      have hal' : BitVec.toNat (st2.data.regs.get64 .rax) % 8 = 0 := hal
      refine ⟨?_, aliases_var (by decide +kernel) _ _ _, ?_⟩
      · rw [show cA.heap.drop cH.heap.length = [bH] by decide +kernel, hsz]
        auto_vc [heapOf, bH, x16, reg, nOf, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq]
      · auto_vc [InvA, Keep, BlkA, Wr])

end

end

end X86.Auto.WSplit
