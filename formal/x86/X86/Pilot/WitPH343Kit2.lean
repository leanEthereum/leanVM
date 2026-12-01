module

public import X86.Pilot.WitPH343Kit
public import X86.Pilot.WitPHMid

/-!
# `Witness::prove`'s head from 343: `Q343` and `T343` through a walk, a call and a block's write

`qWS`, `qCall`, `qBW` (the written block the head of the owned ones); `tWS`, `tCall`, `tBW`. `midSt`: a call that
writes its stack and a block, split (`WitPHMid.splitMid`) into a call writing its stack (`midCall`) and a write of
the block (`midBW`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt PsBytes)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **`Q343` through a walk writing a frame range** off the kept words. -/
theorem qWS {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {rs : List (BitVec 64 × Nat)} {st st1 : MachineState} (a : Q343 C R K m seg rl rs st)
    {lo n : Nat} (h : WS m lo n st st1)
    (hH : lo + n ≤ 64 ∨ (248 ≤ lo ∧ lo + n ≤ 368) ∨ (376 ≤ lo ∧ lo + n ≤ 584) ∨ 864 ≤ lo)
    (hT : lo + n ≤ 152 ∨ (168 ≤ lo ∧ lo + n ≤ 432) ∨ (464 ≤ lo ∧ lo + n ≤ 560) ∨ 1776 ≤ lo)
    (hrbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp) : Q343 C R K m seg rl rs st1 := by
  have hh := h.lhi
  have kf : ∀ x, (x = 784 ∨ x = 792 ∨ x = 808 ∨ x = 816) ∨ (x = 400 ∨ x = 408 ∨ x = 128 ∨ x = 416 ∨ x = 1440 ∨
      x = 1448 ∨ x = 1464 ∨ x = 1472) → fw m st1.data.dmem x = fw m st.data.dmem x := fun x hx =>
    hwFw hK hpre h (by omega) (by omega)
  refine ⟨hkWSy hK hpre a.hk h hH hrbp, hwTr hK hpre a.hk.sep h a.tr, ktWS hK hpre a.kt h hT, ?_⟩
  rw [old_eq fun o ho => kf o (.inl ho), ob343_eq fun x hx => kf x (.inr hx)]
  exact a.ob.keep (hwPs hK hpre a.hk.sep h)

/-- **`Q343` through a walk to a call site and a call** whose slot misses the kept words. -/
theorem qCall {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {rs : List (BitVec 64 × Nat)} {st st1 st2 : MachineState} (a : Q343 C R K m seg rl rs st)
    (h : CS m 8 st st1) {o n w : Nat} (hx : CXOk K o n w) (ho : (n = 0 ∧ o = 32) ∨ (864 ≤ o ∧ o + n ≤ 1472))
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hf : SameOutside st1.data.dmem st2.data.dmem (CX m o n w st1.data)) (hk : Kept st1.data.dmem st2.data.dmem)
    (hlv : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q)
    (hcf2 : CallFrame st.data (PB m) (svWs m) st2.data)
    (hrbp : st2.data.regs.get64 .rbp = st.data.regs.get64 .rbp) : Q343 C R K m seg rl rs st2 := by
  have bd := a.hk.bd
  have kf : ∀ x, (x = 784 ∨ x = 792 ∨ x = 808 ∨ x = 816) ∨ (x = 400 ∨ x = 408 ∨ x = 128 ∨ x = 416 ∨ x = 1440 ∨
      x = 1448 ∨ x = 1464 ∨ x = 1472) → fw m st2.data.dmem x = fw m st.data.dmem x := fun x hx' =>
    hcFw hK hpre bd h hx hf (by omega) (by omega) (by omega)
  refine ⟨hkCall hK hpre a.hk h (by decide) hx (by omega) hsp2 hf hk hlv hcf2 hrbp,
    hcTr hK hpre bd a.hk.sep h hx hf hk hlv a.tr, ktCall hK hpre bd a.kt h hx ho hf hk hlv, ?_⟩
  rw [old_eq fun o ho => kf o (.inl ho), ob343_eq fun x hx => kf x (.inr hx)]
  exact a.ob.keep (hcPsSame hK hpre bd a.hk.sep h hx hf)

/-- **`Q343` through a write of its first owned block.** -/
theorem qBW {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {rs : List (BitVec 64 × Nat)} {p : BitVec 64} {n : Nat} {st st1 : MachineState}
    (a : Q343 C R K m seg rl ((p, n) :: rs) st) (h : BW m p n st st1)
    (hrbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp) : Q343 C R K m seg rl ((p, n) :: rs) st1 := by
  have kf : ∀ x, (x = 784 ∨ x = 792 ∨ x = 808 ∨ x = 816) ∨ (x = 400 ∨ x = 408 ∨ x = 128 ∨ x = 416 ∨ x = 1440 ∨
      x = 1448 ∨ x = 1464 ∨ x = 1472) → fw m st1.data.dmem x = fw m st.data.dmem x := fun x hx =>
    bwFw hK hpre h (by omega)
  obtain ⟨hA, -, -⟩ := OwnB.head a.ob
  refine ⟨bwHK hK hpre a.hk h (fun o ho hn ho2 => (hA o (List.mem_append_right _ ho) hn ho2).symm) hrbp,
    bwTr h a.tr,
    ktBW hK hpre a.kt h fun r hr hn hr2 => (hA r (List.mem_append_left _ (List.mem_append_right _ hr)) hn hr2).symm,
    ?_⟩
  rw [old_eq fun o ho => kf o (.inl ho), ob343_eq fun x hx => kf x (.inr hx)]
  exact a.ob.keep (bwPs h)

/-- **`T343` through a walk writing a frame range** off the lengths and the first table's header. -/
theorem tWS {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {i : Nat} {st st1 : MachineState} (a : T343 m i st.data.dmem) {lo n : Nat} (h : WS m lo n st st1)
    (hlo : lo + n ≤ 3072 ∨ 3088 ≤ lo) (h1 : i = 1 → lo + n ≤ 8256 ∨ 8280 ≤ lo) : T343 m i st1.data.dmem := by
  have hh := h.lhi
  refine ⟨a.lt, (hwFw hK hpre h (by omega) (by omega)).trans a.l0, (hwFw hK hpre h (by omega) (by omega)).trans a.l1,
    fun hi => ?_⟩
  have t := a.t0 hi
  have h1' := h1 hi
  unfold ab at t ⊢
  rw [aG] at t ⊢
  exact hwOwn hK hpre h (by omega) (by omega) t

/-- **`T343` through a walk to a call site and a call** whose slot misses the lengths and the header. -/
theorem tCall {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {i : Nat} {st st1 st2 : MachineState} (bd : Body K m st) (a : T343 m i st.data.dmem) (h : CS m 8 st st1)
    {o n w : Nat} (hx : CXOk K o n w) (ho : o + n ≤ 3072)
    (hf : SameOutside st1.data.dmem st2.data.dmem (CX m o n w st1.data)) (hk : Kept st1.data.dmem st2.data.dmem)
    (hlv : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q) :
    T343 m i st2.data.dmem := by
  have h32 := hx.o32
  refine ⟨a.lt, (hcFw hK hpre bd h hx hf (by omega) (by omega) (by omega)).trans a.l0,
    (hcFw hK hpre bd h hx hf (by omega) (by omega) (by omega)).trans a.l1, fun hi => ?_⟩
  have t := a.t0 hi
  unfold ab at t ⊢
  rw [aG] at t ⊢
  exact hcOwn hK hpre bd h hx hf hk hlv (by omega) (by omega) (by omega) t

/-- **`T343` through a write of a block** apart from the first table's. -/
theorem tBW {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {i : Nat} {p : BitVec 64} {n : Nat} {st st1 : MachineState} (a : T343 m i st.data.dmem) (h : BW m p n st st1)
    (hA : i = 1 → ∀ r ∈ tbs m st.data.dmem i, n ≠ 0 → r.2 ≠ 0 → Apart r.1 r.2 p n) : T343 m i st1.data.dmem := by
  refine ⟨a.lt, (bwFw hK hpre h (by omega)).trans a.l0, (bwFw hK hpre h (by omega)).trans a.l1, fun hi => ?_⟩
  have t := a.t0 hi
  have hA' := hA hi
  subst hi
  have e : ab m 8224 = G m + BitVec.ofNat 64 (32 + 8224) := by unfold ab; rw [aG]
  rw [e] at t ⊢
  refine bwOwn hK hpre h (by omega) t fun hc hn => ?_
  have := hA' (vb st.data.dmem (ab m 8224)) (by simp [tbs]) hn (by simp only [vb]; rw [e]; omega)
  rwa [e] at this

end

end

end X86.Pilot.WitPHead
