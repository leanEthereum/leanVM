module

public import X86.Pilot.NodeAggPlan13

/-!
# `Node::__aggregate_with`: the children's vectors, words and `MK` through a step

`lim_safeG`: a walk's frame writes are `SafeG B` when its offsets are below `G` or in `B`. `wkeepLim`: a frame word
outside a walk's writes is kept; `wkeepRA`: through `__rust_alloc`. `mkw_keep`: `MK` at the frame's words, and its
blocks, through a `SafeG B` change with `B` inside `MKFree`.
-/

namespace X86.Pilot.NodeAggPlan

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw

@[expose] public section

variable [XHostV] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- **A walk's frame writes are safe** when each written region offset is below `G` or at an offset in `B`. -/
theorem lim_safeG (hpre : Pre K Kc F m) {B : Nat → Prop} {d : DataMem} {lim : List (Nat × Nat × Nat)}
    (hl : ∀ p ∈ lim, 24 ≤ p.2.1 ∧ p.2.2 ≤ 1408 ∧ ∀ x, p.2.1 ≤ x → x < p.2.2 → x < 32 ∨ B (x - 32)) :
    SafeG B m d (InLim m lim) := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  intro q hx
  obtain ⟨p, hp, a, b⟩ := hx
  obtain ⟨l1, l2, l3⟩ := hl p hp
  have hq1 : (R0 m).toNat + 24 ≤ q.toNat := by omega
  have hq2 : q.toNat < (R0 m).toNat + 1408 := by omega
  refine .inl ⟨win_some hpre (q := q) (by rw [hw]; omega) (by omega), ?_⟩
  by_cases hx : q.toNat - (R0 m).toNat < 32
  · exact .inl (by omega)
  rcases l3 (q.toNat - (R0 m).toNat) (by omega) (by omega) with h | h
  · exact absurd h hx
  · exact .inr ⟨by omega, by rw [show q.toNat - (G m).toNat = q.toNat - (R0 m).toNat - 32 by omega]; exact h⟩

/-- A frame word outside a walk's writes, kept. -/
theorem wkeepLim (hpre : Pre K Kc F m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' (InLim m lim)) {lo hi : Nat}
    (hl : lim.all (fun p => decide (lo ≤ p.2.1) && decide (p.2.2 ≤ hi)) = true) {o : Nat} (ho : o + 8 ≤ 1376)
    (hout : o + 40 ≤ lo ∨ hi ≤ o + 32) : word d' (fa m o) = word d (fa m o) :=
  hf.word fun i hi' hx => by
    obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
    have := inLim_le hl hx
    rw [fa_add, fa_nat hpre (by omega)] at this
    omega

/-- A frame word through `__rust_alloc`, kept. -/
theorem wkeepRA (hpre : Pre K Kc F m) {d1 : MachineData} {st2 : MachineState} {N : Nat} (hA : RA K m d1 N st2)
    (hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24) (hk : Kept m.dmem d1.dmem) {o : Nat} (ho : o + 8 ≤ 1376) :
    word st2.data.dmem (fa m o) = word d1.dmem (fa m o) :=
  fwordG hpre hk (ra_safe hpre hsp1 hA.fr1 (fun _ => False)) hA.f ho fun _ _ h => h

/-- **`MK` at the frame's words through a change inside `MKFree`**, its blocks kept. -/
theorem mkw_keep (hpre : Pre K Kc F m) {B : Nat → Prop} (hB : ∀ o, B o → MKFree o) {d d' : DataMem}
    (hM : MK F m d (word d (fa m 312)) (word d (fa m 560)) (word d (fa m 104))) (hk0 : Kept m.dmem d)
    {X : BitVec 64 → Prop} (hS : SafeG B m d X) (hf : SameOutside d d' X) (hk : Kept d d')
    (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) :
    MK F m d' (word d' (fa m 312)) (word d' (fa m 560)) (word d' (fa m 104)) ∧
      mkBlks m d' (word d' (fa m 312)) (word d' (fa m 560)) (word d' (fa m 104)) =
        mkBlks m d (word d (fa m 312)) (word d (fa m 560)) (word d (fa m 104)) := by
  have e1 := fwordMK hpre hB hk0 hS hf (o := 312) (by omega) fun i hi => by unfold MKFree; omega
  have e2 := fwordMK hpre hB hk0 hS hf (o := 560) (by omega) fun i hi => by unfold MKFree; omega
  have e3 := fwordMK hpre hB hk0 hS hf (o := 104) (by omega) fun i hi => by unfold MKFree; omega
  rw [e1, e2, e3]
  exact ⟨mk_keepG hpre hB hM hk0 hS hf hk hlv, mkBlks_keepG hpre hB hM hk0 hS hf⟩

end

end X86.Pilot.NodeAggPlan
