module

public import X86.Pilot.FvPNodePre1

/-!
# `leanvm_fv_prove`: the node's ranges apart

At the node's entry, its ranges are 1480's (`roL_eq`, `wrL_eq`): frame ranges, data memory at the entry, placed as
numbers; heap ranges, blocks of `hpL` or their elements (`HR`: fresh, not wrapping, data memory, apart from the
registry), pairwise apart by `NF.sep` (`hp_split`). `ro_map`, `ro_sep`, `ro_all`, `w_sep`: the node's `roMap`,
`roSep`, `roAll`, `wSep`.
-/

namespace X86.Pilot.FvPNode

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NodeAggModel
open X86.Pilot.NodeAggCallees X86.Pilot.NodeAggKit X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPMem
open X86.Pilot.FvPCuts X86.Pilot.FvPOwn

@[expose] public section

section
variable [AllocModel]

/-- **A heap range**: fresh, not wrapping, data memory, apart from the registry where nonempty. -/
structure HR (m : MachineData) (d' : DataMem) (a : BitVec 64 × Nat) : Prop where
  fr : Fr m a.1 a.2
  nw : NoWrap a.1 a.2
  map : Mapped d' a.1 a.2
  reg : a.2 ≠ 0 → Apart a.1 a.2 base size

theorem hr_of {m : MachineData} {d d' : DataMem} {v : BitVec 64} {e : Nat} (hv : VecAt d v e)
    (hf : Fr m (blkR d v e).1 (blkR d v e).2) (hk : Kept d d') : HR m d' (blkR d v e) := by
  refine ⟨hf, blk_nw hv, fun i hi => ?_, fun h0 => (blk_own hv h0).2⟩
  exact hk _ ((blk_own hv (by omega)).1 i hi)

theorem HR.sub {m : MachineData} {d' : DataMem} {a a' : BitVec 64 × Nat} (h : HR m d' a)
    (hs : a'.2 ≠ 0 → a'.1 = a.1 ∧ a'.2 ≤ a.2) : HR m d' a' := by
  by_cases h0 : a'.2 = 0
  · refine ⟨fun t ht => by omega, by unfold NoWrap; rw [h0]; have := a'.1.isLt; omega, fun i hi => by omega,
      fun h' => absurd h0 h'⟩
  · obtain ⟨h1, h2⟩ := hs h0
    obtain ⟨p, n⟩ := a'
    dsimp only at h1 h2 ⊢
    subst h1
    have hnw : NoWrap a.1 n := by have := h.nw; unfold NoWrap at *; omega
    exact ⟨fun t ht => h.fr t (by omega), hnw, fun i hi => h.map i (by omega),
      fun _ => (h.reg (by omega)).mono h2 (Nat.le_refl _)⟩

/-- A heap range apart from data memory at the entry. -/
theorem HR.sr {m : MachineData} {d' : DataMem} {a f : BitVec 64 × Nat} (h : HR m d' a) (hm : Mapped m.dmem f.1 f.2) :
    SR a f :=
  sr_fh h.fr h.nw hm

theorem HR.srg {m : MachineData} {d' : DataMem} {a : BitVec 64 × Nat} (h : HR m d' a) : SR a (base, size) :=
  fun h0 _ => h.reg h0

end

section
variable [XHostV] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

/-- Two frame ranges apart. -/
theorem sr_ff (hpre : Pre K Kn M m) {o n o' n' : Nat} (h1 : o + n ≤ 19663) (h2 : o' + n' ≤ 19663)
    (h : o + n ≤ o' ∨ o' + n' ≤ o) : SR (fa m o, n) (fa m o', n') := fun _ _ => by
  unfold Apart
  dsimp only
  rw [fa_nat hpre (by omega), fa_nat hpre (by omega)]
  omega

/-- A frame range is data memory at the entry. -/
theorem fr_map (hpre : Pre K Kn M m) {o n : Nat} (h : o + n ≤ 19664) (hn : 0 < n) :
    Mapped m.dmem (fa m o, n).1 (fa m o, n).2 :=
  (frm hpre (fun _ h => h) h hn).1

theorem fr_g (hpre : Pre K Kn M m) {o n : Nat} (h : o + n ≤ 19664) (hn : 0 < n) : SR (fa m o, n) (base, size) :=
  fun _ _ => frg hpre h hn

end

end

end X86.Pilot.FvPNode
