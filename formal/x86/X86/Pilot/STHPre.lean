module

public import X86.Pilot.STPushSpec
public import X86.Pilot.ADCallees
public import X86.Pilot.STKAt

/-!
# `Hints::push` in `ADCallees.HPush`'s terms: the precondition

`pre_of`: `HPush.Pre K hs` (the hints at RDI are `hs`, their header and blocks, the entry, the name, the window and
the registry pairwise apart) gives `STPush.Pre`, for `K ≥ 328`: the register-level precondition, `Hints::stream`'s at
every machine its call may see (memory the entry's but the frame below RSP, which misses everything `HPush.Pre`
separates from the window).
-/

namespace X86.Pilot.STHPush

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees

@[expose] public section

/-- Two entries of a separated list, in order. -/
theorem sep_pair {l : List (BitVec 64 × Nat)} (h : Sep l) {a b : BitVec 64 × Nat} (hab : [a, b].Sublist l) :
    a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2 :=
  (List.pairwise_cons.mp (List.Pairwise.sublist hab h)).1 b (List.mem_singleton_self _)

theorem ncap_fit {e c : Nat} (he : e ≤ 48) (hc : c < 2 ^ 32) : ncap e c * e ≤ 2 ^ 63 - 8 := by
  have h1 : GrowAmortized.minNZ e ≤ 8 := by
    unfold GrowAmortized.minNZ
    split
    · decide
    · split <;> decide
  have h2 : ncap e c ≤ 2 ^ 34 := by
    unfold ncap
    exact Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
  have := Nat.mul_le_mul h2 he
  omega

/-- The hints' blocks: the vector's, each name's, each stream's. -/
theorem mem_blk0 {d : DataMem} {v : BitVec 64} {hs : List Strm} : blkR d v 48 ∈ hBlksOf d v hs :=
  List.mem_cons_self

theorem mem_blkN {d : DataMem} {v : BitVec 64} {hs : List Strm} {i : Nat} (hi : i < hs.length) :
    blkR d (hEnt d v i) 1 ∈ hBlksOf d v hs :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩)

theorem mem_blkS {d : DataMem} {v : BitVec 64} {hs : List Strm} {i : Nat} (hi : i < hs.length) :
    blkR d (hEnt d v i + BitVec.ofNat 64 24) 24 ∈ hBlksOf d v hs :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
    List.mem_cons_of_mem _ List.mem_cons_self⟩)

section
variable [AllocModel]

/-- What `HPush.Pre`'s separation gives, against the window `W K m` and the registry. -/
structure Far (K : Nat) (hs : List Strm) (m : MachineData) : Prop where
  hW : Apart (HPush.hOf m) 24 (W K m) (stack + K + 8)
  hG : Apart (HPush.hOf m) 24 base size
  eW : Apart (HPush.eOf m) 24 (W K m) (stack + K + 8)
  nW : HPush.nlOf m ≠ 0 → Apart (HPush.nmOf m) (HPush.nlOf m) (W K m) (stack + K + 8)
  nG : HPush.nlOf m ≠ 0 → Apart (HPush.nmOf m) (HPush.nlOf m) base size
  bW : ∀ b ∈ hBlksOf m.dmem (HPush.hOf m) hs, b.2 ≠ 0 → Apart b.1 b.2 (W K m) (stack + K + 8)
  bN : ∀ b ∈ hBlksOf m.dmem (HPush.hOf m) hs, b.2 ≠ 0 → HPush.nlOf m ≠ 0 →
    Apart (HPush.nmOf m) (HPush.nlOf m) b.1 b.2

theorem far_of (hsz : 0 < size) {K : Nat} {hs : List Strm} {m : MachineData} (h : HPush.Pre K hs m) :
    Far K hs m := by
  have sep := h.sep
  have k8 : stack + K + 8 ≠ 0 := by omega
  have s0 : size ≠ 0 := by omega
  have pw : ∀ {a : BitVec 64 × Nat}, a ∈ [(W K m, stack + K + 8), (base, size)] →
      [a].Sublist ([(W K m, stack + K + 8), (base, size)]) := fun h => List.singleton_sublist.mpr h
  refine ⟨sep_pair (a := (HPush.hOf m, 24)) (b := (W K m, stack + K + 8)) sep ?_ (by simp) k8,
    sep_pair (a := (HPush.hOf m, 24)) (b := (base, size)) sep ?_ (by simp) s0,
    sep_pair (a := (HPush.eOf m, 24)) (b := (W K m, stack + K + 8)) sep ?_ (by simp) k8,
    fun hn => sep_pair (a := (HPush.nmOf m, HPush.nlOf m)) (b := (W K m, stack + K + 8)) sep ?_ hn k8,
    fun hn => sep_pair (a := (HPush.nmOf m, HPush.nlOf m)) (b := (base, size)) sep ?_ hn s0,
    fun b hb hb0 => sep_pair (b := (W K m, stack + K + 8)) sep ?_ hb0 k8,
    fun b hb hb0 hn => sep_pair (a := (HPush.nmOf m, HPush.nlOf m)) sep ?_ hn hb0⟩
  · exact (List.singleton_sublist.mpr (by simp)).cons_cons _
  · exact (List.singleton_sublist.mpr (by simp)).cons_cons _
  · exact ((List.singleton_sublist.mpr (by simp)).cons_cons _).cons _
  · exact (((List.singleton_sublist.mpr (by simp)).cons_cons _).cons _).cons _
  · exact (((List.singleton_sublist.mpr (by simp)).cons_cons _).cons _).cons _
  · exact ((((List.Sublist.append (List.singleton_sublist.mpr hb) (pw (by simp))).cons _).cons _).cons _).cons _
  · exact (((List.singleton_sublist.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ hb))).cons_cons _).cons
      _).cons _

end

end

end X86.Pilot.STHPush
