module

public import X86.Pilot.LeafBalanceLayerDefs

/-!
# `prove_balance`: a layer's start, what its points share through writes

`geo`: the frame's base `B m` and the stack as numbers. `LC.keep`: `LC` through writes to the stack, the prover state,
the registry and fresh bytes that miss the frame's words `LC` reads (80 to 104, 128 to 144, the rows at 400, the
levels' headers at 1728, the trees' fields at 2080).
-/

namespace X86.Pilot.LeafBalanceLayer

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceCallees X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr
open X86.Pilot.StackOpenDefs (esAt vecE at' psOf PsBytes)
open X86.Pilot.StackOpenPs (inR)

@[expose] public section

theorem fa_add (m : MachineData) (o j : Nat) : fa m o + BitVec.ofNat 64 j = fa m (o + j) := by
  simp only [fa, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem at_fa (m : MachineData) (o j : Nat) : at' (fa m o) j = fa m (o + j) := fa_add m o j

theorem b_add (m : MachineData) (o j : Nat) : B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j = fa m (o + j) := by
  simp only [fa, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A frame byte inside a frame range. -/
theorem inF (m : MachineData) {o n o' : Nat} (h1 : o ≤ o') (h2 : o' < o + n) : InRange (fa m o) n (fa m o') := by
  rw [show fa m o' = fa m o + BitVec.ofNat 64 (o' - o) by rw [fa_add]; congr 1; omega]
  exact inR (by omega)

/-! ## The blocks of `lcBlks` -/

theorem mem_lc_tree {d : DataMem} {m : MachineData} {r : BitVec 64 × Nat} (h : r ∈ treeBlks d (fa m 2080)) :
    r ∈ lcBlks d m := List.mem_append_left _ h

theorem mem_lc_pt (d : DataMem) (m : MachineData) :
    (word d (fa m 88), 16 * (word d (fa m 128)).toNat) ∈ lcBlks d m :=
  List.mem_append_right _ (List.mem_cons_self ..)

theorem mem_lc_lv {d : DataMem} {m : MachineData} {t : Nat} (ht : t < 3) {r : BitVec 64 × Nat}
    (h : r ∈ lvBlks d (fa m (400 + 48 * t))) : r ∈ lcBlks d m :=
  List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht,
    List.mem_append_left _ h⟩))

theorem mem_lc_lev {d : DataMem} {m : MachineData} {t : Nat} (ht : t < 3) {r : BitVec 64 × Nat}
    (h : r ∈ levBlks d (fa m (1728 + 24 * t))) : r ∈ lcBlks d m :=
  List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht,
    List.mem_append_right _ h⟩))

theorem mem_lev_blk (d : DataMem) (v : BitVec 64) : blkR d v 48 ∈ levBlks d v := List.mem_cons_self ..

theorem mem_lev_el {d : DataMem} {v : BitVec 64} {i : Nat} (hi : i < lenAt d v) {r : BitVec 64 × Nat}
    (h : r ∈ lvBlks d (at' (ptrAt d v) (48 * i))) : r ∈ levBlks d v :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, h⟩)

section
variable [XHostV] [AllocModel]

omit [XHostV] in
/-- A levels vector's own block and its elements' blocks agree, its header too: kept whole. -/
theorem LevelsAt.keep {d d' : DataMem} {v : BitVec 64} {ls : List (List V × Ones)} (h : LevelsAt d v ls)
    (hh : Ag d d' v 24) (hb : ∀ r ∈ levBlks d v, Ag d d' r.1 r.2)
    (hl : ∀ r ∈ levBlks d v, r.2 ≠ 0 → live d' r.1 = live d r.1) :
    LevelsAt d' v ls ∧ levBlks d' v = levBlks d v := by
  have w0 : word d' v = word d v := by have := hh.word (o := 0) (by decide); rwa [at_zero] at this
  have w8 : ptrAt d' v = ptrAt d v := hh.word (o := 8) (by decide)
  have w16 : lenAt d' v = lenAt d v := by unfold lenAt; exact congrArg _ (hh.word (o := 16) (by decide))
  have hlen := h.2.1
  have hb1 := hb _ (mem_lev_blk d v)
  simp only [blkR, blkAt_eq] at hb1
  have h' := LevelsAt.take h (n := ls.length) (Nat.le_refl _) w0 w8 (by rw [w16, hlen]) (by rwa [Nat.mul_comm])
    (fun i hi r hr => hb r (mem_lev_el (by omega) hr)) (liveV hl (mem_lev_blk d v) (by decide))
    (fun i hi r hr => hl r (mem_lev_el (by omega) hr))
  rw [List.take_length] at h'
  refine ⟨h'.1, ?_⟩
  rw [h'.2, ← hlen]
  rfl

end

end

end X86.Pilot.LeafBalanceLayer
