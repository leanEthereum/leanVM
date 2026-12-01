module

public import X86.Pilot.FoldReduceTasks

/-!
# `fold_reduce`: the slots on the join

A range's return gives each of its slots its block's first hit (`res_of`: the task's blocks `loOf..hiOf` are
`blockAt`'s, its predicate the entry's), a slot depends only on its range's outputs, so the join holds every slot
below `blocks` (`slots`, by `Joined.each`).
-/

namespace X86.Pilot.FoldReduce

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldReduceWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN ofNatT)

@[expose] public section

/-- Slot `b` of the buffer `p` holds block `b`'s first hit. -/
noncomputable def Res (m : MachineData) (p : BitVec 64) (b : Nat) (dm : DataMem) : Prop :=
  Enc (firstIn (predB m) (blockAt (nE m) (nb m) b) (blockAt (nE m) (nb m) (b + 1)))
    (word dm (p + BitVec.ofNat 64 (16 * b))) (word dm (p + BitVec.ofNat 64 (16 * b) + BitVec.ofNat 64 8))

theorem lo_eq {n nb b : Nat} (hn : n < 2 ^ 64) (hnb : nb < 2 ^ 64) (hb : b < 2 ^ 64) (hm : n * b < 2 ^ 64) :
    (BitVec.ofNat 64 n * BitVec.ofNat 64 b / BitVec.ofNat 64 nb).toNat = b * n / nb := by
  rw [BitVec.toNat_udiv, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hnb, Nat.mul_comm]

theorem one_eq (b : Nat) : BitVec.ofNat 64 b + 1 = BitVec.ofNat 64 (b + 1) := (BitVec.ofNat_add b 1).symm

section
variable [AllocModel] [XHostV] {D : Nat} {m m1 : MachineData} {p : BitVec 64} {s e : Nat}

omit [XHostV] in
theorem lo_toNat (h : Nums D m) (hS : Same m p s e m1) {b : Nat} (hb : b < nb m) :
    (GrindTask.loOf m1 b).toNat = blockAt (nE m) (nb m) b := by
  have hn := h.n64
  have hw := h.nw
  have h1 := h.nb128
  have e1 : nE m * b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hw
  unfold GrindTask.loOf
  rw [hS.n, hS.nb]
  exact lo_eq hn (by omega) (by omega) e1

omit [XHostV] in
theorem hi_toNat (h : Nums D m) (hS : Same m p s e m1) {b : Nat} (hb : b < nb m) :
    (GrindTask.hiOf m1 b).toNat = blockAt (nE m) (nb m) (b + 1) := by
  have hn := h.n64
  have hw := h.nw
  have h1 := h.nb128
  have e2 : nE m * (b + 1) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hw
  unfold GrindTask.hiOf
  rw [hS.n, hS.nb, one_eq]
  exact lo_eq hn (by omega) (by omega) e2

/-- A task's block `b` is `blockAt`'s, its predicate the entry's. -/
theorem hit_iff (h : Nums D m) (hS : Same m p s e m1) {b i : Nat} (hb : b < nb m) :
    GrindTask.hitOf m1 b i ↔ blockAt (nE m) (nb m) b ≤ i ∧ i < blockAt (nE m) (nb m) (b + 1) ∧ predE m i := by
  unfold GrindTask.hitOf
  rw [lo_toNat h hS hb, hi_toNat h hS hb, pred_eq hS]

/-- **A slot from the task's facts.** -/
theorem res_of (h : Nums D m) (hS : Same m p s e m1) {b : Nat} (hb : b < nb m) {dm : DataMem}
    (h1 : (∃ i, GrindTask.hitOf m1 b i) → word dm (GrindTask.outAt m1 b) = 1)
    (h0 : (¬∃ i, GrindTask.hitOf m1 b i) → word dm (GrindTask.outAt m1 b) = 0)
    (hx : ∀ i, GrindTask.firstOf m1 b i → word dm (GrindTask.outAt m1 b + BitVec.ofNat 64 8) = BitVec.ofNat 64 i) :
    Res m p b dm := by
  have ho : GrindTask.outAt m1 b = p + BitVec.ofNat 64 (16 * b) := by
    unfold GrindTask.outAt
    rw [hS.out]
  rw [ho] at h1 h0 hx
  have hit : ∀ i, GrindTask.hitOf m1 b i ↔
      blockAt (nE m) (nb m) b ≤ i ∧ i < blockAt (nE m) (nb m) (b + 1) ∧ predE m i := fun i ↦ hit_iff h hS hb
  exact @enc_of (predE m) (fun _ ↦ Classical.propDecidable _) _ _ _ _
    (fun ⟨j, hj⟩ ↦ h1 ⟨j, (hit j).2 hj⟩) (fun hn ↦ h0 fun ⟨j, hj⟩ ↦ hn ⟨j, (hit j).1 hj⟩)
    fun j ⟨hj, hf⟩ ↦ hx j ⟨(hit j).2 hj, fun j' a b' ↦ by
      rw [pred_eq hS]
      exact hf j' (lo_toNat h hS hb ▸ a) b'⟩

end

end

end X86.Pilot.FoldReduce
