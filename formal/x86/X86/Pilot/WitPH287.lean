module

public import X86.Pilot.WitPH265A

/-!
# `Witness::prove`'s head: into the slices' loop (walk `w287c`, cut 287 to 308)

Walk `w287c` (the null check refuted, `2 ^ n_log` past the committed length refuted) stores the word weights'
length at 424 and enters the loop at turn 0: RDX the committed words, RCX a chunk's bytes.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove_a5ef7a26
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept)

@[expose] public section

/-- Unsigned comparisons of small numbers' words. -/
theorem leB {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) ∧
      (BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b) := by
  have ea : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  have eb : (BitVec.ofNat 64 b).toNat = b := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  refine ⟨?_, ⟨fun h => ?_, fun h => by rw [h]⟩⟩
  · unfold BitVec.ult; rw [ea, eb]
  · have := congrArg BitVec.toNat h; rw [ea, eb] at this; exact this

/-- A word times 8. -/
theorem mul8 (a : Nat) : BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (a * 8) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact BitVec.ofNat_mul_ofNat a 8

/-- A block through writes that keep the registry and data memory. -/
theorem NB.keep [AllocModel] {m : MachineData} {d d' : DataMem} {p : BitVec 64} {N : Nat} (h : NB m d p N)
    (hk : Kept d d') (hl : live d' p = live d p) : NB m d' p N :=
  ⟨h.ne, by rw [hl]; exact h.lv, h.map.of_kept hk, h.nw, h.g, h.fr⟩

/-- `2 ^ n_log` and the committed length as numbers. -/
theorem nvBounds {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} [XHostV] [AllocModel] (hpre : Pre C R K m) :
    nv m * cn m < 2 ^ 64 ∧ nv m ≤ nv m * cn m ∧ 0 < nv m ∧ nn m = BitVec.ofNat 64 (nv m) := by
  obtain ⟨-, -, hst, -⟩ := shWords hpre
  have h1 : nv m * cn m < 2 ^ 64 := by
    unfold nv cn; rw [← Nat.pow_add]; exact Nat.pow_lt_pow_right (by decide) hst
  exact ⟨h1, Nat.le_mul_of_pos_right _ (cn_pos m), Nat.two_pow_pos _, rfl⟩

section
variable [XHostV] [AllocModel]

end

end

end X86.Pilot.WitPHead
