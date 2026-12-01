module

public import X86.Model.Aggregation.NodeChild
public import X86.Model.LeanVmCore.Prover
public import X86.Sym.ByteChain

/-!
# Reads of a machine holding a child's values

What `NewCall0CModel.chRes` reads, on a machine that holds the child task's values (`Node.Holds`), as those values:
the guest's IV words (`Holds.ivWord`, little-endian over the IV's bytes, `Prover.ivWords`), the statement's words
(`Holds.piWord`, each element's low limb then its high limb, `Prover.piWords`), and so `Transcript::new`'s sponge
(`Holds.s0`, C1's x86 half: the seed over those words); the replay's stream (`Holds.zL`, `Holds.c0`, `Holds.c1`: the
proof's stream elements) and the bytecode length (`Holds.bl`).
-/

namespace X86.Model.Aggregation.Node

open X86 X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.ADCallees
open X86.Pilot.NewCall0Model (cw)
open X86.Pilot.FieldPowers (lo hi)
open X86.Model.LeanVmCore.Prover (ivWords piWords piPair leWord)

@[expose] public section

theorem lo_app (a b : BitVec 64) : lo (a ++ b) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [lo, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hk]

theorem hi_app (a b : BitVec 64) : hi (a ++ b) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [hi, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hk]

/-- `leWord` is the little-endian value of the eight bytes. -/
theorem leWord_eq (b : List UInt8) (j : Nat) :
    leWord b j = BitVec.ofNat 64 (Nat.ofBytes ((List.range 8).map fun t => b.getD (8 * j + t) 0)) := by
  unfold leWord Nat.ofBytes
  rw [List.foldr_map]

theorem add_ofNat_assoc (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem shl4_ofNat (k : Nat) : BitVec.ofNat 64 k <<< 4 = BitVec.ofNat 64 (16 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]
  rw [Nat.mul_comm]

section
variable [XHost] {m : MachineData} {i nT : Nat} {iv : List UInt8} {kb : Nat} {pi : List V} {pv : ProofV}

theorem Holds.gM (h : Holds m i nT iv kb pi pv) : Mapped m.dmem (TaskH.gA m) 160 :=
  h.rd (TaskH.gA m, 160) (by simp [chRd])

/-- **The IV's word `j`** at the guest's byte `128 + 8 j`. -/
theorem Holds.ivWord (h : Holds m i nT iv kb pi pv) {j : Nat} (hj : j < 4) :
    word m.dmem (TaskH.gA m + BitVec.ofNat 64 (128 + 8 * j)) = (ivWords iv).getD j 0 := by
  rw [word_eq fun t ht => by rw [add_ofNat_assoc]; exact h.gM _ (by omega)]
  rw [ivWords, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some, leWord_eq, ← h.iv]
  congr 2
  refine List.map_congr_left fun t ht => ?_
  have ht' := List.mem_range.mp ht
  rw [add_ofNat_assoc]
  simp only [TaskH.ivT, bytesAt, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show 8 * j + t < 32 by omega), Option.map_some, Option.getD_some, add_ofNat_assoc]
  rw [show 128 + 8 * j + t = 128 + (8 * j + t) by omega]

/-- **The statement's word `k`**: element `k / 2`'s low limb, then its high one. -/
theorem Holds.piWord (h : Holds m i nT iv kb pi pv) {k : Nat} (hk : k < 4) :
    word m.dmem (TaskH.piA m i + BitVec.ofNat 64 (8 * k)) = (piWords pi).getD k 0 := by
  have hp := h.pi
  subst hp
  unfold piWords piPair
  simp only [elV, show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero,
    List.getD_cons_succ, word128]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · simp [lo_app]
  · simp only [hi_app, Nat.mul_zero, add_ofNat_assoc]
    rfl
  · simp only [lo_app]
    rfl
  · simp only [hi_app, add_ofNat_assoc]
    rfl

/-- **The stream's length** is the proof's. -/
theorem Holds.zL (h : Holds m i nT iv kb pi pv) : (X86.Pilot.NewCall0CModel.cIn m i).z.L = pv.stream.length := by
  rw [← h.pv]
  simp [X86.Pilot.NewCall0CModel.cIn, proofOf, pairsAt, TaskH.prA, X86.Pilot.NewCall0CModel.prA,
    X86.Pilot.NewCall0CModel.chA, TaskH.chA]

/-- **Stream scalar `k`'s low limb** is the proof's. -/
theorem Holds.c0 (h : Holds m i nT iv kb pi pv) {k : Nat} (hk : k < pv.stream.length) :
    X86.Pilot.RVKc.c0 (X86.Pilot.NewCall0CModel.cIn m i).z k = (pv.stream.getD k (0, 0)).1 := by
  have hp := h.pv
  subst hp
  simp only [proofOf, pairsAt, List.length_map, List.length_range] at hk
  show word m.dmem (word m.dmem (TaskH.prA m i + 8#64) + BitVec.ofNat 64 k <<< 4) = _
  simp only [shl4_ofNat, proofOf, pairsAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some]

/-- **Stream scalar `k`'s high limb** is the proof's. -/
theorem Holds.c1 (h : Holds m i nT iv kb pi pv) {k : Nat} (hk : k < pv.stream.length) :
    X86.Pilot.RVKc.c1 (X86.Pilot.NewCall0CModel.cIn m i).z k = (pv.stream.getD k (0, 0)).2 := by
  have hp := h.pv
  subst hp
  simp only [proofOf, pairsAt, List.length_map, List.length_range] at hk
  show word m.dmem (word m.dmem (TaskH.prA m i + 8#64) + BitVec.ofNat 64 k <<< 4 + BitVec.ofNat 64 8) = _
  simp only [shl4_ofNat, add_ofNat_assoc, proofOf, pairsAt, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hk, Option.map_some, Option.getD_some]

/-- **The bytecode length** the replay reads is `nT`. -/
theorem Holds.bl (h : Holds m i nT iv kb pi pv) : (X86.Pilot.NewCall0CModel.cIn m i).bl = nT := h.nT

/-- **`Transcript::new`'s sponge** (C1, x86 half): Keccak-f of the IV's words and the statement's, nothing waiting. -/
theorem Holds.s0 (h : Holds m i nT iv kb pi pv) :
    X86.Pilot.NewCall0CModel.s0 m i = ⟨X86.Model.Keccak.keccakF1600 (X86.Pilot.ADModel.seedW
      (fun j => (ivWords iv).getD j 0) (fun j => (piWords pi).getD j 0)), [], none⟩ := by
  unfold X86.Pilot.NewCall0CModel.s0 X86.Pilot.ADModel.seedW
  refine congrArg (fun st => (⟨X86.Model.Keccak.keccakF1600 st, [], none⟩ : X86.Model.Sponge.Sponge))
    (congrArg Vector.ofFn (funext fun j => ?_))
  by_cases h1 : j.val < 4
  · simp only [h1, ↓reduceIte]
    exact congrArg UInt64.ofBitVec (h.ivWord h1)
  · by_cases h2 : j.val < 8
    · simp only [h1, h2, ↓reduceIte]
      exact congrArg UInt64.ofBitVec (h.piWord (k := j.val - 4) (by omega))
    · simp only [h1, h2, ↓reduceIte]

end

end

end X86.Model.Aggregation.Node
