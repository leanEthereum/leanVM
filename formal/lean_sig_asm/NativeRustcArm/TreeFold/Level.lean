module

public import NativeRustcArm.TreeFold.Update

/-!
# `tree_fold`: the start of a level

`b1` builds the children and the address on the stack and calls `memset` on the hasher.
`b1_stage`: from the loop head, with the value `cur` at the frame's byte 16, to a level (`Mid`)
with the hasher zero.
-/

namespace NativeRustcArm.TreeFold

open NativeRustc NativeRustc.Keccak NativeRustcArm.Sym NativeRustcArm NativeRustcArm.Hasher
  NativeRustcArm.Sphincs.TreeFold

set_option linter.unusedSectionVars false

@[expose] public section

/-- The path's sibling at level `z`. -/
def sibOf (m0 : MachineData) (z : Nat) : List UInt8 :=
  bytesOf m0.dmem (m0.regs.X4.toBitVec + BitVec.ofNat 64 (20 * z)) 20

/-- The children of a node: the value and the sibling, bit `z` of the leaf saying which is left. -/
def kidsOf (cur sib : List UInt8) (leaf z : Nat) : List UInt8 :=
  if leaf >>> z &&& 1 = 0 then cur ++ sib else sib ++ cur

/-- The address of the node above level `z`. -/
def adrsOf (key : Sphincs.OtsKey) (z : Nat) : List UInt8 :=
  Sphincs.adrs key.layer key.tree 2 0 (z + 1).toUInt32 (key.leaf.toNat >>> (z + 1)).toUInt32

theorem bytesAt_cat {d : DataMem} {a b : BitVec 64} {xs ys : List UInt8} (h1 : BytesAt d a xs)
    (h2 : BytesAt d b ys) (hb : b = a + BitVec.ofNat 64 xs.length) : BytesAt d a (xs ++ ys) :=
  BytesAt.append h1 (hb ▸ h2)

/-- 20 bytes in pieces of 8, 8 and 4. -/
theorem bytesAt_parts {d : DataMem} {a : BitVec 64} {x : List UInt8} (hl : x.length = 20)
    (h : BytesAt d a x) : BytesAt d a (x.take 8) ∧ BytesAt d (a + BitVec.ofNat 64 8) ((x.drop 8).take 8) ∧
      BytesAt d (a + BitVec.ofNat 64 16) (x.drop 16) := by
  have e : x = x.take 8 ++ ((x.drop 8).take 8 ++ (x.drop 8).drop 8) := by
    rw [List.take_append_drop, List.take_append_drop]
  have h' : BytesAt d a (x.take 8 ++ ((x.drop 8).take 8 ++ (x.drop 8).drop 8)) := e ▸ h
  have l8 : (x.take 8).length = 8 := by simp [hl]
  have l8' : ((x.drop 8).take 8).length = 8 := by simp [hl]
  have h2 := h'.right
  rw [l8] at h2
  refine ⟨h'.left, h2.left, ?_⟩
  have h3 := h2.right
  rw [l8', addr_add_addr, List.drop_drop] at h3
  exact h3

theorem bytesAt_join {d : DataMem} {a : BitVec 64} {x : List UInt8} (hl : x.length = 20)
    (h0 : BytesAt d a (x.take 8)) (h1 : BytesAt d (a + BitVec.ofNat 64 8) ((x.drop 8).take 8))
    (h2 : BytesAt d (a + BitVec.ofNat 64 16) (x.drop 16)) : BytesAt d a x := by
  have e : x = x.take 8 ++ ((x.drop 8).take 8 ++ x.drop 16) := by
    rw [show x.drop 16 = (x.drop 8).drop 8 by rw [List.drop_drop], List.take_append_drop,
      List.take_append_drop]
  rw [e]
  refine bytesAt_cat h0 (bytesAt_cat h1 h2 ?_) ?_
  · simp [hl, addr_add_addr]
  · simp [hl]


theorem bytesAt_kids {d : DataMem} {F : BitVec 64} {c1 c2 : List UInt8} (h1 : c1.length = 20)
    (h2 : c2.length = 20) (a0 : BytesAt d (F + BitVec.ofNat 64 80) (c1.take 8))
    (a1 : BytesAt d (F + BitVec.ofNat 64 88) ((c1.drop 8).take 8))
    (a2 : BytesAt d (F + BitVec.ofNat 64 96) (c1.drop 16))
    (b0 : BytesAt d (F + BitVec.ofNat 64 100) (c2.take 8))
    (b1 : BytesAt d (F + BitVec.ofNat 64 108) ((c2.drop 8).take 8))
    (b2 : BytesAt d (F + BitVec.ofNat 64 116) (c2.drop 16)) :
    BytesAt d (F + BitVec.ofNat 64 80) (c1 ++ c2) := by
  refine bytesAt_cat (b := F + BitVec.ofNat 64 100) (bytesAt_join h1 a0 (by rw [addr_add_addr]; exact a1)
    (by rw [addr_add_addr]; exact a2)) ?_ ?_
  · exact bytesAt_join (a := F + BitVec.ofNat 64 100) h2 b0 (by rw [addr_add_addr]; exact b1)
      (by rw [addr_add_addr]; exact b2)
  · simp [h1, addr_add_addr]

theorem bytesAt_adrs {d : DataMem} {F : BitVec 64} {l : UInt8} {bt k4 w2 w3 : List UInt8}
    (a1 : BytesAt d (F + BitVec.ofNat 64 120) [l]) (a2 : BytesAt d (F + BitVec.ofNat 64 121) bt)
    (a3 : BytesAt d (F + BitVec.ofNat 64 129) [2]) (a4 : BytesAt d (F + BitVec.ofNat 64 130) k4)
    (a5 : BytesAt d (F + BitVec.ofNat 64 134) w2) (a6 : BytesAt d (F + BitVec.ofNat 64 138) w3)
    (hbt : bt.length = 8) (hk4 : k4.length = 4) (hw2 : w2.length = 4) :
    BytesAt d (F + BitVec.ofNat 64 120) (l :: (bt ++ (2 :: (k4 ++ (w2 ++ w3))))) := by
  show BytesAt d _ ([l] ++ (bt ++ ([2] ++ (k4 ++ (w2 ++ w3)))))
  refine bytesAt_cat a1 (bytesAt_cat a2 (bytesAt_cat a3 (bytesAt_cat a4 (bytesAt_cat a5 a6 ?_) ?_) ?_) ?_) ?_
  · simp [hw2, addr_add_addr]
  · simp [hk4, addr_add_addr]
  · simp [addr_add_addr]
  · simp [hbt, addr_add_addr]
  · simp [addr_add_addr]

end

end NativeRustcArm.TreeFold
