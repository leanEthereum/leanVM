module

public import NativeRustcArm.XmssVerify.Fold.Exec

/-!
# The fold's model and glue

The fold as the code runs it: path node `z` (`sib`), the children of the node above level `z`
(`children`), that node (`foldStep`, `NativeRustc.Xmss.node`) and the value after `z` levels
(`foldUpTo`), whose 32 levels are the root `path_fold` reaches (`root_eq_foldUpTo`).

What every state of a level keeps (`Keep`: the frame, the inputs, the callee-saved registers the
loop reads) after a call (`Keep.of_call`) and after a block without writes (`Keep.of_same`); the
bytes of a load (`bytes_load`, `wordBytes_ofBytes`), `P` at `32` (`pp_bytes`), path node `z` at
`1084 + 16 z` (`sib_bytes`), the node's address (`address_node`).
-/

namespace NativeRustcArm.XmssVerifyProof.Fold

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss NativeRustcArm.Sym LeanVM.Protocol.KeccakHash

public section

/-! ## The model -/

section
variable (r : Run)

/-- Path node `z`. -/
@[expose] def sib (z : Nat) : List UInt8 := r.sig.path.getD z []

/-- The children of the node above level `z` from the value `cur`: bit `z` of `e` says which is
left. -/
@[expose] def children (cur : List UInt8) (z : Nat) : List UInt8 :=
  if r.e.toNat >>> z &&& 1 = 0 then cur ++ sib r z else sib r z ++ cur

/-- The node above level `z` from the value `cur`. -/
@[expose] def foldStep (cur : List UInt8) (z : Nat) : List UInt8 :=
  node r.pp (z + 1) (r.e.toNat >>> (z + 1)).toUInt32 (children r cur z)

/-- The value after `z` levels from the leaf. -/
@[expose] def foldUpTo (leaf : List UInt8) (z : Nat) : List UInt8 :=
  (List.range z).foldl (foldStep r) leaf

theorem foldUpTo_succ (leaf : List UInt8) (z : Nat) :
    foldUpTo r leaf (z + 1) = foldStep r (foldUpTo r leaf z) z := by
  rw [foldUpTo, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem length_path : r.sig.path.length = 32 := by
  simp [Run.sig, Signature.fromBytes]

/-- **The root is the value after 32 levels.** -/
theorem root_eq_foldUpTo (leaf : List UInt8) : root r.pp r.e r.sig.path leaf = foldUpTo r leaf 32 := by
  rw [root, pathFold, length_path]
  rfl

end

/-! ## Bytes -/

section
variable {r : Run}

theorem length_pkB : r.pkB.length = 32 := r.hpk

theorem length_sigMem' : (sigMem r.sig).length = 1556 := SigMemBytes.length_sigMem r.sigB r.hsig

/-- **The bytes of a load** of the frame's `n ≤ 8` bytes `bs` at `o`. -/
theorem bytes_load {m : MachineData} {vars : Nat → BitVec 64} {o n : Nat} {bs : List UInt8}
    (h : BytesAt m.dmem (r.off o) bs) (hl : bs.length = n) (hn : n ≤ 8) :
    (List.range n).map (byteOf ((r.env m vars).load 0 o n)) = bs := by
  subst hl
  apply List.ext_getElem (by simp)
  intro t h1 h2
  rw [List.getElem_map, List.getElem_range, byteOf_load h2 hn]
  show (m.dmem.get? (r.base + BitVec.ofNat 64 (o + t))).getD 0 = _
  rw [show r.base + BitVec.ofNat 64 (o + t) = r.off o + BitVec.ofNat 64 t by
    rw [Run.off_add]; rfl, h t h2]
  rfl

/-- The word of 8 bytes, as loaded, has those bytes. -/
theorem wordBytes_ofBytes {bs : List UInt8} (h : bs.length = 8) :
    wordBytes (UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes bs))) = bs := by
  rw [Hasher.wordBytes_ofBitVec]
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [Hasher.byteOf_ofBytes_of_le _ (by omega)]
  simp [List.getD_eq_getElem?_getD, h2]

/-- A register's bytes, from its value. -/
theorem wordBytes_eq (x : UInt64) : (List.range 8).map (byteOf x.toBitVec) = wordBytes x :=
  (Hasher.wordBytes_ofBitVec x.toBitVec).symm

/-- `P`: the key's last 16 bytes, at `32`. -/
theorem pp_bytes {m : MachineData} (h : r.Inputs m) : bytesOf m.dmem (r.off 32) 16 = r.pp := by
  have hs := BytesAt.slice h.1 16 16
  rw [r.off_add, List.take_of_length_le (by rw [List.length_drop, length_pkB])] at hs
  have := bytesOf_of_bytesAt hs
  rwa [List.length_drop, length_pkB] at this

theorem length_sib {z : Nat} (hz : z < 32) : (sib r z).length = 16 := by
  have hl : z < r.sig.path.length := by rw [length_path]; exact hz
  rw [sib, getD_eq_getElem' _ _ hl]
  exact SigMemBytes.length_path_mem r.sigB r.hsig _ (List.getElem_mem hl)

/-- **Path node `z`** at `1084 + 16 z`. -/
theorem sib_bytes {m : MachineData} (h : r.Inputs m) {z : Nat} (hz : z < 32) :
    BytesAt m.dmem (r.off (1084 + 16 * z)) (sib r z) := by
  have hs := BytesAt.slice h.2 (1024 + 16 * z) 16
  rw [r.off_add, show 60 + (1024 + 16 * z) = 1084 + 16 * z by omega] at hs
  rw [sib, show r.sig = Signature.fromBytes r.sigB from rfl,
    ← SigMemBytes.sigMem_node r.sigB r.hsig hz]
  exact hs

theorem length_th (pp : List UInt8) (tw : Tweak) (payload : List UInt8) :
    (th pp tw payload).length = 16 := by
  simp [th, hashBytes, digestBytes, length_wordBytes]

/-- The node's address: `j`, the level's three low bytes, `3`, 8 zero bytes. -/
theorem address_node (lv j : UInt32) :
    address (tweak 3 lv j) = u32Bytes j ++ ((u32Bytes lv).take 3 ++ ([3] ++ List.replicate 8 0)) := by
  simp only [address, tweak, List.append_assoc]
  rfl

/-- The four low bytes of a word: the `u32`'s of its value. -/
theorem u32Bytes_byteOf (n : Nat) (hn : n < 2 ^ 64) :
    (List.range 4).map (byteOf (BitVec.ofNat 64 n)) = u32Bytes n.toUInt32 := by
  apply List.ext_getElem (by simp [length_u32Bytes])
  intro i h1 h2
  have hi : i < 4 := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, u32Bytes, leBytes, byteOf, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.toUInt32_eq, UInt32.toNat_ofNat', Nat.pow_mul]
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', show (2 : Nat) ^ 8 = 256 from rfl]
  interval_cases i <;> omega

end

/-! ## What a level keeps -/

/-- **What every state of level `z` keeps** after the loop head: the frame, the inputs, X19 the
children `base + 3800`, X20 `1`, X21 the current node `base + 4528`, X22 `3`, X23 the next level,
X24 the leaf index, X25 path node `z`, X26 the key. -/
@[expose] def Keep (r : Run) (z : Nat) (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ Run.RegIs m .X19 (r.off 3800) ∧ Run.RegIs m .X20 1 ∧
    Run.RegIs m .X21 (r.off 4528) ∧ Run.RegIs m .X22 3 ∧
    Run.RegIs m .X23 (BitVec.ofNat 64 (z + 1)) ∧ Run.RegIs m .X24 r.e.toUInt64.toBitVec ∧
    Run.RegIs m .X25 (r.off (1084 + 16 * z)) ∧ Run.RegIs m .X26 (r.off 16)

section
variable {r : Run}

/-- The callee-saved registers `Keep` reads, after a procedure keeping them. -/
theorem Keep.regs {z : Nat} {m m' : MachineData} (h : Keep r z m) (hS : Saved m m') :
    Run.RegIs m' .X19 (r.off 3800) ∧ Run.RegIs m' .X20 1 ∧
    Run.RegIs m' .X21 (r.off 4528) ∧ Run.RegIs m' .X22 3 ∧
    Run.RegIs m' .X23 (BitVec.ofNat 64 (z + 1)) ∧ Run.RegIs m' .X24 r.e.toUInt64.toBitVec ∧
    Run.RegIs m' .X25 (r.off (1084 + 16 * z)) ∧ Run.RegIs m' .X26 (r.off 16) := by
  obtain ⟨-, -, h19, h20, h21, h22, h23, h24, h25, h26⟩ := h
  exact ⟨RegIs.of_saved hS rfl h19, RegIs.of_saved hS rfl h20, RegIs.of_saved hS rfl h21,
    RegIs.of_saved hS rfl h22, RegIs.of_saved hS rfl h23, RegIs.of_saved hS rfl h24,
    RegIs.of_saved hS rfl h25, RegIs.of_saved hS rfl h26⟩

/-- **`Keep` after a block without writes**, keeping the callee-saved registers. -/
theorem Keep.of_same {z : Nat} {m m' : MachineData} (h : Keep r z m) (hS : Saved m m')
    (hd : m'.dmem = m.dmem) : Keep r z m' := by
  have hr := h.regs hS
  obtain ⟨hF, ⟨hpk, hsig⟩, -⟩ := h
  refine ⟨hF.of_post hS (R := fun _ ↦ False) (fun p _ ↦ by rw [hd]) fun _ h ↦ h.elim, ⟨?_, ?_⟩,
    hr⟩
  · rw [hd]; exact hpk
  · rw [hd]; exact hsig

variable [Labels]

/-- **`Keep` after a call** changing the frame's bytes `a .. a + n`, at or above `1616`. -/
theorem Keep.of_call (hpre : r.Pre) {z : Nat} {m m' : MachineData} (h : Keep r z m)
    (hS : Saved m m') {a n N : Nat} (ha : 1616 ≤ a) (han : a + n ≤ 4688) (hN : N ≤ finalizeStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) : Keep r z m' := by
  have hr := h.regs hS
  obtain ⟨hF, ⟨hpk, hsig⟩, -⟩ := h
  refine ⟨r.frame_of_call hpre hF hS han hN hout, ⟨?_, ?_⟩, hr⟩
  · exact r.bytesAt_of_call hpre hF (by omega) hN hout (by rw [length_pkB]; omega)
      (by rw [length_pkB]; omega) hpk
  · exact r.bytesAt_of_call hpre hF (by omega) hN hout (by rw [length_sigMem']; omega)
      (by rw [length_sigMem']; omega) hsig

end

end

end NativeRustcArm.XmssVerifyProof.Fold
