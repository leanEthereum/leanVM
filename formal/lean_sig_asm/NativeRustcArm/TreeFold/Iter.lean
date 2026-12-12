module

public import NativeRustcArm.TreeFold.B6

/-!
# `tree_fold`: one level

`fstep`: the level the model folds (`Sphincs.treeFold`'s `pathFold` step). `iter_spec`: from the loop
head with the value of `z` levels at the frame's byte 16, the code reaches the loop head (or the
exit, after the last level) with the value of `z + 1` levels there and the registers and the
frame as `Ctx` has them.
-/

namespace NativeRustcArm.TreeFold

open NativeRustc NativeRustc.Keccak NativeRustcArm.Sym NativeRustcArm NativeRustcArm.Hasher
  NativeRustcArm.Sphincs.TreeFold

set_option linter.unusedSectionVars false

@[expose] public section

theorem length_hashBytes (input : List UInt8) : (hashBytes input).length = 32 := by
  rw [hashBytes, show LeanVM.Protocol.KeccakHash.digestBytes (LeanVM.Protocol.KeccakHash.keccak256 input) =
      Native.Keccak.wordsBytes (LeanVM.Protocol.KeccakHash.keccak256 input).toList from rfl,
    Native.Keccak.Proof.length_wordsBytes]
  simp

/-- A level of `Sphincs.treeFold`: the node above level `z`. -/
def fstep (seed : List UInt8) (key : Sphincs.OtsKey) (path : List (List UInt8)) (z : Nat)
    (cur : List UInt8) : List UInt8 :=
  Sphincs.node seed key (z + 1) (key.leaf.toNat >>> (z + 1))
    (if key.leaf.toNat >>> z &&& 1 = 0 then cur ++ path.getD z [] else path.getD z [] ++ cur)

/-- The value after `z` levels. -/
def foldTo (seed : List UInt8) (key : Sphincs.OtsKey) (leaf : List UInt8)
    (path : List (List UInt8)) (z : Nat) : List UInt8 :=
  (List.range z).foldl (fun cur i => fstep seed key path i cur) leaf

theorem treeFold_eq (seed : List UInt8) (key : Sphincs.OtsKey) (leaf : List UInt8)
    (path : List (List UInt8)) :
    Sphincs.treeFold seed key leaf path = foldTo seed key leaf path path.length := rfl

theorem foldTo_zero (seed : List UInt8) (key : Sphincs.OtsKey) (leaf : List UInt8)
    (path : List (List UInt8)) : foldTo seed key leaf path 0 = leaf := rfl

theorem foldTo_succ (seed : List UInt8) (key : Sphincs.OtsKey) (leaf : List UInt8)
    (path : List (List UInt8)) (z : Nat) :
    foldTo seed key leaf path (z + 1) = fstep seed key path z (foldTo seed key leaf path z) := by
  simp [foldTo, List.range_succ, List.foldl_append]

theorem length_fstep (seed : List UInt8) (key : Sphincs.OtsKey) (path : List (List UInt8)) (z : Nat)
    (cur : List UInt8) : (fstep seed key path z cur).length = 18 := by
  simp [fstep, Sphincs.node, Sphincs.th, length_hashBytes]

/-- The step as the hash of what the code absorbs. -/
theorem fstep_eq (seed : List UInt8) (key : Sphincs.OtsKey) (path : List (List UInt8)) (z : Nat)
    (cur sib : List UInt8) (hs : path.getD z [] = sib) :
    fstep seed key path z cur =
      (hashBytes (seed ++ adrsOf key z ++ kidsOf cur sib key.leaf.toNat z)).take 18 := by
  subst hs
  rfl

section
variable [Host] {k : Nat}

theorem getD_digests (d : DataMem) (p : BitVec 64) {n z : Nat} (hz : z < n) :
    (digestsOfMem d p n).getD z [] = bytesOf d (p + BitVec.ofNat 64 (18 * z)) 18 := by
  simp [digestsOfMem, List.getD_eq_getElem?_getD, hz]

theorem iter_spec {m0 : MachineData} {z : Nat} {cur : List UInt8} (hp : Placed code k)
    (hc : Callees) (hpre : TreeFoldPre m0) (hg : Geo m0) (hz : z < m0.regs.X5.toNat)
    (hcl : cur.length = 18) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b1Offset))
    (hctx : Ctx m0 st.data (m0.regs.X4.toBitVec + BitVec.ofNat 64 (18 * z)) (BitVec.ofNat 64 z))
    (hcur : BytesAt st.data.dmem (fAt m0 + BitVec.ofNat 64 16) cur) :
    Eventually (step1 Host.exe) (fun st' =>
      st'.pc = (if m0.regs.X5.toNat = z + 1 then Host.addrOf (k + b7Offset)
        else Host.addrOf (k + b1Offset)) ∧
      Ctx m0 st'.data (m0.regs.X4.toBitVec + BitVec.ofNat 64 (18 * (z + 1))) (BitVec.ofNat 64 (z + 1)) ∧
      BytesAt st'.data.dmem (fAt m0 + BitVec.ofNat 64 16)
        (fstep (bytesOf m0.dmem m0.regs.X1.toBitVec 18) (keyOf m0)
          (digestsOfMem m0.dmem m0.regs.X4.toBitVec m0.regs.X5.toNat) z cur)) st := by
  have hpre' := hpre
  obtain ⟨-, -, hst, hrc, -⟩ := hpre'
  obtain ⟨hmemcpy, hmemset, hupd, hfin, -⟩ := hc
  refine Eventually.bind (b1_stage hp hmemset hg hpre hz hcl hpc hctx hcur) fun st1 ⟨hpc1, hmid⟩ => ?_
  rw [Nat.add_assoc, b1_next] at hpc1
  refine Eventually.bind (hash_stage hp hupd hg hpre hmid hpc1) fun st2 ⟨hpc2, hmid2⟩ => ?_
  refine Eventually.bind (fin_stage hp hfin hg hst hrc hmid2 hpc2 rfl) fun st3 ⟨hpc3, hctx3, hdg⟩ => ?_
  have hlen := length_hashBytes
    (bytesOf m0.dmem m0.regs.X1.toBitVec 18 ++ adrsOf (keyOf m0) z ++
      kidsOf cur (sibOf m0 z) (keyOf m0).leaf.toNat z)
  refine Eventually.mono (b6_stage hp hg hst hctx3 hdg (by omega) (by omega) hpc3 rfl) fun st4 ⟨h1, h2, h3⟩ => ?_
  refine ⟨h1, ?_, ?_⟩
  · rw [show m0.regs.X4.toBitVec + BitVec.ofNat 64 (18 * z) + BitVec.ofNat 64 18 =
      m0.regs.X4.toBitVec + BitVec.ofNat 64 (18 * (z + 1)) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2] at h2
    exact h2
  · rw [fstep_eq _ _ _ _ cur (sibOf m0 z) (by rw [getD_digests _ _ hz]; rfl)]
    exact h3

end

end

end NativeRustcArm.TreeFold
