module

public import NativeRustcArm.SphincsVerify.Fors.Exec
public import NativeRustcArm.SphincsVerify.Fors.Idx

/-!
# The trees' states

`Ex r c m`: what the trees keep from the loop's head on (`ForsWords`, the leaves, the roots of the
trees before tree `c`). `Head r c m`: the loop's head `b33` before tree `c`. `Fix`: the registers
every block and call of a tree keeps. `LeafSt`: tree `c`'s leaf hash in progress (its hasher at
`7512` having absorbed `x`, its address at `15256`). `LvlSt r c z m`: a node's head `b39` at height
`z`, the value after `z` steps at `11256`.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs NativeRustcArm.Sym
  LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

namespace Run

variable (r : Run)

theorem length_forsUpTo (c z : Nat) : (r.forsUpTo c z).length = 20 := by
  induction z with
  | zero => exact Run.length_th _ _ _
  | succ z _ =>
    rw [forsUpTo_succ]
    unfold forsStep forsNode
    exact Run.length_th _ _ _

theorem length_forsRoot {c : Nat} (hc : c < 17) : (r.forsRoot c).length = 20 := by
  rw [r.forsRoot_eq hc]
  exact r.length_forsUpTo c 10

theorem length_roots {c : Nat} (hc : c ≤ 17) :
    ((List.range c).map r.forsRoot).flatten.length = 20 * c := by
  rw [length_flatten_uniform' (n := 20) _ (by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact r.length_forsRoot (by rw [List.mem_range] at hi; omega)), List.length_map,
    List.length_range]

end Run

theorem length_be64' (x : UInt64) : (be64 x).length = 8 := rfl

theorem length_be32' (x : UInt32) : (be32 x).length = 4 := rfl

namespace Fors

/-- **What the trees keep**: the words the trees read, the leaves, the roots of the trees before
tree `c`. -/
structure Ex (r : Run) (c : Nat) (m : MachineData) : Prop where
  hc : c ≤ 17
  words : r.ForsWords m
  leaves : BytesAt m.dmem (r.off 14464) (wordsBytes (r.leaves.map Nat.toUInt64))
  roots : BytesAt m.dmem (r.off 16056) ((List.range c).map r.forsRoot).flatten

/-- **The loop's head** `b33` before tree `c`. -/
structure Head (r : Run) (c : Nat) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 17
  regs : r.ForsRegs c m

/-- The registers every block and call of a tree keeps: X20 hasher A's buffer, X24 the buffer's
size. -/
structure Fix (r : Run) (m : MachineData) : Prop where
  x20 : Run.RegIs m .X20 (r.off 7712)
  x24 : Run.RegIs m .X24 (BitVec.ofNat 64 136)

/-- Register `x` holds the tree's big-endian word. -/
def BeIn (r : Run) (m : MachineData) (x : XReg) : Prop :=
  wordBytes (m.regs.getXReg x) = be64 r.tree0

/-- The registers of tree `c`'s leaf: X19 `c`, X21 the leaf address's scratch, X22 the leaf shifted
by 24, X23 the tree's big-endian word, X25 its opening, X26 `3`, and `Fix`. -/
structure LeafRegs (r : Run) (c : Nat) (m : MachineData) : Prop where
  fix : Fix r m
  x19 : Run.RegIs m .X19 (BitVec.ofNat 64 c)
  x21 : Run.RegIs m .X21 (r.off 15256)
  x22 : Run.RegIs m .X22 ((r.leaf0 <<< 24).toBitVec)
  x23 : BeIn r m .X23
  x25 : Run.RegIs m .X25 (r.off (732 + 220 * c))
  x26 : Run.RegIs m .X26 3

/-- **Tree `c`'s leaf hash in progress**: hasher A has absorbed `x`, the leaf's index at `64`, the
leaf's address at `15256`. -/
structure LeafSt (r : Run) (c : Nat) (x : List UInt8) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 17
  regs : LeafRegs r c m
  w64 : r.WordAt m 64 (r.leafOf c).toUInt64
  adrs : BytesAt m.dmem (r.off 15256) (r.leafAdrs c)
  hasher : HasherAt r m 7512 x

/-- **Tree `c`'s leaf hash** at `11256`, the digest of its input; the opening's address at `56`. -/
structure LeafDone (r : Run) (c : Nat) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 17
  regs : LeafRegs r c m
  w56 : r.WordAt m 56 (r.addr (732 + 220 * c))
  w64 : r.WordAt m 64 (r.leafOf c).toUInt64
  out : BytesAt m.dmem (r.off 11256) (hashBytes (r.seed ++ r.leafAdrs c ++ (r.openingOf c).secret))

/-- **A node's head** `b39` at height `z` of tree `c`: X19 `c`, X22 the leaf shifted by 24, X23 the
tree's big-endian word, X25 `z`, X26 `3`. -/
structure LvlSt (r : Run) (c z : Nat) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 17
  hz : z < 10
  fix : Fix r m
  x19 : Run.RegIs m .X19 (BitVec.ofNat 64 c)
  x22 : Run.RegIs m .X22 ((r.leaf0 <<< 24).toBitVec)
  x23 : BeIn r m .X23
  x25 : Run.RegIs m .X25 (BitVec.ofNat 64 z)
  x26 : Run.RegIs m .X26 3
  w56 : r.WordAt m 56 (r.addr (732 + 220 * c))
  w64 : r.WordAt m 64 (r.leafOf c).toUInt64
  cur : BytesAt m.dmem (r.off 11256) (r.forsUpTo c z)

/-- **The trees' kept facts survive a change outside the window.** -/
theorem Ex.of_out {r : Run} {c : Nat} {m m₁ : MachineData} (h : Ex r c m) (hout : Out r m m₁) :
    Ex r c m₁ := by
  have hl := r.leaves_length
  have hr := r.length_roots h.hc
  have hc17 := h.hc
  obtain ⟨w40, w48⟩ := h.words
  refine ⟨h.hc, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact hout 40 _ (by rw [length_wordBytes]; omega) (by unfold OutW; rw [length_wordBytes]; omega) w40
  · exact hout 48 _ (by rw [length_wordBytes]; omega) (by unfold OutW; rw [length_wordBytes]; omega) w48
  · have : (wordsBytes (r.leaves.map Nat.toUInt64)).length = 136 := by
      rw [Proof.length_wordsBytes, List.length_map, hl]
    exact hout 14464 _ (by rw [this]; omega) (by unfold OutW; omega) h.leaves
  · exact hout 16056 _ (by rw [hr]; omega) (by unfold OutW; omega) h.roots

section
variable {r : Run} {c : Nat} [Labels]

/-- A block keeping `Fix`'s registers, as the atoms they are. -/
def KeepsF (S : SState) : Prop :=
  S.reg .X20 = some (.reg .X20) ∧ S.reg .X24 = some (.reg .X24)

theorem Fix.of_block {m m₁ : MachineData} {S : SState} (h : Fix r m)
    (hm : Match (r.env m) S m₁) (hk : KeepsF S) : Fix r m₁ :=
  ⟨regIs_keep hm hk.1 h.x20, regIs_keep hm hk.2 h.x24⟩

omit [Labels] in
theorem Fix.of_saved {m₁ m₂ : MachineData} (h : Fix r m₁) (hS : Saved m₁ m₂) : Fix r m₂ :=
  ⟨regIs_of_saved hS (by native_decide) h.x20, regIs_of_saved hS (by native_decide) h.x24⟩

theorem BeIn.keep {m m₁ : MachineData} {rs : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {S : SState} (hm : Match (Env.ofMachine m rs vars) S m₁) {x : XReg}
    (hs : S.reg x = some (.reg x)) (h : BeIn r m x) : BeIn r m₁ x := by
  have := regIs_keep hm hs (v := (m.regs.getXReg x).toBitVec) rfl
  unfold Run.RegIs at this
  unfold BeIn at *
  rw [UInt64.toBitVec_inj.mp this]
  exact h

/-- A block copying register `x` to `y`. -/
theorem BeIn.move {m m₁ : MachineData} {vars : Nat → BitVec 64} {S : SState} {x y : XReg}
    (hm : Match (r.env m vars) S m₁) (hs : S.reg y = some (.reg x)) (h : BeIn r m x) :
    BeIn r m₁ y := by
  have := hm.regs y _ hs
  unfold BeIn at *
  rw [UInt64.toBitVec_inj.mp (this.trans rfl)]
  exact h

omit [Labels] in
theorem BeIn.of_saved {m₁ m₂ : MachineData} {x : XReg} (hS : Saved m₁ m₂)
    (hx : calleeSaved x = true) (h : BeIn r m₁ x) : BeIn r m₂ x := by
  unfold BeIn at *
  rw [hS.1 _ hx]
  exact h

/-- A block keeping the callee-saved registers of a leaf, as the atoms they are. -/
def KeepsL (S : SState) : Prop :=
  KeepsF S ∧ S.reg .X19 = some (.reg .X19) ∧ S.reg .X21 = some (.reg .X21) ∧
    S.reg .X22 = some (.reg .X22) ∧ S.reg .X23 = some (.reg .X23) ∧
    S.reg .X25 = some (.reg .X25) ∧ S.reg .X26 = some (.reg .X26)

theorem LeafRegs.of_block {m m₁ : MachineData} {S : SState}
    (h : LeafRegs r c m) (hm : Match (r.env m) S m₁) (hk : KeepsL S) : LeafRegs r c m₁ :=
  ⟨h.fix.of_block hm hk.1, regIs_keep hm hk.2.1 h.x19, regIs_keep hm hk.2.2.1 h.x21,
    regIs_keep hm hk.2.2.2.1 h.x22, h.x23.keep hm hk.2.2.2.2.1, regIs_keep hm hk.2.2.2.2.2.1 h.x25,
    regIs_keep hm hk.2.2.2.2.2.2 h.x26⟩

omit [Labels] in
theorem LeafRegs.of_saved {m₁ m₂ : MachineData} (h : LeafRegs r c m₁)
    (hS : Saved m₁ m₂) : LeafRegs r c m₂ :=
  ⟨h.fix.of_saved hS, regIs_of_saved hS (by native_decide) h.x19, regIs_of_saved hS (by native_decide) h.x21,
    regIs_of_saved hS (by native_decide) h.x22, BeIn.of_saved hS (by native_decide) h.x23,
    regIs_of_saved hS (by native_decide) h.x25, regIs_of_saved hS (by native_decide) h.x26⟩

omit [Labels] in
/-- `PK.seed` in the frame. -/
theorem seed_mem {m : MachineData} (h : r.Inputs m) : BytesAt m.dmem (r.off 72) r.seed := by
  have := bytesAt_slice' h.1 0 20
  rw [List.drop_zero] at this
  exact this

end

end Fors

end

end NativeRustcArm.SphincsVerifyProof
