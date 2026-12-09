module

public import NativeRustcArm.SphincsVerify.Fors.Exec
public import NativeRustcArm.SphincsVerify.Fors.Idx

/-!
# The trees' states

`Ex r c m`: what the trees keep from the loop's head on (the word at `32`, the tree's bytes at
`48`, the leaves, the roots of the trees before tree `c`). `Head r c m`: the loop's head `b46`
before tree `c`. `LeafSt`: tree `c`'s leaf hash in progress (its hasher at `10520` having
absorbed `x`, its address at `22544`). `LvlSt r c z m`: a node's head `b52` at height `z`, the
value after `z` steps at `17360`.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs NativeRustcArm.Sym
  LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-- **What the trees keep**. -/
structure Ex (r : Run) (c : Nat) (m : MachineData) : Prop where
  hc : c ≤ 28
  w32 : r.WordAt m 32 (r.addr 23848)
  t48 : BytesAt m.dmem (r.off 48) (be64 r.tree0)
  leaves : BytesAt m.dmem (r.off 23848) (wordsBytes (r.leaves.map Nat.toUInt64))
  roots : BytesAt m.dmem (r.off 25136) ((List.range c).map r.forsRoot).flatten

/-- **The loop's head** `b46` before tree `c`. -/
structure Head (r : Run) (c : Nat) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 28
  regs : r.ForsRegs c m

/-- The registers of tree `c`'s leaf: X19 its leaf index, X22 its opening, X28 `c`, X26 the key
pair's word, X24 the leaves, X20 hasher A's buffer, X21 the address, X25 `136`. -/
structure LeafRegs (r : Run) (c : Nat) (m : MachineData) : Prop where
  x19 : Run.RegIs m .X19 (BitVec.ofNat 64 (r.leafOf c))
  x22 : Run.RegIs m .X22 (r.off (92 + 198 * c))
  x28 : Run.RegIs m .X28 (BitVec.ofNat 64 c)
  x26 : Run.RegIs m .X26 (r.leaf0 <<< 24).toBitVec
  x24 : Run.RegIs m .X24 (r.off 23848)
  x20 : Run.RegIs m .X20 (r.off 10720)
  x21 : Run.RegIs m .X21 (r.off 22544)
  x25 : Run.RegIs m .X25 (BitVec.ofNat 64 136)

/-- **Tree `c`'s leaf hash in progress**: hasher A has absorbed `x`, the leaf's address at
`22544`. -/
structure LeafSt (r : Run) (c : Nat) (x : List UInt8) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 28
  regs : LeafRegs r c m
  adrs : BytesAt m.dmem (r.off 22544) (r.leafAdrs c)
  hasher : HasherAt r m 10520 x

/-- **Tree `c`'s leaf hash** at `17360`, the digest of its input. -/
structure LeafDone (r : Run) (c : Nat) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 28
  regs : LeafRegs r c m
  w40 : r.WordAt m 40 (r.addr (92 + 198 * c))
  out : BytesAt m.dmem (r.off 17360) (hashBytes (r.seed ++ r.leafAdrs c ++ (r.openingOf c).secret))

/-- **A node's head** `b52` at height `z` of tree `c`. -/
structure LvlSt (r : Run) (c z : Nat) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 28
  hz : z < 10
  x13 : Run.RegIs m .X13 (r.off 16064)
  x24 : Run.RegIs m .X24 (BitVec.ofNat 64 z)
  x19 : Run.RegIs m .X19 (BitVec.ofNat 64 (r.leafOf c))
  x28 : Run.RegIs m .X28 (BitVec.ofNat 64 c)
  x26 : Run.RegIs m .X26 (r.leaf0 <<< 24).toBitVec
  x20 : Run.RegIs m .X20 (r.off 10720)
  x25 : Run.RegIs m .X25 (BitVec.ofNat 64 136)
  w40 : r.WordAt m 40 (r.addr (92 + 198 * c))
  cur : BytesAt m.dmem (r.off 17360) (r.forsUpTo c z)

namespace Run

variable (r : Run)

theorem length_forsUpTo (c z : Nat) : (r.forsUpTo c z).length = 18 := by
  induction z with
  | zero => exact length_th _ _ _
  | succ z _ =>
    rw [forsUpTo_succ]
    unfold forsStep forsNode
    exact length_th _ _ _

theorem length_forsRoot {c : Nat} (hc : c < 28) : (r.forsRoot c).length = 18 := by
  rw [r.forsRoot_eq hc]
  exact r.length_forsUpTo c 10

theorem length_roots {c : Nat} (hc : c ≤ 28) :
    ((List.range c).map r.forsRoot).flatten.length = 18 * c := by
  rw [length_flatten_uniform' (n := 18) _ (by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact r.length_forsRoot (by rw [List.mem_range] at hi; omega)), List.length_map,
    List.length_range]

end Run

theorem length_be64' (x : UInt64) : (be64 x).length = 8 := rfl

/-- **The trees' kept facts survive a change outside the window.** -/
theorem Ex.of_out {r : Run} {c : Nat} {m m₁ : MachineData} (h : Ex r c m) (hout : Out r m m₁) :
    Ex r c m₁ := by
  have hl := r.leaves_length
  have hr := r.length_roots h.hc
  have hc28 := h.hc
  refine ⟨h.hc, ?_, ?_, ?_, ?_⟩
  · exact hout 32 _ (by rw [length_wordBytes]; omega) (by unfold OutW; rw [length_wordBytes]; omega)
      h.w32
  · exact hout 48 _ (by rw [length_be64']; omega) (by unfold OutW; rw [length_be64']; omega) h.t48
  · have : (wordsBytes (r.leaves.map Nat.toUInt64)).length = 224 := by
      rw [Proof.length_wordsBytes, List.length_map, hl]
    exact hout 23848 _ (by rw [this]; omega) (by unfold OutW; omega) h.leaves
  · exact hout 25136 _ (by rw [hr]; omega) (by unfold OutW; omega) h.roots

section
variable {r : Run} {c : Nat} [Labels]

/-- A block keeping the callee-saved registers of a leaf, as the atoms they are. -/
def KeepsL (S : SState) : Prop :=
  S.reg .X19 = some (.reg .X19) ∧ S.reg .X22 = some (.reg .X22) ∧ S.reg .X28 = some (.reg .X28) ∧
    S.reg .X26 = some (.reg .X26) ∧ S.reg .X24 = some (.reg .X24) ∧ S.reg .X20 = some (.reg .X20) ∧
    S.reg .X21 = some (.reg .X21) ∧ S.reg .X25 = some (.reg .X25)

theorem LeafRegs.of_block {m m₁ : MachineData} {S : SState}
    (h : LeafRegs r c m) (hm : Match (r.env m) S m₁) (hk : KeepsL S) : LeafRegs r c m₁ :=
  ⟨regIs_keep hm hk.1 h.x19, regIs_keep hm hk.2.1 h.x22, regIs_keep hm hk.2.2.1 h.x28,
    regIs_keep hm hk.2.2.2.1 h.x26, regIs_keep hm hk.2.2.2.2.1 h.x24,
    regIs_keep hm hk.2.2.2.2.2.1 h.x20, regIs_keep hm hk.2.2.2.2.2.2.1 h.x21,
    regIs_keep hm hk.2.2.2.2.2.2.2 h.x25⟩

omit [Labels] in
theorem LeafRegs.of_saved {m₁ m₂ : MachineData} (h : LeafRegs r c m₁)
    (hS : Saved m₁ m₂) : LeafRegs r c m₂ :=
  ⟨regIs_of_saved hS (by decide) h.x19, regIs_of_saved hS (by decide) h.x22,
    regIs_of_saved hS (by decide) h.x28, regIs_of_saved hS (by decide) h.x26,
    regIs_of_saved hS (by decide) h.x24, regIs_of_saved hS (by decide) h.x20,
    regIs_of_saved hS (by decide) h.x21, regIs_of_saved hS (by decide) h.x25⟩

omit [Labels] in
/-- `PK.seed` in the frame. -/
theorem seed_mem {m : MachineData} (h : r.Inputs m) : BytesAt m.dmem (r.off 56) r.seed := by
  have := bytesAt_slice' h.1 0 18
  rw [List.drop_zero] at this
  exact this

end

end

end NativeRustcArm.SphincsVerifyProof
