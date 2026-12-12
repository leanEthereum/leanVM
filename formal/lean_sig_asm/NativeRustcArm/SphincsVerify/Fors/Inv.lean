module

public import NativeRustcArm.SphincsVerify.Fors.Exec
public import NativeRustcArm.SphincsVerify.Fors.Idx

/-!
# The trees' states

`Ex r c m`: what the trees keep from the loop's head on (`ForsWords`, the leaves, the roots of the
trees before tree `c`). `Head r c m`: the loop's head `b32` before tree `c`. `Fix`: the registers
a tree's blocks and calls keep. `LeafSt`: tree `c`'s leaf hash in progress (its hasher at `6464`
having absorbed `x`, its address at `13520`). `LvlSt r c z m`: a node's head `b38` at height `z`,
the value after `z` steps at `10280`.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs NativeRustcArm.Sym
  LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

namespace Run

variable (r : Run)

theorem length_forsUpTo (c z : Nat) : (r.forsUpTo c z).length = 18 := by
  induction z with
  | zero => exact Run.length_th _ _ _
  | succ z _ =>
    rw [forsUpTo_succ]
    unfold forsStep forsNode
    exact Run.length_th _ _ _

theorem length_forsRoot {c : Nat} (hc : c < 16) : (r.forsRoot c).length = 18 := by
  rw [r.forsRoot_eq hc]
  exact r.length_forsUpTo c 10

theorem length_roots {c : Nat} (hc : c ≤ 16) :
    ((List.range c).map r.forsRoot).flatten.length = 18 * c := by
  rw [length_flatten_uniform' (n := 18) _ (by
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
  hc : c ≤ 16
  words : r.ForsWords m
  leaves : BytesAt m.dmem (r.off 12232) (wordsBytes (r.leaves.map Nat.toUInt64))
  roots : BytesAt m.dmem (r.off 14168) ((List.range c).map r.forsRoot).flatten

/-- **The loop's head** `b32` before tree `c`. -/
structure Head (r : Run) (c : Nat) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 16
  regs : r.ForsRegs c m

/-- The registers a tree's blocks and calls keep: X19 hasher A's buffer, X23 the leaf's address,
X26 the tree's leaf index, X28 the buffer's size. -/
structure Fix (r : Run) (c : Nat) (m : MachineData) : Prop where
  x19 : Run.RegIs m .X19 (r.off 6664)
  x23 : Run.RegIs m .X23 (r.off 13520)
  x26 : Run.RegIs m .X26 (BitVec.ofNat 64 (r.leafOf c))
  x28 : Run.RegIs m .X28 (BitVec.ofNat 64 136)

/-- The registers of tree `c`'s leaf: X22 its opening, X20 `c`, X21 the node's address, X25 hasher
A, and `Fix`. -/
structure LeafRegs (r : Run) (c : Nat) (m : MachineData) : Prop where
  fix : Fix r c m
  x22 : Run.RegIs m .X22 (r.off (288 + 198 * c))
  x20 : Run.RegIs m .X20 (BitVec.ofNat 64 c)
  x21 : Run.RegIs m .X21 (r.off 9632)
  x25 : Run.RegIs m .X25 (r.off 6464)

/-- **Tree `c`'s leaf hash in progress**: hasher A has absorbed `x`, the leaf's address at
`13520`. -/
structure LeafSt (r : Run) (c : Nat) (x : List UInt8) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 16
  regs : LeafRegs r c m
  adrs : BytesAt m.dmem (r.off 13520) (r.leafAdrs c)
  hasher : HasherAt r m 6464 x

/-- **Tree `c`'s leaf hash** at `10280`, the digest of its input. -/
structure LeafDone (r : Run) (c : Nat) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 16
  regs : LeafRegs r c m
  w224 : r.WordAt m 224 (r.addr (288 + 198 * c))
  out : BytesAt m.dmem (r.off 10280) (hashBytes (r.seed ++ r.leafAdrs c ++ (r.openingOf c).secret))

/-- **A node's head** `b38` at height `z` of tree `c`. -/
structure LvlSt (r : Run) (c z : Nat) (m : MachineData) : Prop where
  keep : Keep r m
  ex : Ex r c m
  hc : c < 16
  hz : z < 10
  fix : Fix r c m
  x20 : Run.RegIs m .X20 (BitVec.ofNat 64 c)
  x21 : Run.RegIs m .X21 (r.off 9632)
  x25 : Run.RegIs m .X25 (r.off 6464)
  x27 : Run.RegIs m .X27 (BitVec.ofNat 64 z)
  w224 : r.WordAt m 224 (r.addr (288 + 198 * c))
  cur : BytesAt m.dmem (r.off 10280) (r.forsUpTo c z)

/-- **The trees' kept facts survive a change outside the window.** -/
theorem Ex.of_out {r : Run} {c : Nat} {m m₁ : MachineData} (h : Ex r c m) (hout : Out r m m₁) :
    Ex r c m₁ := by
  have hl := r.leaves_length
  have hr := r.length_roots h.hc
  have hc16 := h.hc
  obtain ⟨w216, k232, t240⟩ := h.words
  refine ⟨h.hc, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hout 216 _ (by rw [length_wordBytes]; omega) (by unfold OutW; rw [length_wordBytes]; omega)
      w216
  · exact hout 232 _ (by rw [length_be32']; omega) (by unfold OutW; rw [length_be32']; omega) k232
  · exact hout 240 _ (by rw [length_be64']; omega) (by unfold OutW; rw [length_be64']; omega) t240
  · have : (wordsBytes (r.leaves.map Nat.toUInt64)).length = 128 := by
      rw [Proof.length_wordsBytes, List.length_map, hl]
    exact hout 12232 _ (by rw [this]; omega) (by unfold OutW; omega) h.leaves
  · exact hout 14168 _ (by rw [hr]; omega) (by unfold OutW; omega) h.roots

section
variable {r : Run} {c : Nat} [Labels]

/-- A block keeping `Fix`'s registers, as the atoms they are. -/
def KeepsF (S : SState) : Prop :=
  S.reg .X19 = some (.reg .X19) ∧ S.reg .X23 = some (.reg .X23) ∧ S.reg .X26 = some (.reg .X26) ∧
    S.reg .X28 = some (.reg .X28)

theorem Fix.of_block {m m₁ : MachineData} {S : SState} (h : Fix r c m)
    (hm : Match (r.env m) S m₁) (hk : KeepsF S) : Fix r c m₁ :=
  ⟨regIs_keep hm hk.1 h.x19, regIs_keep hm hk.2.1 h.x23, regIs_keep hm hk.2.2.1 h.x26,
    regIs_keep hm hk.2.2.2 h.x28⟩

omit [Labels] in
theorem Fix.of_saved {m₁ m₂ : MachineData} (h : Fix r c m₁) (hS : Saved m₁ m₂) : Fix r c m₂ :=
  ⟨regIs_of_saved hS (by decide) h.x19, regIs_of_saved hS (by decide) h.x23,
    regIs_of_saved hS (by decide) h.x26, regIs_of_saved hS (by decide) h.x28⟩

/-- A block keeping the callee-saved registers of a leaf, as the atoms they are. -/
def KeepsL (S : SState) : Prop :=
  KeepsF S ∧ S.reg .X22 = some (.reg .X22) ∧ S.reg .X20 = some (.reg .X20) ∧
    S.reg .X21 = some (.reg .X21) ∧ S.reg .X25 = some (.reg .X25)

theorem LeafRegs.of_block {m m₁ : MachineData} {S : SState}
    (h : LeafRegs r c m) (hm : Match (r.env m) S m₁) (hk : KeepsL S) : LeafRegs r c m₁ :=
  ⟨h.fix.of_block hm hk.1, regIs_keep hm hk.2.1 h.x22, regIs_keep hm hk.2.2.1 h.x20,
    regIs_keep hm hk.2.2.2.1 h.x21, regIs_keep hm hk.2.2.2.2 h.x25⟩

omit [Labels] in
theorem LeafRegs.of_saved {m₁ m₂ : MachineData} (h : LeafRegs r c m₁)
    (hS : Saved m₁ m₂) : LeafRegs r c m₂ :=
  ⟨h.fix.of_saved hS, regIs_of_saved hS (by decide) h.x22, regIs_of_saved hS (by decide) h.x20,
    regIs_of_saved hS (by decide) h.x21, regIs_of_saved hS (by decide) h.x25⟩

omit [Labels] in
/-- `PK.seed` in the frame. -/
theorem seed_mem {m : MachineData} (h : r.Inputs m) : BytesAt m.dmem (r.off 248) r.seed := by
  have := bytesAt_slice' h.1 0 18
  rw [List.drop_zero] at this
  exact this

end

end Fors

end

end NativeRustcArm.SphincsVerifyProof
