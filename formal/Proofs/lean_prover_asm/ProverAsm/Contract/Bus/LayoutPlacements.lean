module

public import ProverAsm.Contract.Bus.Callees
public import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The buffer of the layout's placements

`LayoutLeft.placements`: after `layout_of`, the placements' `Vec` at `72` of the `Layout` has its entries in a live
heap block `(p, 24 * cap)`, with `len ≤ cap`. The block was not live before the call, it is off the stack below the
caller's frame, and each of its bytes was the runtime's or no data memory before the call: so it is off the caller's
frame, and off every other region that the caller had.
-/

namespace ProverAsm.Contract.Bus.Callees

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.LayoutDrop ProverAsm.Model.End ProverAsm.Model.Layout

public section

theorem fieldOf_of_usizeAt {d : DataMem} {a : BitVec 64} {k n : Nat} (h : UsizeAt d (off a (8 * k)) n) :
    fieldOf d a k = n := (ProverAsm.Bus.X64.wordAt_of_usizeAt h).2

/-- The layout of every size has placements. -/
theorem placements_pos (logB logM : Nat) (rows : Vector Nat 6) : 0 < (layoutOf logB logM rows).placements.length := by
  simp [layoutOf, stackedPlacementsRs, columnKappasRs]

variable [Kraken.Labels] {S : Nat} {σ σ' : RtState} {m m' : MachineData} {a : BitVec 64} {bs : List (BitVec 64 × Nat)}
  {L : LayoutRs}

omit [Kraken.Labels] in
/-- **The placements after `layout_of`**: `L`'s entries from `p`, 24 bytes each, in the live block `(p, 24 * cap)` of
`bs`, which is new since `m`, off the stack, and made of bytes that were the runtime's or no data memory at `m`. -/
theorem LayoutLeft.placements (h : LayoutLeft σ σ' m m' a bs L) (hf : ∀ b ∈ bs, Fresh S σ σ' m m' b.1 b.2)
    (hS : StackOk m S) (h0 : 0 < L.placements.length) :
    ∃ (p : BitVec 64) (cap : Nat), VecAt m'.dmem (off a 72) p L.placements.length ∧ L.placements.length ≤ cap ∧
      (∀ i (hi : i < L.placements.length), OptPlacementAt m'.dmem (off p (24 * i)) L.placements[i]) ∧
      (p, 24 * cap) ∈ bs ∧ (p, 24 * cap) ∈ σ'.live ∧ (p, 24 * cap) ∉ σ.live ∧
      Mapped m'.dmem p (24 * L.placements.length) ∧ OffStack m S p (24 * cap) ∧
      ∀ q, InRange p (24 * cap) q → (σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σ'.own q := by
  obtain ⟨⟨-, -, -, ⟨p, hv, hpl⟩, -⟩, hbs⟩ := h.layout m'.dmem fun _ _ ↦ rfl
  obtain ⟨cap, hcap, hptr, hlen, hle, hv'⟩ := id hv
  have hc : fieldOf m'.dmem (off a 72) 0 = cap :=
    fieldOf_of_usizeAt (by rwa [show off (off a 72) (8 * 0) = off a 72 from BitVec.add_zero _])
  have hp : bufOf m'.dmem (off a 72) = p := by
    unfold bufOf
    rw [fieldOf_of_usizeAt (k := 1) hptr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hmem : (p, 24 * cap) ∈ bs := by
    rw [hbs]
    refine List.mem_append_right _ ?_
    unfold vecBuf
    rw [hc, hp, ite_eq_right (by omega)]
    exact List.mem_singleton_self _
  obtain ⟨⟨hm, hnw, hby⟩, hl, hnl⟩ := hf _ hmem
  have hin : ∀ q, InRange p (24 * cap) q → ∃ i < 24 * cap, q = p + BitVec.ofNat 64 i := fun q hq ↦
    ⟨(q - p).toNat, hq, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
  have hsub : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := by
    have := hS.1
    have := (rspOf m).isLt
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hS.1),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨p, cap, hv, hle, hpl, hmem, hl, hnl, fun i hi ↦ hm i (by omega), ⟨hnw, ?_⟩, fun q hq ↦ ?_⟩
  · -- the lowest byte that both regions have would be a byte of the block on the stack
    have h1 := hS.1
    have h2 := hS.2.1
    have hnw' : p.toNat + 24 * cap ≤ 2 ^ 64 := hnw
    unfold Apart
    rw [hsub]
    by_contra hc
    have hi : (max p.toNat ((rspOf m).toNat - S)) - p.toNat < 24 * cap := by omega
    refine (hby _ hi).2.2 ?_
    have hnum : (p + BitVec.ofNat 64 (max p.toNat ((rspOf m).toNat - S) - p.toNat)).toNat =
        max p.toNat ((rspOf m).toNat - S) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := _ - _) (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    unfold scratchRet
    rw [NativeRustcX64.Sym.inRange_iff (by rw [hsub]; omega), hsub, hnum]
    omega
  · obtain ⟨i, hi, rfl⟩ := hin q hq
    exact ⟨(hby i hi).1.imp_right fun hx ↦ hx.resolve_right id, (hby i hi).2.1⟩

end

#guard_axioms placements_pos
#guard_axioms LayoutLeft.placements

end ProverAsm.Contract.Bus.Callees
