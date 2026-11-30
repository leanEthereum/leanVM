/-
  Rv64mc.Proof.Bus.BusBalB.PCLay

  The side loop's blocks as Model values (`BusBalB.PartC`), from the entry's `Layout` (`Spec.Bus.LayoutAt`, which
  `LayM` carries): side `k`'s blocks' vector at `a + 24 + 24 k` holds `sideBl l k` (`side_blocks`), each block's
  coordinates a `Vec<Form>` of live forms (`coord_at`), and a coordinate, read through any later memory that keeps
  the words below `NEXT` at the entry, is `add_scaled`'s `other` (`AddScaledF.OthV`) over `[0, NEXT)` at the entry
  (`othV_coord`): what the block's inner `add_scaled` (label 725) needs of its coordinate.

  ## Main definitions

  * `SBH`

  ## Main results

  * `side_blocks`, `sbh_ptr`, `blk_at_model`, `coord_at`, `othV_coord`
-/

import Rv64mc.Proof.Bus.BusBalB.PCInv

namespace Rv64mc.Proof.Bus.BusBalB.PC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Spec.Transcript (ArrayAt LiveVecAt)
open Rv64mc.Spec.Bus (LayoutAt BusBlockAt BlocksAt FormsAt LiveFormAt)
open Rv64mc.Proof.Layout.AddScaledF (OthV)
open Rv64mc.Proof.Layout.LayoutOkB (FormIdxOk)
open LeanVM.Protocol.Verifier (Form BusBlock)

variable {env : Env}

/-- Side `k`'s blocks' `Vec` header in the `Layout` at `a` (`push`, `pull`, `count`). -/
abbrev SBH (a : Word) (k : Nat) : Word := a + BitVec.ofNat 64 (24 + 24 * k)

/-- **Side `k`'s blocks** in the `Layout` `l` at `a`. -/
theorem side_blocks {m : MachineState} {a : Word} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hL : LayoutAt env m a l bc) {k : Nat} (hk : k < 3) : BlocksAt env m (SBH a k) (sideBl l k) := by
  match k, hk with
  | 0, _ => exact hL.push
  | 1, _ => exact hL.pull
  | 2, _ => exact hL.count

/-- The blocks' pointer word, as `BusBalT.SideOk` names it (`a + 32 + 24 k`). -/
theorem sbh_ptr (m : MachineState) (a : Word) (k : Nat) :
    vecPtr m (SBH a k) = m.getMem (a + BitVec.ofNat 64 (32 + 24 * k)) := by
  rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + 24 * k + 8 = 32 + 24 * k by omega]

/-- The blocks' length word, as `BusBalT.SideOk` names it (`a + 40 + 24 k`). -/
theorem sbh_len (m : MachineState) (a : Word) (k : Nat) :
    vecLen m (SBH a k) = m.getMem (a + BitVec.ofNat 64 (40 + 24 * k)) := by
  rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + 24 * k + 16 = 40 + 24 * k by omega]

/-- **Block `j` of side `k`**, at the blocks' pointer word `+ 48 j`: `BusBlockAt` of `(sideBl l k)[j]`, the
    blocks' length word their count. -/
theorem blk_at_model {m : MachineState} {a : Word} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hL : LayoutAt env m a l bc) {k : Nat} (hk : k < 3) :
    (m.getMem (a + BitVec.ofNat 64 (40 + 24 * k))).toNat = (sideBl l k).length ∧
      (m.getMem (a + BitVec.ofNat 64 (32 + 24 * k))).toNat + 48 * (sideBl l k).length ≤ (env.next m).toNat ∧
      ∀ j (hj : j < (sideBl l k).length),
        BusBlockAt env m (m.getMem (a + BitVec.ofNat 64 (32 + 24 * k)) + BitVec.ofNat 64 (48 * j)) (sideBl l k)[j] := by
  obtain ⟨ptr, cap, hv, hlv⟩ := side_blocks hL hk
  have hp : m.getMem (a + BitVec.ofNat 64 (32 + 24 * k)) = ptr := by rw [← sbh_ptr]; exact hv.ptr_eq
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · rw [← sbh_len, hv.len_eq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := hv.len_le; have := hv.cap_lt; omega)
  · rw [hp]; unfold Env.Live at hlv; simpa [Layouts.BusBlock.byteSize] using hlv
  · rw [hp]; exact hv.elems j hj

/-- **Coordinate `i` of a block** at `B`: a live form at its slot of the coordinates' buffer, the slot below
    `NEXT`. -/
theorem coord_at {m : MachineState} {B : Word} {b : BusBlock} (hb : BusBlockAt env m B b) {i : Nat}
    (hi : i < b.coordinates.length) :
    FormIn 0#64 (env.next m) m (vecPtr m B + BitVec.ofNat 64 (24 * i)) b.coordinates[i] ∧
      (vecPtr m B + BitVec.ofNat 64 (24 * i)).toNat + 24 ≤ (env.next m).toNat ∧
      (vecLen m B).toNat = b.coordinates.length := by
  obtain ⟨⟨ptr, cap, hv, hlv⟩, -⟩ := hb
  simp only [Layouts.BusBlock.coordinates, BitVec.add_zero] at hv hlv
  have hp : vecPtr m B = ptr := hv.ptr_eq
  unfold Env.Live at hlv
  simp only [Layouts.Form.byteSize] at hlv
  have hlt := (env.next m).isLt
  refine ⟨?_, ?_, ?_⟩
  · rw [hp]; exact hv.elems i hi
  · rw [hp, toNat_add_ofNat (by have := Nat.mul_le_mul_left 24 (show i + 1 ≤ b.coordinates.length by omega); omega)]
    have := Nat.mul_le_mul_left 24 (show i + 1 ≤ b.coordinates.length by omega); omega
  · rw [hv.len_eq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := hv.len_le; have := hv.cap_lt; omega)

/-- **A coordinate is `add_scaled`'s `other`** at a later memory `M` keeping the words below `NEXT` at the entry `m`:
    its terms over `[0, NEXT)` at `m`, `self`'s header at `a` and buffer at or above that `NEXT`. -/
theorem othV_coord {m M : MachineState} {h a : Word} {c : Form} {w : Nat}
    (hF : FormIn 0#64 (env.next m) m h c) (hh : h.toNat + 24 ≤ (env.next m).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next m).toNat → M.getMem b = m.getMem b)
    (hn : (env.next m).toNat ≤ (env.next M).toNat) (hidx : FormIdxOk w c) (hw : w ≤ 2 ^ 64)
    (ha : (env.next m).toNat ≤ a.toNat)
    (hbuf : (vecCap M a).toNat = 0 ∨ (env.next m).toNat ≤ (vecPtr M a).toNat) :
    OthV env 0#64 (env.next m) a (vecPtr M h) M c.terms := by
  have hF' := Layout.FormInKeep.formIn_keep hF (fun j hj => hk _ (by
    rw [toNat_add_ofNat (by omega)]; omega)) fun b _ h2 => hk b h2
  obtain ⟨q, cap, hv, -⟩ := hF'
  rw [hv.ptr_eq]
  exact ⟨hv.elems, hn, fun t ht i hi => lt_of_lt_of_le (hidx t ht i hi) hw, .inl ha,
    hbuf.imp id fun h => .inl h⟩

end Rv64mc.Proof.Bus.BusBalB.PC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.othV_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.othV_coord
