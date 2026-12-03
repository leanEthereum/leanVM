/-
  Rv64mcFaithful.ProofF.Keccak.SumLocal.Mem

  **Memory facts the loop of `E::sum` over `verify_layer`'s closure 3 closes its side goals with**: the frame below
  `top` and the two stores of the running sum (at `top - 120`, `top - 112`) keep every word outside the callee's
  stack (`keep_chain`, `rd_chain`); a slice's words and sub-slices in a window (`win_sub`, `chunk_at`); an element's
  limbs (`elem_lo`, `elem_hi`); a callee's frame inside the caller's (`frame_call`).

  ## Main results

  * `addm8`, `win_sub`, `slot_le`, `keep_chain`, `rd_chain`, `chunk_at`, `chunk_length`, `elem_lo`, `elem_hi`,
    `frame_call`, `frame_chain`, `addk`, `subk`, `len_lt`, `len_ge`
-/

import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mcFaithful.ProofF.Keccak.SumLocal.Model
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mc.Proof.Multilinear.OwnSliceT
import Rv64mc.Proof.Whir.Mem

namespace Rv64mc.ProofF.Keccak.SumLocal

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters
open Rv64mc.ProofF.Heap (toNat_neg)
open Rv64mc.ProofF.Shared (stackW_sub)

/-- The second word of an element, back to the first. -/
theorem addm8 (a : Word) (x : Nat) :
    a + BitVec.ofNat 64 (x + 8) + 18446744073709551608#64 = a + BitVec.ofNat 64 x := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
  congr 1
  rw [show 8#64 + 18446744073709551608#64 = 0#64 from rfl, BitVec.add_zero]

/-- **A word range inside a window**, and its address as a number. -/
theorem win_sub {a : Word} {n o w : Nat} (h : inWindow a n = true) (ho : o + w ≤ n) :
    inWindow (a + BitVec.ofNat 64 o) w = true ∧ (a + BitVec.ofNat 64 o).toNat = a.toNat + o := by
  have := inWindow_iff.1 h
  have e : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_ofNat (by omega)
  exact ⟨inWindow_iff.2 (by rw [e]; omega), e⟩

/-- A frame slot at or above the loop's stack pointer `top - 160`. -/
theorem slot_le {top c : Word} {k : Nat} (ht : 160 ≤ top.toNat) (hc : c.toNat + k = 2 ^ 64) (hk : k ≤ 160) :
    top + 18446744073709551456#64 ≤ top + c := by
  rw [BitVec.le_def, toNat_neg (k := 160) rfl ht, toNat_neg hc (by omega)]; omega

/-- **The frame and the sum's two stores keep a word outside the stack below `top`.** -/
theorem rd_chain {env : EnvH} {top : Word} {m M : MachineState}
    (hfr : FrameW (fun a => StackW env top (fun _ => False) a) m M) (ht : env.stackLimit.toNat + 160 ≤ top.toNat)
    {b : Word} (hb : b.toNat < env.stackLimit.toNat ∨ top.toNat ≤ b.toNat) (v1 v2 : Word) :
    ((M.setMem (top + 18446744073709551496#64) v1).setMem (top + 18446744073709551504#64) v2).getMem b =
      m.getMem b := by
  have e1 := toNat_neg (t := top) (c := 18446744073709551496#64) (k := 120) rfl (by omega)
  have e2 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  rw [MachineState.getMem_setMem_ne (fun h => by rw [h, e2] at hb; omega),
    MachineState.getMem_setMem_ne (fun h => by rw [h, e1] at hb; omega)]
  exact hfr b fun hw => by rcases hw with ⟨h1, h2⟩ | h <;> omega

/-- `rd_chain` over a range. -/
theorem keep_chain {env : EnvH} {top : Word} {m M : MachineState}
    (hfr : FrameW (fun a => StackW env top (fun _ => False) a) m M) (ht : env.stackLimit.toNat + 160 ≤ top.toNat)
    {a : Word} {n : Nat} (ha : a.toNat + n ≤ env.stackLimit.toNat ∨ top.toNat ≤ a.toNat) (v1 v2 : Word) :
    Keeps m ((M.setMem (top + 18446744073709551496#64) v1).setMem (top + 18446744073709551504#64) v2) a n :=
  fun b hb => rd_chain hfr ht (by have := hb.1; have := hb.2; omega) v1 v2

theorem chunk_length (ws : List E) (j : Nat) : (chunk ws j).length = min 64 (ws.length - 64 * j) := by
  simp [chunk]

/-- **Chunk `j`'s elements**, at `P + 1024 j`. -/
theorem chunk_at {m : MachineState} {P : Word} {ws : List E} (h : EListAt m P (ws.map Model.limbs)) (j : Nat) :
    EListAt m (P + BitVec.ofNat 64 (1024 * j)) ((chunk ws j).map Model.limbs) := by
  rw [chunk, List.map_take, List.map_drop, show 1024 * j = 16 * (64 * j) by omega]
  exact Proof.Whir.EListAt.take (Proof.Multilinear.OwnSliceT.EListAt.drop h _) _

/-- **Element `j`'s low limb.** -/
theorem elem_lo {m : MachineState} {Q : Word} {ls : List E} (h : EListAt m Q (ls.map Model.limbs)) {j : Nat}
    (hj : j < ls.length) : m.getMem (Q + BitVec.ofNat 64 (16 * j)) = (Model.limbs ls[j]).1 := by
  have := (h.2 j (by simpa using hj)).1
  simpa [Layouts.E.c0, Layouts.E.byteSize] using this

/-- **Element `j`'s high limb.** -/
theorem elem_hi {m : MachineState} {Q : Word} {ls : List E} (h : EListAt m Q (ls.map Model.limbs)) {j : Nat}
    (hj : j < ls.length) : m.getMem (Q + BitVec.ofNat 64 (16 * j + 8)) = (Model.limbs ls[j]).2 := by
  have := (h.2 j (by simpa using hj)).2
  simp only [Layouts.E.c1, Layouts.E.byteSize, List.getElem_map] at this
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this

/-- **A callee's frame, at the loop's stack pointer, inside the function's.** -/
theorem frame_call {env : EnvH} {top : Word} {m X Y : MachineState} (ht : 160 ≤ top.toNat)
    (h : FrameW (fun a => StackW env top (fun _ => False) a) m X)
    (hc : ∀ a, ¬ StackW env (top + 18446744073709551456#64) (fun _ => False) a → Y.getMem a = X.getMem a) :
    FrameW (fun a => StackW env top (fun _ => False) a) m Y :=
  h.trans hc (stackW_sub 160 rfl ht)

/-- **The sum's two stores are in the function's frame.** -/
theorem frame_chain {env : EnvH} {top : Word} {m M : MachineState} (ht : env.stackLimit.toNat + 160 ≤ top.toNat)
    (h : FrameW (fun a => StackW env top (fun _ => False) a) m M) (v1 v2 : Word) :
    FrameW (fun a => StackW env top (fun _ => False) a) m
      ((M.setMem (top + 18446744073709551496#64) v1).setMem (top + 18446744073709551504#64) v2) := by
  have e1 := toNat_neg (t := top) (c := 18446744073709551496#64) (k := 120) rfl (by omega)
  have e2 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  exact (h.setMem (.inl ⟨by omega, by omega⟩)).setMem (.inl ⟨by omega, by omega⟩)

/-- Two offsets added. -/
theorem addk (a : Word) (x c : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 c = a + BitVec.ofNat 64 (x + c) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A count lowered by `c`, without wrapping. -/
theorem subk {x c : Nat} (hc : c ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 c = BitVec.ofNat 64 (x - c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

/-- **The chunk's length**, the weights left below 64. -/
theorem len_lt {ws : List E} {j : Nat} (hn : ws.length < 2 ^ 64)
    (h : BitVec.ofNat 64 (ws.length - 64 * j) < 64#64) :
    BitVec.ofNat 64 (ws.length - 64 * j) = BitVec.ofNat 64 (chunk ws j).length := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  rw [chunk_length]; congr 1; simp only [BitVec.toNat_ofNat] at h; omega

/-- **The chunk's length**, 64 weights or more left. -/
theorem len_ge {ws : List E} {j : Nat} (hn : ws.length < 2 ^ 64)
    (h : ¬ BitVec.ofNat 64 (ws.length - 64 * j) < 64#64) : 64#64 = BitVec.ofNat 64 (chunk ws j).length := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  rw [chunk_length]; congr 1; simp only [BitVec.toNat_ofNat] at h; omega

end Rv64mc.ProofF.Keccak.SumLocal
