/-
  Rv64mcFaithful.ProofF.Keccak.SumLocal.Loop

  **The loop of `E::sum` over `verify_layer`'s closure 3**, from its head (label 114, `pc` 228) with `k` pairs left
  (`LInv`): the running sum stored, the chunk's length (`min` of the weights left and 64), `eq_lane`'s element,
  `dot(eq_z, chunk)` (`DotC`), the product by three `clmul`s and the inlined reduction, added to the sum; then the
  head again with `k - 1` pairs left, or (`k = 1`) the return with the sum (`SumLocalPost`). `dot`'s stop is the
  function's (`atLocal_none`). One executor run (`body`, through the inner head, label 43), its side goals closed by
  `Mem.lean`'s facts; `loop` is `Total.loop` over it.

  ## Main definitions

  * `Slots`, `LInv`

  ## Main results

  * `Slots.chain`, `Slots.call`, `slice_chain`, `chunk_slice`, `acc_lo`, `acc_hi`, `ofNat_pred`, `Acc.step`,
    `post_of`
-/

import Rv64mcFaithful.ProofF.Keccak.SumLocal.Defs
import Rv64mcFaithful.ProofF.Keccak.SumLocal.Mem
import Rv64mc.TacticH.SymTH
import Rv64mc.GenF.Link.Verifier.Field.E

namespace Rv64mc.ProofF.Keccak.SumLocal

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Field
open Rv64mc.ProofF.Shared.Contracts (ESliceH DotC ClmulC)
open Rv64mc.ProofF.Heap (toNat_neg)
open Rv64mc.GenF.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3 (Link tmpl)

/-- **The frame's slots** below `top`: the return address and the twelve saved registers, `eq_z`'s pointer `Z` and
length `nz`, the chunks' stride `1024` and size `64`. -/
def Slots (top ret : Word) (regs : Reg → Word) (Z nz : Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M.getMem (top + 18446744073709551568#64) = regs .x20 ∧
    M.getMem (top + 18446744073709551560#64) = regs .x21 ∧ M.getMem (top + 18446744073709551552#64) = regs .x22 ∧
    M.getMem (top + 18446744073709551544#64) = regs .x23 ∧ M.getMem (top + 18446744073709551536#64) = regs .x24 ∧
    M.getMem (top + 18446744073709551528#64) = regs .x25 ∧ M.getMem (top + 18446744073709551520#64) = regs .x26 ∧
    M.getMem (top + 18446744073709551512#64) = regs .x27 ∧ M.getMem (top + 18446744073709551480#64) = Z ∧
    M.getMem (top + 18446744073709551472#64) = nz ∧ M.getMem (top + 18446744073709551464#64) = 1024#64 ∧
    M.getMem (top + 18446744073709551488#64) = 64#64

/-- **The loop's head** (label 114) with `k` pairs left of `N = (pairs ws ls).length` (`j = N - k` done): the stack
pointer, the chunk size `x17`, the count `x19`, the chunk's pointer `x20`, `eq_lane`'s cursor `x8` (8 past the next
element), the weights left `x9`, the sum of the first `j` terms in `x5`, `x11` (`Acc`); the slots; the frame below
`top`, the static data and the code kept. -/
def LInv (env : EnvH) (top ret : Word) (regs : Reg → Word) (m : MachineState) (P Qp Z : Word)
    (ws zs ls : List E) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551456#64 ∧ R .x17 = 64#64 ∧ R .x19 = BitVec.ofNat 64 k ∧ 0 < k ∧
    k ≤ (pairs ws ls).length ∧
    R .x20 = P + BitVec.ofNat 64 (1024 * ((pairs ws ls).length - k)) ∧
    R .x8 = Qp + BitVec.ofNat 64 (16 * ((pairs ws ls).length - k) + 8) ∧
    R .x9 = BitVec.ofNat 64 (ws.length - 64 * ((pairs ws ls).length - k)) ∧
    Acc ws zs ls ((pairs ws ls).length - k) (R .x5, R .x11) ∧
    Slots top ret regs Z (BitVec.ofNat 64 zs.length) M ∧
    FrameW (fun a => StackW env top (fun _ => False) a) m M ∧ env.Static M ∧ M.code = m.code

/-- The slots across the sum's two stores. -/
theorem Slots.chain {top ret Z nz : Word} {regs : Reg → Word} {M : MachineState} (ht : 160 ≤ top.toNat)
    (h : Slots top ret regs Z nz M) (v1 v2 : Word) :
    Slots top ret regs Z nz
      ((M.setMem (top + 18446744073709551496#64) v1).setMem (top + 18446744073709551504#64) v2) := by
  have e1 := toNat_neg (t := top) (c := 18446744073709551496#64) (k := 120) rfl (by omega)
  have e2 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have k : ∀ (c : Word) (n : Nat), c.toNat + n = 2 ^ 64 → n ≤ 160 → n ≠ 120 → n ≠ 112 →
      ((M.setMem (top + 18446744073709551496#64) v1).setMem (top + 18446744073709551504#64) v2).getMem (top + c) =
        M.getMem (top + c) := fun c n hc hn h1 h2 => by
    have e := toNat_neg (t := top) hc (by omega)
    rw [MachineState.getMem_setMem_ne (fun h => by rw [h, e2] at e; omega),
      MachineState.getMem_setMem_ne (fun h => by rw [h, e1] at e; omega)]
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17⟩ := h
  exact ⟨(k _ 8 rfl (by omega) (by omega) (by omega)).trans s1, (k _ 16 rfl (by omega) (by omega) (by omega)).trans s2,
    (k _ 24 rfl (by omega) (by omega) (by omega)).trans s3, (k _ 32 rfl (by omega) (by omega) (by omega)).trans s4,
    (k _ 40 rfl (by omega) (by omega) (by omega)).trans s5, (k _ 48 rfl (by omega) (by omega) (by omega)).trans s6,
    (k _ 56 rfl (by omega) (by omega) (by omega)).trans s7, (k _ 64 rfl (by omega) (by omega) (by omega)).trans s8,
    (k _ 72 rfl (by omega) (by omega) (by omega)).trans s9, (k _ 80 rfl (by omega) (by omega) (by omega)).trans s10,
    (k _ 88 rfl (by omega) (by omega) (by omega)).trans s11, (k _ 96 rfl (by omega) (by omega) (by omega)).trans s12,
    (k _ 104 rfl (by omega) (by omega) (by omega)).trans s13,
    (k _ 136 rfl (by omega) (by omega) (by omega)).trans s14,
    (k _ 144 rfl (by omega) (by omega) (by omega)).trans s15,
    (k _ 152 rfl (by omega) (by omega) (by omega)).trans s16,
    (k _ 128 rfl (by omega) (by omega) (by omega)).trans s17⟩

/-- The slots across a callee that keeps every word at and above the loop's stack pointer. -/
theorem Slots.call {top ret Z nz : Word} {regs : Reg → Word} {X Y : MachineState} (ht : 160 ≤ top.toNat)
    (h : Slots top ret regs Z nz X) (hk : ∀ a, top + 18446744073709551456#64 ≤ a → Y.getMem a = X.getMem a) :
    Slots top ret regs Z nz Y := by
  have k : ∀ (c : Word) (n : Nat), c.toNat + n = 2 ^ 64 → n ≤ 160 → Y.getMem (top + c) = X.getMem (top + c) :=
    fun c n hc hn => hk _ (slot_le ht hc hn)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17⟩ := h
  exact ⟨(k _ 8 rfl (by omega)).trans s1, (k _ 16 rfl (by omega)).trans s2, (k _ 24 rfl (by omega)).trans s3,
    (k _ 32 rfl (by omega)).trans s4, (k _ 40 rfl (by omega)).trans s5, (k _ 48 rfl (by omega)).trans s6,
    (k _ 56 rfl (by omega)).trans s7, (k _ 64 rfl (by omega)).trans s8, (k _ 72 rfl (by omega)).trans s9,
    (k _ 80 rfl (by omega)).trans s10, (k _ 88 rfl (by omega)).trans s11, (k _ 96 rfl (by omega)).trans s12,
    (k _ 104 rfl (by omega)).trans s13, (k _ 136 rfl (by omega)).trans s14, (k _ 144 rfl (by omega)).trans s15,
    (k _ 152 rfl (by omega)).trans s16, (k _ 128 rfl (by omega)).trans s17⟩

/-- **A slice of the entry, after the frame and the sum's stores, for a callee at the loop's stack pointer.** -/
theorem slice_chain {env : EnvH} {top : Word} {m M : MachineState}
    (hfr : FrameW (fun a => StackW env top (fun _ => False) a) m M) (ht : env.stackLimit.toNat + 160 ≤ top.toNat)
    {a len : Word} {xs : List E} (h : ESliceH env top a len xs m) (v1 v2 : Word) :
    ESliceH env (top + 18446744073709551456#64) a len xs
      ((M.setMem (top + 18446744073709551496#64) v1).setMem (top + 18446744073709551504#64) v2) := by
  obtain ⟨hl, he, hw⟩ := h
  have e := toNat_neg (t := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
  refine ⟨hl, ?_, ?_⟩
  · rcases hw with rfl | ⟨-, -, ho⟩
    · exact ⟨by simpa using he.1, nofun⟩
    · exact EListAt.keep (m := m) he (keep_chain hfr ht (by simpa [Layouts.E.byteSize] using ho) v1 v2)
  · rcases hw with rfl | ⟨ha, hw, ho⟩
    · exact .inl rfl
    · exact .inr ⟨ha, hw, by simp only [GenF.Layouts.E.byteSize] at ho ⊢; rw [e]; omega⟩

/-- **Chunk `j` as `dot`'s slice**, its length the elements left up to 64. -/
theorem chunk_slice {env : EnvH} {top P : Word} {m : MachineState} {ws : List E}
    (h : ESliceH env top P (BitVec.ofNat 64 ws.length) ws m) {j : Nat} (hj : 64 * j < ws.length) :
    ESliceH env top (P + BitVec.ofNat 64 (1024 * j)) (BitVec.ofNat 64 (chunk ws j).length) (chunk ws j) m := by
  obtain ⟨-, he, hw⟩ := h
  rcases hw with hw | ⟨ha, hw, ho⟩
  · subst hw; simp at hj
  simp only [GenF.Layouts.E.byteSize] at hw ho
  have hcl := chunk_length ws j
  obtain ⟨hw', e⟩ := win_sub (o := 1024 * j) (w := 16 * (chunk ws j).length) hw (by rw [hcl]; omega)
  exact ⟨by simp, chunk_at he j, .inr ⟨by rw [e]; omega, hw', by simp only [GenF.Layouts.E.byteSize]; rw [e]; omega⟩⟩

/-- The running sum's low word, after its two stores. -/
theorem acc_lo {top : Word} (ht : 160 ≤ top.toNat) (M : MachineState) (v1 v2 : Word) :
    ((M.setMem (top + 18446744073709551496#64) v1).setMem (top + 18446744073709551504#64) v2).getMem
      (top + 18446744073709551496#64) = v1 := by
  have e1 := toNat_neg (t := top) (c := 18446744073709551496#64) (k := 120) rfl (by omega)
  have e2 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  rw [MachineState.getMem_setMem_ne (fun h => by rw [h, e2] at e1; omega), MachineState.getMem_setMem_eq]

/-- The running sum's high word, after its two stores. -/
theorem acc_hi {top : Word} (M : MachineState) (v1 v2 : Word) :
    ((M.setMem (top + 18446744073709551496#64) v1).setMem (top + 18446744073709551504#64) v2).getMem
      (top + 18446744073709551504#64) = v2 := MachineState.getMem_setMem_eq

/-- `x + -1` as a count. -/
theorem ofNat_pred {k : Nat} (h : 0 < k) :
    BitVec.ofNat 64 k + 18446744073709551615#64 = BitVec.ofNat 64 (k - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [BitVec.ofNat_add, BitVec.add_assoc, show 1#64 + 18446744073709551615#64 = 0#64 from rfl, BitVec.add_zero,
    Nat.add_sub_cancel]

theorem Acc.step {ws zs ls : List E} {j : Nat} {a : Model.Limbs} (hA : Acc ws zs ls j a)
    (hj : j < (pairs ws ls).length) {d : E} (hd : Model.dotRust zs (chunk ws j) = some d) {j' : Nat}
    (hj' : j' = j + 1) {x y : Word}
    (he : Model.eAdd a (Model.limbs (ls[j]'(by rw [pairs_length] at hj; omega) * d)) = (x, y)) :
    Acc ws zs ls j' (x, y) := by
  subst hj'; rw [← he]; exact hA.succ hj hd

/-- **The last pair**: the sum's value. -/
theorem post_of {ws zs ls : List E} {j : Nat} {a : Model.Limbs} (hA : Acc ws zs ls j a)
    (hj : j + 1 = (pairs ws ls).length) {d : E} (hd : Model.dotRust zs (chunk ws j) = some d) {x y : Word}
    (he : Model.eAdd a (Model.limbs (ls[j]'(by rw [pairs_length] at hj; omega) * d)) = (x, y)) :
    ∃ v, Model.atLocalRust ws zs ls = some v ∧ x = (Model.limbs v).1 ∧ y = (Model.limbs v).2 := by
  obtain ⟨v, hv, e⟩ := atLocal_some (Acc.step hA (by omega) hd hj.symm he)
  exact ⟨v, hv, by rw [← e], by rw [← e]⟩

end Rv64mc.ProofF.Keccak.SumLocal
