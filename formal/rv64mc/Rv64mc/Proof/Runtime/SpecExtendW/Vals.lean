/-
  Rv64mc.Proof.Runtime.SpecExtendW.Vals

  The values `Vec<E>::spec_extend` from a slice carries, and the steps of its proof that move them. `Vals`: the
  vector's elements `old` (as many as its length) in its buffer, the source's `xs` (`[a1, a2)` of `16 |xs|` bytes),
  unless empty 8-byte aligned, a caller's object (`Env.Owned`) and apart from the header. `ValQ`: the buffer after the
  call holds `old ++ xs`.

  The source must be aligned: `memcpy` copies bytes, which `MachineState.getByte` reads from the aligned doubleword
  around them, while `EListAt` reads words at their own keys, so an unaligned source's words are not what is copied.

  ## Main definitions

  * `Vals`, `ValQ`, `ValsS`, `ValQS`

  ## Main results

  * `EBufW`-style steps: `append`, `elist_saved`, `buf_reserve`, `copy_vals`
-/

import Rv64mc.Proof.Runtime.SpecExtendT
import Rv64mc.Proof.Runtime.EBufW

namespace Rv64mc.Proof.Runtime.SpecExtendW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.SpecExtendT (HdrApart saved saved_get)

/-- The values `spec_extend` reads: the vector's elements `old`, as many as its length; the source's `xs`, filling
    `[a1, a2)`, unless empty 8-byte aligned, a caller's object and apart from the header. -/
def Vals (env : Env) (old xs : List (Word × Word)) (regs : Reg → Word) (m : MachineState) : Prop :=
  EListAt m (vecPtr m (regs .x10)) old ∧ (vecLen m (regs .x10)).toNat = old.length ∧
    EListAt m (regs .x11) xs ∧ (regs .x12).toNat - (regs .x11).toNat = 16 * xs.length ∧
    (xs = [] ∨ ((regs .x11).toNat % 8 = 0 ∧ env.Owned m (regs .x2) (regs .x11) (16 * xs.length) ∧
      ((regs .x11).toNat + 16 * xs.length ≤ (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ (regs .x11).toNat)))

/-- The value `spec_extend` leaves: the buffer holding `old ++ xs`. -/
def ValQ (old xs : List (Word × Word)) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) : Prop :=
  EListAt m' (vecPtr m' (regs .x10)) (old ++ xs)

/-- `Vals`, sealed for the executor. -/
@[irreducible] def ValsS (env : Env) (old xs : List (Word × Word)) (regs : Reg → Word) (m : MachineState) : Prop :=
  Vals env old xs regs m

/-- `ValQ`, sealed for the executor. -/
@[irreducible] def ValQS (old xs : List (Word × Word)) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  ValQ old xs regs m r' m'

theorem valsS {env : Env} {old xs : List (Word × Word)} {regs : Reg → Word} {m : MachineState} :
    ValsS env old xs regs m ↔ Vals env old xs regs m := by unfold ValsS; rfl

theorem valQS {old xs : List (Word × Word)} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} : ValQS old xs regs m r' m' ↔ ValQ old xs regs m r' m' := by unfold ValQS; rfl

/-- **Two buffers end to end** are one. -/
theorem append {m : MachineState} {a b : Word} {xs ys : List (Word × Word)} (hx : EListAt m a xs)
    (hy : EListAt m b ys) (hb : b.toNat = a.toNat + 16 * xs.length) : EListAt m a (xs ++ ys) := by
  have h1 := hy.1
  simp only [Layouts.E.byteSize] at h1
  refine ⟨by simp only [List.length_append, Layouts.E.byteSize]; omega, fun k hk => ?_⟩
  simp only [List.length_append] at hk
  by_cases hkx : k < xs.length
  · rw [List.getElem_append_left hkx]; exact hx.2 k hkx
  · rw [List.getElem_append_right (by omega)]
    have hk' : k - xs.length < ys.length := by omega
    have e : a + BitVec.ofNat 64 (Layouts.E.byteSize * k) = b + BitVec.ofNat 64 (Layouts.E.byteSize *
        (k - xs.length)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [Layouts.E.byteSize]
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega), hb]
      have : 16 * k = 16 * xs.length + 16 * (k - xs.length) := by omega
      omega
    rw [e]; exact hy.2 _ hk'

/-- A buffer below the heap's end or at or above `top` is kept by the prologue's stores. -/
theorem elist_saved {env : Env} {m : MachineState} {top ret q : Word} {regs : Reg → Word}
    {es : List (Word × Word)} (hlim : env.stackLimit.toNat + 48 ≤ top.toNat) (h : EListAt m q es)
    (hq : es.length = 0 ∨ q.toNat + 16 * es.length ≤ env.heapEnd.toNat ∨ top.toNat ≤ q.toNat) :
    EListAt (saved m top ret regs) q es :=
  h.keep fun b hb => saved_get (by omega) (by
    have := env.layout; unfold InRange at hb; simp only [Layouts.E.byteSize] at hb; omega)

/-- **The buffer after `reserve`**, kept in place or grown into a fresh block that holds the old capacity's bytes:
    it still holds `old`. -/
theorem buf_reserve {env : Env} {top : Word} {out : Word → Prop} {m0 M m1 : MachineState} {P0 P1 C0 : Word}
    {old : List (Word × Word)} (hE : EListAt M P0 old) (hl : old.length ≤ C0.toNat)
    (hb : BufT env m0 C0 P0 16) (hN : (env.next m0).toNat ≤ (env.next M).toNat)
    (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hcase : (P1 = P0 ∧ env.Frame top out M m1 ∧ ∀ b, InRange P0 (C0.toNat * 16) b → ¬ out b) ∨
      (P1.toNat % 8 = 0 ∧ P1.toNat + C0.toNat * 16 < 2 ^ 64 ∧
        ∀ k, k < C0.toNat * 16 → m1.getByte (P1 + BitVec.ofNat 64 k) = M.getByte (P0 + BitVec.ofNat 64 k))) :
    EListAt m1 P1 old := by
  rcases hb with h0 | ⟨-, hlv, hal⟩
  · rw [List.eq_nil_of_length_eq_zero (by omega : old.length = 0)]
    exact EBufW.nil (BitVec.isLt _)
  · unfold Env.Live at hlv
    replace hlv : P0.toNat + C0.toNat * 16 ≤ (env.next M).toNat := by omega
    rcases hcase with ⟨rfl, hf, hout⟩ | ⟨hal1, hn1, hc⟩
    · refine EBufW.frame hE hf hnx hlim ⟨.inl (by simp only [Layouts.E.byteSize]; omega), by
        simp only [Layouts.E.byteSize]; have := env.layout; omega⟩ fun b hb => hout b ?_
      unfold InRange at hb ⊢; simp only [Layouts.E.byteSize] at hb; omega
    · exact EBufW.of_copy hE hal1 hal (by omega) fun k hk => hc k (by omega)

/-- **The copy's result**: the old elements below the destination kept, the source's bytes copied to it, aligned
    both. -/
theorem copy_vals {m1 m2 : MachineState} {P D S : Word} {old xs : List (Word × Word)} (hE : EListAt m1 P old)
    (hX : EListAt m1 S xs) (hD : D.toNat = P.toNat + 16 * old.length) (hP : P.toNat % 8 = 0)
    (hS : S.toNat % 8 = 0) (hDn : D.toNat + 16 * xs.length < 2 ^ 64)
    (hc : ∀ k, k < 16 * xs.length → m2.getByte (D + BitVec.ofNat 64 k) = m1.getByte (S + BitVec.ofNat 64 k))
    (hkeep : ∀ b : Word, P.toNat ≤ b.toNat → b.toNat < D.toNat → m2.getMem b = m1.getMem b) :
    EListAt m2 P (old ++ xs) := by
  have hE2 : EListAt m2 P old := hE.keep fun b hb => by
    unfold InRange at hb; simp only [Layouts.E.byteSize] at hb; exact hkeep b (by omega) (by omega)
  exact append hE2 (EBufW.of_copy hX (by omega) hS hDn hc) hD

/-- **The length's store** into the header keeps the buffer, apart from it. -/
theorem val_store {m : MachineState} {A P C v : Word} {es : List (Word × Word)} (hE : EListAt m P es)
    (hl : es.length ≤ C.toNat) (hA : A.toNat + 24 < 2 ^ 64)
    (hap : C.toNat = 0 ∨ A.toNat + 24 ≤ P.toNat ∨ P.toNat + C.toNat * 16 ≤ A.toNat) :
    EListAt (m.setMem (A + 16#64) v) P es :=
  hE.keep (Keeps.setMem fun h => by
    unfold InRange at h; simp only [Layouts.E.byteSize] at h; rw [toNat_add_ofNat (by omega)] at h; omega)

end Rv64mc.Proof.Runtime.SpecExtendW

namespace Rv64mc.Proof.Runtime.SpecExtendW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (BufT)
open Rv64mc.Proof.Runtime.SpecExtendT (saved saved_next)

/-- **Nothing to copy**: `reserve` keeps the buffer in place and outside its `out` (the header), the length's store
    keeps it. -/
theorem val_empty {env : Env} {m m1 : MachineState} {top ret A P0 C0 v : Word} {regs : Reg → Word}
    {out1 : Word → Prop} {old : List (Word × Word)} (hlim : env.stackLimit.toNat + 48 ≤ top.toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hA24 : A.toNat + 24 < 2 ^ 64) (hE0 : EListAt m P0 old)
    (hlc : old.length ≤ C0.toNat) (hb0 : BufT env m C0 P0 16)
    (hap : C0.toNat = 0 ∨ A.toNat + 24 ≤ P0.toNat ∨ P0.toNat + C0.toNat * 16 ≤ A.toNat)
    (hf1 : env.Frame (top + 18446744073709551568#64) out1 (saved m top ret regs) m1)
    (hgo : ∀ b, out1 b → InRange A 24 b) : EListAt (m1.setMem (A + 16#64) v) P0 old := by
  have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := CloneT.toNat_add_neg rfl (by omega)
  have hq : old.length = 0 ∨ P0.toNat + 16 * old.length ≤ env.heapEnd.toNat ∨ top.toNat ≤ P0.toNat := by
    rcases hb0 with h | ⟨-, h, -⟩
    · exact .inl (by omega)
    · unfold Env.Live at h; exact .inr (.inl (by omega))
  refine val_store (C := C0) (buf_reserve (elist_saved hlim hE0 hq) hlc hb0 (by rw [saved_next (by omega)])
    (by rw [e48]; omega) (by rw [saved_next (by omega)]; exact hnx) (.inl ⟨rfl, hf1, fun b hb hg => ?_⟩)) hlc hA24 hap
  have := hgo b hg
  unfold InRange at this hb
  omega

/-- **The copy**: `reserve` keeps the buffer or grows it by the old capacity's bytes, `memcpy` copies the source's
    bytes past the length and keeps the rest of the heap below `NEXT` outside its doublewords, the length's store
    keeps the buffer. -/
theorem val_copy {env : Env} {m m1 m2 : MachineState} {top ret A S P0 C0 P1 C1 L1 D v : Word}
    {regs : Reg → Word} {out1 out2 : Word → Prop} {old xs : List (Word × Word)} {N : Nat}
    (hlim : env.stackLimit.toNat + 48 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hHE : env.heapEnd.toNat ≤ 0x78000000) (hA24 : A.toNat + 24 < 2 ^ 64)
    (hE0 : EListAt m P0 old) (hlc : old.length ≤ C0.toNat) (hb0 : BufT env m C0 P0 16)
    (hC0 : C0.toNat * 16 < 2 ^ 63)
    (hap : C0.toNat = 0 ∨ A.toNat + 24 ≤ P0.toNat ∨ P0.toNat + C0.toNat * 16 ≤ A.toNat)
    (hX0 : EListAt m S xs) (hSal : S.toNat % 8 = 0)
    (hSown : (S.toNat + 16 * xs.length ≤ (env.next m).toNat ∨ top.toNat ≤ S.toNat) ∧
      S.toNat + 16 * xs.length < 2 ^ 64)
    (hSap : S.toNat + 16 * xs.length ≤ A.toNat ∨ A.toNat + 24 ≤ S.toNat)
    (hf1 : env.Frame (top + 18446744073709551568#64) out1 (saved m top ret regs) m1)
    (hgo : ∀ b, out1 b → InRange A 24 b)
    (hcase : P1 = P0 ∨ ∀ k, k < C0.toNat * 16 →
      m1.getByte (P1 + BitVec.ofNat 64 k) = (saved m top ret regs).getByte (P0 + BitVec.ofNat 64 k))
    (hal1 : P1.toNat % 8 = 0) (key3 : P1.toNat + C1.toNat * 16 ≤ (env.next m1).toNat)
    (hN : N = 16 * xs.length) (hD : D.toNat = P1.toNat + 16 * L1.toNat) (hlen : L1.toNat = old.length)
    (hc : ∀ k, k < N → m2.getByte (D + BitVec.ofNat 64 k) = m1.getByte (S + BitVec.ofNat 64 k))
    (hkeep : ∀ a : Word, a.toNat < (env.next m1).toNat ∨ (top + 18446744073709551568#64).toNat ≤ a.toNat →
      ¬ out2 a → m2.getMem a = m1.getMem a)
    (hout2 : ∀ b, out2 b → P1.toNat + 16 * L1.toNat ≤ b.toNat)
    (hroom : P1.toNat + 16 * L1.toNat + N ≤ P1.toNat + C1.toNat * 16)
    (hap1 : A.toNat + 24 ≤ P1.toNat ∨ P1.toNat + C1.toNat * 16 ≤ A.toNat) :
    EListAt (m2.setMem (A + 16#64) v) P1 (old ++ xs) := by
  have hlay := env.layout
  have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := CloneT.toNat_add_neg rfl (by omega)
  have hn1 := hf1.2.1
  have hsn := saved_next (env := env) (m := m) (ret := ret) (regs := regs) (by omega : env.stackLimit.toNat + 48 ≤ _)
  have hq : old.length = 0 ∨ P0.toNat + 16 * old.length ≤ env.heapEnd.toNat ∨ top.toNat ≤ P0.toNat := by
    rcases hb0 with h | ⟨-, h, -⟩
    · exact .inl (by omega)
    · unfold Env.Live at h; exact .inr (.inl (by omega))
  have hE1 : EListAt m1 P1 old := by
    refine buf_reserve (out := out1) (elist_saved hlim hE0 hq) hlc hb0 (by rw [hsn]) (by rw [e48]; omega)
      (by rw [hsn]; exact hnx) ?_
    rcases hcase with rfl | hc1
    · refine .inl ⟨rfl, hf1, fun b hb hg => ?_⟩
      have := hgo b hg
      unfold InRange at this hb
      omega
    · exact .inr ⟨hal1, by omega, hc1⟩
  have hX1 : EListAt m1 S xs := by
    refine EBufW.frame (elist_saved hlim hX0 (by omega)) hf1 (by rw [hsn]; exact hnx) (by rw [e48]; omega)
      ⟨by rw [hsn, e48]; simp only [Layouts.E.byteSize]; omega, by simp only [Layouts.E.byteSize]; omega⟩
      fun b hb hg => ?_
    have := hgo b hg
    unfold InRange at this hb
    simp only [Layouts.E.byteSize] at hb
    omega
  refine val_store (C := C1) (copy_vals hE1 hX1 (by rw [hD, hlen]) hal1 hSal (by omega)
    (fun k hk => hc k (by omega)) fun b hb1 hb2 => hkeep b (.inl (by omega)) fun ho => ?_) ?_ hA24 (.inr hap1)
  · have := hout2 b ho; omega
  · simp only [List.length_append]
    have : 16 * old.length + 16 * xs.length ≤ C1.toNat * 16 := by omega
    omega

end Rv64mc.Proof.Runtime.SpecExtendW
