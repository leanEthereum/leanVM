/-
  Rv64mc.Proof.Layout.FormRegT

  A `Form` held in registers. Some `Form::sum`s keep the running sum's header words (capacity, pointer, length) in
  registers between the `add`s, storing them to a frame slot only as `add`'s `self`. `FormR env m c q l` is what
  `FormReprT.FormT` asks of a header holding `c`, `q`, `l`, without the header: a buffer of `c` 40-byte terms at `q`
  (`BufT`, fewer than `2^63` bytes), `l ≤ c`, and `l` terms (`TermsT`). A `Form` gives it of its header's words
  (`of_formT`); a header in a window, 8-byte aligned, holding them is a `Form` (`to_formT`); a memory agreeing on the
  terms' block keeps it (`keep`), and its terms lie below `NEXT` (`foot`). `Form::zero()`'s words `(0, 8, 0)` are one
  (`zeroR`). `FreshR c q lo hi` is `MemoryIfT.Fresh40` of the words: no capacity, or the whole block in `[lo, hi)`;
  it survives a larger `hi` (`FreshR.mono`).

  ## Main definitions

  * `FormR`, `FreshR`

  ## Main results

  * `FormR.of_formT`, `FormR.to_formT`, `FormR.keep`, `FormR.foot`, `zeroR`, `FreshR.of_fresh40`, `FreshR.to_fresh40`,
    `FreshR.mono`
-/

import Rv64mc.Proof.Layout.MemoryIfT

namespace Rv64mc.Proof.Layout.FormRegT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (FormT TermsT)
open Rv64mc.Proof.Layout.MemoryIfT (Fresh40)

variable {env : Env}

/-- **The `Form` whose header would hold `c`, `q`, `l`**: a buffer of `c` 40-byte terms at `q`, `l ≤ c`, `l` terms. -/
def FormR (env : Env) (m : MachineState) (c q l : Word) : Prop :=
  BufT env m c q 40 ∧ c.toNat * 40 < 2 ^ 63 ∧ l.toNat ≤ c.toNat ∧ TermsT env m q l.toNat

/-- **The block of the `Form` with capacity `c` at `q`** is empty or lies in `[lo, hi)`. -/
def FreshR (c q : Word) (lo hi : Nat) : Prop := c.toNat = 0 ∨ (lo ≤ q.toNat ∧ q.toNat + 40 * c.toNat ≤ hi)

/-- **A `Form`'s header words.** -/
theorem FormR.of_formT {m : MachineState} {a : Word} (h : FormT env m a) :
    FormR env m (vecCap m a) (vecPtr m a) (vecLen m a) := by
  obtain ⟨⟨-, ⟨-, -, h3, h4⟩, h5⟩, hT⟩ := h
  rw [rvCapAt_eq, rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at h3
  rw [rvCapAt_eq, ← vecCap_eq] at h4
  exact ⟨h3, h4, h5, hT⟩

/-- **A header holding the words** is a `Form`. -/
theorem FormR.to_formT {m : MachineState} {a c q l : Word} (h : FormR env m c q l) (hw : InWin env a 24)
    (hal : a.toNat % 8 = 0) (h0 : m.getMem a = c) (h8 : m.getMem (a + 8#64) = q) (h16 : m.getMem (a + 16#64) = l) :
    FormT env m a := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ec : vecCap m a = c := by rw [vecCap_eq, h0]
  have ep : vecPtr m a = q := by rw [vecPtr_eq, h8]
  have el : vecLen m a = l := by rw [vecLen_eq, h16]
  refine ⟨⟨hw, ⟨Runtime.MemsetT.InWin.sub hw (Nat.le_refl _) (by simp only [Layouts.RawVecInner.byteSize]; omega),
    hal, ?_, ?_⟩, by rw [ec, el]; exact h3⟩, by rw [ep, el]; exact h4⟩
  · rw [rvCapAt_eq, rvPtrAt_eq, h0, h8]; exact h1
  · rw [rvCapAt_eq, h0]; exact h2

/-- **Kept** by a memory agreeing on the terms' block, `NEXT` no lower. -/
theorem FormR.keep {m m' : MachineState} {c q l : Word} (h : FormR env m c q l)
    (hn : (env.next m).toNat ≤ (env.next m').toNat)
    (hk : ∀ b : Word, q.toNat ≤ b.toNat → b.toNat < q.toNat + 40 * l.toNat → m'.getMem b = m.getMem b) :
    FormR env m' c q l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.mono hn, h2, h3, fun t ht => ?_⟩
  have hT := h4 t ht
  have hnx := FormReprT.vecT_lt hT
  have hlt : q.toNat + 40 * l.toNat < 2 ^ 64 := by
    rcases h1 with h0 | ⟨-, h5, -⟩
    · omega
    · unfold Env.Live at h5; have := (env.next m).isLt; omega
  have et : (q + BitVec.ofNat 64 (40 * t)).toNat = q.toNat + 40 * t := toNat_add_ofNat (by omega)
  refine FormReprT.vecT_keep hT hn fun b h1 h2 => hk b (by omega) ?_
  rw [et] at h2
  have : 40 * t + 40 ≤ 40 * l.toNat := by omega
  omega

/-- The terms' block lies below `NEXT`. -/
theorem FormR.foot {m : MachineState} {c q l : Word} (h : FormR env m c q l) :
    l.toNat = 0 ∨ (0x10000000 ≤ q.toNat ∧ q.toNat + 40 * l.toNat ≤ (env.next m).toNat ∧ q.toNat % 8 = 0) := by
  obtain ⟨h1, -, h3, -⟩ := h
  rcases h1 with h0 | ⟨u1, u2, u3⟩
  · exact .inl (by omega)
  · unfold Env.Live at u2
    exact .inr ⟨u1, by have : 40 * l.toNat ≤ 40 * c.toNat := Nat.mul_le_mul_left _ h3; omega, u3⟩

theorem FreshR.of_fresh40 {m : MachineState} {a : Word} {lo hi : Nat} (h : Fresh40 m a lo hi) :
    FreshR (vecCap m a) (vecPtr m a) lo hi := h

theorem FreshR.to_fresh40 {m : MachineState} {a c q : Word} {lo hi : Nat} (h : FreshR c q lo hi)
    (h0 : m.getMem a = c) (h8 : m.getMem (a + 8#64) = q) : Fresh40 m a lo hi := by
  unfold Fresh40; rw [vecCap_eq, vecPtr_eq, h0, h8]; exact h

/-- A block fresh in `[lo, hi)` is fresh in `[lo, hi')` for `hi ≤ hi'`. -/
theorem FreshR.mono {c q : Word} {lo hi hi' : Nat} (h : FreshR c q lo hi) (hh : hi ≤ hi') : FreshR c q lo hi' := by
  unfold FreshR at h ⊢; omega

/-- `FormR` of `Form::zero()`'s words. -/
theorem zeroR {m : MachineState} : FormR env m 0#64 8#64 0#64 :=
  ⟨.inl rfl, by decide, Nat.le_refl _, fun t ht => by simp at ht⟩

end Rv64mc.Proof.Layout.FormRegT
