/-
  Rv64mc.Proof.Layout.FlushesDefaultT

  An empty `Flushes`. Every `flushes_*` builder starts by storing `Flushes::default()` in its frame: the six words
  `(0, 8, 0, 0, 8, 0)`, two empty vectors with dangling pointers. Such a header, in a window and aligned, is a
  `Flushes` of `Form`s whose footprint is empty (`default`), whatever its pointers hold; so a `Flushes` grown from it
  (`PairFootT.Grows`) has its whole footprint at or above `NEXT` at the start (`Grows.of_empty`), which is what
  `tables` needs of each builder's result.

  ## Main results

  * `default`, `Grows.of_empty`
-/

import Rv64mc.Proof.Layout.PairFootT

namespace Rv64mc.Proof.Layout.FlushesDefaultT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.PairFormT (lo hi FlushesFormT)
open Rv64mc.Proof.Layout.FlushesMoveT (FFoot)
open Rv64mc.Proof.Layout.PairFootT (Grows)

variable {env : Env}

/-- An empty vector: capacity and length `0`. -/
theorem vecT_empty {m : MachineState} {v : Word} (hw : InWin env v 24) (h8 : v.toNat % 8 = 0)
    (hc : m.getMem v = 0#64) (hl : m.getMem (v + 16#64) = 0#64) : VecT env m v 24 := by
  have hc0 : rvCapAt v = v := by simp [rvCapAt]
  refine ⟨hw, Runtime.VecReprT.RawVecT.of_empty (Runtime.MemsetT.InWin.sub hw (Nat.le_refl _)
    (by omega)) h8 (by rw [hc0]; exact hc), ?_⟩
  rw [vecLen_eq, hl]; exact Nat.zero_le _

/-- **`Flushes::default()`**: a header in a window and aligned whose two capacities and lengths are `0` is a
    `Flushes` of `Form`s with an empty footprint. -/
theorem default {m : MachineState} {a : Word} (hw : InWin env a 48) (h8 : a.toNat % 8 = 0)
    (h0 : m.getMem a = 0#64) (h16 : m.getMem (a + 16#64) = 0#64) (h24 : m.getMem (a + 24#64) = 0#64)
    (h40 : m.getMem (a + 40#64) = 0#64) : FlushesFormT env m a ∧ ∀ x, ¬ FFoot m a x := by
  have hlt : a.toNat + 48 < 2 ^ 64 := by rcases hw with h | h <;> omega
  have e24 : (a + 24#64).toNat = a.toNat + 24 := toNat_add_ofNat (by omega)
  have a16 : a + 24#64 + 16#64 = a + 40#64 := by rw [BitVec.add_assoc]; rfl
  have l1 : vecLen m a = 0#64 := by rw [vecLen_eq, h16]
  have l2 : vecLen m (a + 24#64) = 0#64 := by rw [vecLen_eq, a16, h40]
  have c1 : (hi m a) = lo m a := by simp [hi, lo, vecCap_eq, h0]
  have c2 : (hi m (a + 24#64)) = lo m (a + 24#64) := by simp [hi, lo, vecCap_eq, h24]
  refine ⟨⟨vecT_empty (Runtime.MemsetT.InWin.sub hw (Nat.le_refl _) (by omega)) h8 h0 h16,
    vecT_empty (Runtime.MemsetT.InWin.sub hw (by omega) (by omega)) (by omega) h24 (by rw [a16]; exact h40),
    .inl (by rw [h0]; rfl), fun i hi => ?_, fun i hi => ?_⟩, ?_⟩
  · rw [l1] at hi; exact absurd hi (by simp)
  · rw [l2] at hi; exact absurd hi (by simp)
  · rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨i, hi, -⟩ | ⟨i, hi, -⟩)
    · omega
    · omega
    · rw [l1] at hi; simp at hi
    · rw [l2] at hi; simp at hi

/-- **A `Flushes` grown from an empty one** has its whole footprint at or above `NEXT` at the start. -/
theorem Grows.of_empty {m m' : MachineState} {a : Word} (h0 : ∀ x, ¬ FFoot m a x) (hg : Grows env m m' a) :
    ∀ x, FFoot m' a x → (env.next m).toNat ≤ x.toNat := fun x hx =>
  (hg x hx).elim (fun h => absurd h (h0 x)) id

end Rv64mc.Proof.Layout.FlushesDefaultT
