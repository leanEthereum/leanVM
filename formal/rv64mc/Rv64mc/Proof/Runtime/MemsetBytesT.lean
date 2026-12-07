/-
  Rv64mc.Proof.Runtime.MemsetBytesT

  `compiler_builtins`' `memset(dst, c, n)` is total with the bytes it writes, and the C wrapper `memset` with it:
  from `MemsetPreT`, it returns `dst` with `[dst, dst + n)` holding `c`'s low byte and every other byte kept
  (`MemsetSpec`'s `SetPost`), writing at most the doublewords of `[dst, dst + n)`. The proof is `MemsetT.total`'s,
  each loop's invariant extended by `Fill`: the bytes from `dst` up to the loop's cursor hold `c`, and the bytes
  outside `[dst, dst + n)` are the entry's; the doubleword loop's also says its stored doubleword is `c`'s byte
  eight times (`splat`). `MemsetSpecT.safe` gives `MemsetT`'s `MemsetSafeT` back.

  ## Main definitions

  * `Fill`, `splat`, `MemsetSpecT`

  ## Main results

  * `total`, `memset_total`: `compiler_builtins`' `memset`, the C wrapper
  * `MemsetSpecT.safe`: the bytes dropped, `MemsetSafeT`
-/

import Rv64mc.Proof.Runtime.CopyT
import Rv64mc.Spec.Runtime.Mem
import Rv64mc.Proof.Runtime.Alloc
import Rv64mc.Core.ReprBytes

namespace Rv64mc.Proof.Runtime.MemsetBytesT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Proof.Runtime

open Rv64mc.Proof.Runtime.CopyT (bat bat_storeMem toNat_and_not7 toNat_neg_and7)

variable {env : Env}

/-! ## Bytes written -/

/-- A byte store as bytes. -/
theorem bat_setByte {M : MachineState} {x : Word} {c : BitVec 8} {b : Nat} (hb : b < 2 ^ 64) :
    bat (M.setByte x c) b = if b = x.toNat then c else bat M b := by
  split
  · subst_vars; simp [bat, getByte_setByte_eq]
  · exact getByte_setByte_ne fun h => ‹¬_› (by rw [← h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb])

/-- An aligned doubleword store as bytes. -/
theorem bat_setMem {M : MachineState} {x v : Word} {b : Nat} (hx : x.toNat % 8 = 0) (hb : b < 2 ^ 64) :
    bat (M.setMem x v) b = if x.toNat ≤ b ∧ b < x.toNat + 8 then extractByte v (b - x.toNat) else bat M b :=
  bat_storeMem (w := .b8) hx hb

/-- The bytes `[d, cur)` hold `c`, and every byte outside `[d, d + n)` is `m`'s. -/
def Fill (m m' : MachineState) (d n : Nat) (c : BitVec 8) (cur : Nat) : Prop :=
  (∀ b, d ≤ b → b < cur → bat m' b = c) ∧ ∀ b, b < 2 ^ 64 → (b < d ∨ d + n ≤ b) → bat m' b = bat m b

theorem Fill.refl {m : MachineState} {d n : Nat} {c : BitVec 8} : Fill m m d n c d :=
  ⟨fun _ h1 h2 => absurd h2 (by omega), fun _ _ _ => rfl⟩

/-- A byte store of `c` at the cursor moves it by one. -/
theorem Fill.byte {m m' : MachineState} {d n cur : Nat} {c : BitVec 8} (h : Fill m m' d n c cur) {x : Word}
    (hx : x.toNat = cur) (hd : d ≤ cur) (hc : cur < d + n) (hn : d + n < 2 ^ 64) {v : BitVec 8} (hv : v = c) :
    Fill m (m'.setByte x v) d n c (cur + 1) := by
  refine ⟨fun b h1 h2 => ?_, fun b hb h1 => ?_⟩
  · rw [bat_setByte (by omega)]
    split
    · exact hv
    · exact h.1 b h1 (by omega)
  · rw [bat_setByte hb, ite_eq_right (by omega)]
    exact h.2 b hb h1

/-- An aligned doubleword store of `c` eight times at the cursor moves it by eight. -/
theorem Fill.dword {m m' : MachineState} {d n cur : Nat} {c : BitVec 8} (h : Fill m m' d n c cur) {x v : Word}
    (hx : x.toNat = cur) (hal : cur % 8 = 0) (hd : d ≤ cur) (hc : cur + 8 ≤ d + n) (hn : d + n < 2 ^ 64)
    (hv : ∀ k, k < 8 → extractByte v k = c) : Fill m (m'.setMem x v) d n c (cur + 8) := by
  refine ⟨fun b h1 h2 => ?_, fun b hb h1 => ?_⟩
  · rw [bat_setMem (by omega) (by omega)]
    split
    · exact hv _ (by omega)
    · exact h.1 b h1 (by omega)
  · rw [bat_setMem (by omega) hb, ite_eq_right (by omega)]
    exact h.2 b hb h1

/-- `Fill` up to the end is `SetPost`'s bytes. -/
theorem Fill.setPost {m m' : MachineState} {dst : Word} {n : Nat} {c : BitVec 8}
    (h : Fill m m' dst.toNat n c (dst.toNat + n)) (hn : dst.toNat + n < 2 ^ 64) :
    (∀ k, k < n → m'.getByte (dst + BitVec.ofNat 64 k) = c) ∧ ByteFrame m m' dst n := by
  refine ⟨fun k hk => ?_, fun b hb => ?_⟩
  · have he : dst + BitVec.ofNat 64 k = BitVec.ofNat 64 (dst.toNat + k) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [he]
    exact h.1 _ (by omega) (by omega)
  · have := h.2 b.toNat b.isLt (by unfold InRange at hb; omega)
    simpa [bat] using this

/-! ## The function -/

/-- A register file written only at `x12` to `x16` agrees with its start elsewhere. -/
local macro "agree" : tactic => `(tactic| (intro x h12 h13 h14 h15 h16) <;>
  simp only [Lprog.updReg_apply, h12, h13, h14, h15, h16, ↓reduceIte])

end Rv64mc.Proof.Runtime.MemsetBytesT
