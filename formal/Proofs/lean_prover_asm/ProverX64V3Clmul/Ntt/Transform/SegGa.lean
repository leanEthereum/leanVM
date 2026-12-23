module

public import ProverX64V3Clmul.Ntt.Transform.Cuts

/-!
# `transform`'s gathered pass's dispatch: the facts besides the kit's

The segment `c602` to `c457` (`Segments.gathered`) runs the kit on the gathered site. What it takes
from `transform`'s side: `208(%rsp)` 16-aligned at a pass's head (`c461`'s bound, the job's
environment the dispatch stores there with `vmovdqa` at 564), which holds for every cut whose frame
base (ghost `17`) is `8` modulo `16`, as the entry's RSP less `624` is.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The entry's RSP `8` modulo `16` (the call's alignment) gives the frame's base `8` modulo `16`. -/
theorem fbase_mod {x : BitVec 64} (h : x.toNat % 16 = 8) :
    (x - BitVec.ofNat 64 fsz).toNat % 16 = 8 := by
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64), Nat.add_mod,
    show (2 ^ 64 - (BitVec.ofNat 64 fsz).toNat) % 16 = 0 by decide, h]

variable [Host]

/-- **`c461`'s bound**: `208(%rsp)`, region `0`'s offset `216`, 16-aligned, for a frame base `8`
modulo `16`. -/
theorem c461_bounds {k : Nat} {g : Nat → BitVec 64} {d : MachineData} (h : (g 17).toNat % 16 = 8) :
    ∀ q ∈ c461.bounds, (q.1.eval (c461.envAt k g d)).toNat < q.2 := by
  intro q hq
  rw [show c461.bounds = [alignFactAt 0 216 16] from rfl, List.mem_singleton] at hq
  subst hq
  have hb : (c461.envAt k g d).base 0 = g 17 :=
    Env.base_eq (show (c461.toCut.regions g)[0]? = some (g 17, 632) by rw [Cut.regions_get]; rfl)
  show (BinOp.apply .and .W64 ((c461.envAt k g d).base 0 + BitVec.ofInt 64 216)
    (BitVec.ofNat 64 15)).toNat < 1
  have h15 : ∀ x : BitVec 64, (BinOp.apply .and .W64 x (BitVec.ofNat 64 15)).toNat = x.toNat % 16 := by
    intro x
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4
  rw [h15, hb, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64), Nat.add_mod, h]
  decide

end

end ProverX64V3Clmul.Ntt.Transform
