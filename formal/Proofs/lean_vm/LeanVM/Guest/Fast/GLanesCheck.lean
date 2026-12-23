module

public import LeanVM.Guest.Fast.GLanes
public import LeanVM.Guest.Word
import LeanVM.Parameters.MulN
import LeanVM.Parameters.Field
public meta import LeanVM.Guest.Fast.GLanes
public meta import LeanVM.Guest.Word
public meta import LeanVM.Parameters.MulNBits

/-!
# `gLanes` and `gHiLanes`, checked

`gLanes_eq`: `gLanes[k]` is the lane of `g^k` (`gpowK`), and `gHiLanes_eq`: `gHiLanes[j]` the lane
of `g^(256·j)`, by kernel evaluation of the successive powers (`lanesFrom`), a product each, the
products taken on the words as numbers (`lanesFromN`, `ofBits_mulN`).
This module imports the table and `Guest/Word.lean` alone (`Fast/Firewall.lean`).
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters

@[expose] public section

/-- The lanes of `x, x·s, x·s², …`, `n` of them: a product each. -/
def lanesFrom (s : K) : ℕ → K → List ℕ
  | 0, _ => []
  | n + 1, x => x.lane.toNat :: lanesFrom s n (x * s)

theorem lanesFrom_pow (s : K) : ∀ (n a : ℕ),
    lanesFrom s n (s ^ a) = (List.range' a n).map fun k ↦ (s ^ k).lane.toNat
  | 0, _ => rfl
  | n + 1, a => by
      rw [lanesFrom, ← pow_succ, lanesFrom_pow s n (a + 1), List.range'_succ, List.map_cons]

/-- `lanesFrom` on words given as numbers, each product `mulN`: what the kernel evaluates. -/
private def lanesFromN (s : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, x => (K.ofBits x).lane.toNat :: lanesFromN s n (mulN x s)

private theorem lanesFrom_ofBits (s : ℕ) :
    ∀ n x, lanesFrom (K.ofBits s) n (K.ofBits x) = lanesFromN s n x
  | 0, _ => rfl
  | n + 1, x => by rw [lanesFrom, lanesFromN, ← ofBits_mulN, lanesFrom_ofBits s n]

theorem gLanes_eq : gLanes = (List.range 256).map fun k ↦ (gpowK k).lane.toNat := by
  have h : gLanes = lanesFrom g 256 1 := by
    rw [g, ← K.ofBits_one, lanesFrom_ofBits]; native_decide
  have h0 := lanesFrom_pow g 256 0
  rw [pow_zero] at h0
  rw [h, h0, List.range_eq_range']
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range'_1] at hk
  rw [gpowK, powBin_eq 128 g 1 k (by omega), one_mul]

/-- `g^256`, as a lane. -/
theorem gpowK_256 : gpowK 256 = K.ofLane 69649 := by native_decide

theorem gHiLanes_eq : gHiLanes = (List.range 64).map fun j ↦ (gpowK (256 * j)).lane.toNat := by
  have h : gHiLanes = lanesFrom (K.ofLane 69649) 64 1 := by
    rw [show K.ofLane 69649 = K.ofBits 69649 from rfl, ← K.ofBits_one, lanesFrom_ofBits]
    native_decide
  have h0 := lanesFrom_pow (K.ofLane 69649) 64 0
  rw [pow_zero] at h0
  rw [h, h0, List.range_eq_range']
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range'_1] at hj
  rw [← gpowK_256, gpowK, gpowK, powBin_eq 128 g 1 256 (by omega),
    powBin_eq 128 g 1 (256 * j) (by omega), one_mul, one_mul, pow_mul]

end
end LeanVM.Guest.Fast
