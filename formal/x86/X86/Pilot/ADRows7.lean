module

public import X86.Pilot.ADRows6
import all X86.Pilot.ADRw
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: to the division (360 to 377)

The walk `v360`: the slice's bounds check and the empty `low_eq` refuted; RAX and R12 `13 P 1024`, the closure's
`width` and `low_eq` slice stored: `B377`.
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADHigh X86.Pilot.ADLR X86.Pilot.ADWt X86.Pilot.SampleVecModel
open X86.Pilot.ADRw X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

/-- `eq_table_serial`'s table has `2^k` entries. -/
theorem eqT_len (g : V) (r : List V) : (eqT g r).length = 2 ^ r.length := by
  unfold eqT
  suffices h : ∀ t : List V, (r.foldl (fun t rk => t.map (fun l => l ^^^ mulF128 g l rk) ++
      t.map (fun l => mulF128 g l rk)) t).length = t.length * 2 ^ r.length by
    rw [h]; simp
  induction r with
  | nil => intro t; simp
  | cons a r ih =>
    intro t
    rw [List.foldl_cons, ih]
    simp only [List.length_append, List.length_map, List.length_cons]
    rw [Nat.add_mul, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [AllocModel] in
/-- The low `eq` table has 1024 entries. -/
theorem le_len {n : Nat} {d : DataMem} (h : vecV d (fa m 208) = eqT gS (rlo gS (inOf m) n 10).2.1) :
    lenAt d (fa m 208) = 1024 := by
  rw [← vecV_len, h, eqT_len, (rlo_len gS (inOf m) n).2]

end

end

end X86.Pilot.ADRows
