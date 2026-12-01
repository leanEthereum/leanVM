module

public import X86.Pilot.ADWt2
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s weights: to `eq_table_serial` and back (472 to 485)
-/

namespace X86.Pilot.ADWt

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.SampleVecModel X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

theorem elV_drop (d : DataMem) (p : BitVec 64) (n k : Nat) :
    (elV d p n).drop k = elV d (p + BitVec.ofNat 64 (16 * k)) (n - k) := by
  apply List.ext_getElem
  · simp [elV]
  · intro t h1 h2
    simp only [elV, List.getElem_drop, List.getElem_map, List.getElem_range]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
theorem hs5_hdr : ∀ v ∈ hs5 m, v = sv m ∨ ∃ o, v = fa m o ∧ o + 24 ≤ 256 := by
  intro v hv
  simp only [hs5, hs3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨232, rfl, by decide⟩
  · exact .inr ⟨56, rfl, by decide⟩
  · exact .inr ⟨104, rfl, by decide⟩
  · exact .inr ⟨128, rfl, by decide⟩
  · exact .inr ⟨208, rfl, by decide⟩
  · exact .inr ⟨80, rfl, by decide⟩

omit [XHostV] [AllocModel] in
/-- `ws5` reads the headers below frame offset 256. -/
theorem ws5_eq {d d' : DataMem} (h : ∀ o, o + 8 ≤ 256 → word d' (fa m o) = word d (fa m o)) :
    ws5 m d' = ws5 m d := by
  unfold ws5 ptrAt lenAt
  simp only [fa_off]
  rw [h 88 (by decide), h 96 (by decide), h 112 (by decide), h 144 (by decide), h 216 (by decide)]

end

end

end X86.Pilot.ADWt
