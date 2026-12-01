module

public import X86.Pilot.ADRows4
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: the table freed (356 to 360)

The walk `w356` (the table's capacity is not zero) and `free` of the table: `B360`.
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADHigh X86.Pilot.ADLR X86.Pilot.ADWt X86.Pilot.SampleVecModel
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

/-- The headers after the low `eq` copy. -/
def hs6 (m : MachineData) : List (BitVec 64) := hs3 m ++ [fa m 128] ++ [fa m 208]

theorem hs6_hdr {m : MachineData} : ∀ v ∈ hs6 m, v = sv m ∨ ∃ o, v = fa m o ∧ 40 ≤ o ∧ o + 24 ≤ 1000 :=
  fun v hv => by
  simp only [hs6, hs3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨232, rfl, by decide, by decide⟩
  · exact .inr ⟨56, rfl, by decide, by decide⟩
  · exact .inr ⟨104, rfl, by decide, by decide⟩
  · exact .inr ⟨128, rfl, by decide, by decide⟩
  · exact .inr ⟨208, rfl, by decide, by decide⟩

theorem hs6_cases {m : MachineData} : ∀ v ∈ hs6 m, v = sv m ∨ v = fa m 232 ∨ v = fa m 56 ∨ v = fa m 104 ∨
    v = fa m 128 ∨ v = fa m 208 := fun v hv => by
  simp only [hs6, hs3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  exact hv

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **The table freed** (360). -/
structure B360 (k K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 360)
  rc : RC K m n st
  hp : Heap K m st.data.dmem (hs6 m) []
  le : vecV st.data.dmem (fa m 208) = eqT gS (rlo gS (inOf m) n 10).2.1
  rw : vecV st.data.dmem (fa m 128) = List.replicate (nW m / 2 ^ 10) 0
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (nW m / 2 ^ 14)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (nW m)
  r13 : st.data.regs.get64 .r13 = fa m 104
  r14 : st.data.regs.get64 .r14 = fa m 256

end

end

end X86.Pilot.ADRows
