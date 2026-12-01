module

public import X86.Pilot.ADLR6
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s low rounds: the loop's foot (333 to 326) and `lowRoundOk` from the rows' step

`RowsOk`: from the tenth round's return (333) through the rows and the weights' vector to the weights' loop (472).
-/

namespace X86.Pilot.ADLR

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADGrind X86.Pilot.ADLow X86.Pilot.ADHigh
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- `RdL` through a walk that writes no memory. -/
theorem RdL.keep (hpre : Pre K Kc m) {n j : Nat} {st : MachineState} (h : RdL K m n j st) {d' : MachineData}
    {pc : Int64} (hd : d'.dmem = st.data.dmem) (hdf : d'.df = st.data.df) (hsp : rspOf d' = G m) :
    RdL K m n j ⟨d', pc⟩ := by
  refine ⟨body_lo hpre h.bd (X := fun _ => False) (fun q _ => by rw [hd]) (fun _ h => h.elim)
    (by rw [hd]; exact Kept.refl _) hdf hsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [hd]
  · exact h.ws
  · exact h.fs
  · exact h.hp
  · exact h.ms
  · exact h.cs
  · exact h.us
  · exact h.lw

end

variable (k K Kc D : Nat)

/-- **The rows** (333 after the tenth round, to 472 or 514): the per-slot check, the rows' vector (`from_elem`), the
low challenges' `eq` table (`eq_table_serial`, `from_iter`, `free`), the dot products (`__rust_alloc`, `dispatch`), the
copy into the rows, `free`, the weights' vector (`from_elem`). -/
def RowsOk [XHostV] [AllocModel] : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc m → ∀ n st,
  A333 k K m n 9 st → Eventually stepX (fun st' => C5 k K m n 0 st' ∨ (nc m = 0 ∧ C6 k K m n 0 st')) st

variable {k K Kc D}

end

end X86.Pilot.ADLR
