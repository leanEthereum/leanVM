module

public import X86.Pilot.NewCall0XSteps1
import all X86.Pilot.NewCall0W4
public meta import X86.Code.F.New_call_8b9d0ddb
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's error, freeing the hints' block

`s1180`: with no block (capacity zero) the error's store; else `free` of the hints' block, to 1184.
-/

namespace X86.Pilot.NewCall0XSteps2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Code.F.New_call_8b9d0ddb X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0W4

@[expose] public section

variable [AllocModel]

/-- What `free(p)` of a block `n` leaves, null or not, as one frame. -/
theorem free_post {m1 m2 : MachineData} {n : Nat} (hl : live m1.dmem (reg m1 .rdi) = some n)
    (hQ : FreePost m1 m2) :
    SameOutside m1.dmem m2.dmem (fun q => InRange (reg m1 .rdi) n q ∨ InRange base size q ∨
      InRange (win m1) stack q) ∧ (∀ r, calleeSaved r = true → reg m2 r = reg m1 r) ∧
    (∀ q, ¬InRange (reg m1 .rdi) n q → (m1.dmem.get? q).isSome → (m2.dmem.get? q).isSome) ∧ m2.df = m1.df ∧
    ∀ q, q ≠ reg m1 .rdi → live m2.dmem q = live m1.dmem q := by
  by_cases h0 : reg m1 .rdi = 0
  · obtain ⟨hs, hf, hc, hk, hdf⟩ := hQ.1 h0
    exact ⟨hf.mono fun q hq => hq.elim (fun h => h.elim) .inr, hc, fun q _ => hk q (fun h => h), hdf,
      fun q _ => hs q⟩
  · obtain ⟨-, -, hlv, hf, hc, hk, hdf⟩ := hQ.2 n hl h0
    exact ⟨hf, hc, hk, hdf, hlv⟩

variable [XHostV]

end

end X86.Pilot.NewCall0XSteps2
