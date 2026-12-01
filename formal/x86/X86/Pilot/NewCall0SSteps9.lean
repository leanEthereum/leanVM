module

public import X86.Pilot.NewCall0SLemmas
public import X86.Pilot.NewCall0SKit
public import X86.Pilot.NewCall0XSteps2
import all X86.Pilot.NewCall0W5
public meta import X86.Code.F.New_call_8b9d0ddb
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanSPHINCS slot's error

`s1233`: with no hints' block (capacity zero) the error's store; else `free` of the block, to 1237. `s1237`: the
error's store.
-/

namespace X86.Pilot.NewCall0SSteps9

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Code.F.New_call_8b9d0ddb X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0XSteps2 X86.Pilot.NewCall0W5

@[expose] public section

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- A block fresh since the head misses the frame's words. -/
theorem fresh_sbO [XHostV] (hpre : Pre m) {st : MachineState} (h : SB m i d0 st) {p q : BitVec 64} {n : Nat}
    (hn : 0 < n) (hp : NoWrap p n) (hf : ∀ j < n, d0.get? (p + BitVec.ofNat 64 j) = none) (hq : InRange p n q) :
    ∀ o ∈ xbO, q.toNat < (R m).toNat + o ∨ (R m).toNat + o + 8 ≤ q.toNat := fun o ho => by
  obtain ⟨g0, -, g2, g3, g4, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hlt : o + 8 ≤ 3392 := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
  obtain ⟨hM, hN⟩ := part_ok (NewCall0SKit.z_d0 hpre h) hpre.kNw (Kept.refl _) (b := R m + BitVec.ofNat 64 o)
    (n := 8)
    (by rw [r_off hpre (by omega)]; omega) (by rw [r_off hpre (by omega)]; omega)
  have hA := apart_fresh hn (by decide) hp hf hM
  have hp' := hp
  unfold NoWrap at hp'
  rw [inRange_iff hp'] at hq
  unfold Apart at hA
  rw [r_off hpre (by omega)] at hA
  omega

variable [XHostV]

end

end X86.Pilot.NewCall0SSteps9
