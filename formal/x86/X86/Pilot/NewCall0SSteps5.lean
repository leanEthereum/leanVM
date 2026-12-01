module

public import X86.Pilot.NewCall0SKit3
import all X86.Pilot.NewCall0W3
public meta import X86.Code.F.New_call_8b9d0ddb
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): `Enc`'s `update`s of `PK.seed`, the address and the message

`s831`: `PK.seed` (the tuple) absorbed by the hasher at 1216; `s835`: the address at 208; `s843`: the message at 784
absorbed by the clone at 2240. Each by `upd_call` from its walk to the call, the cut by `xe_next`.
-/

namespace X86.Pilot.NewCall0SSteps5

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_8b9d0ddb X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit3 X86.Pilot.HasherModel
  X86.Pilot.NewCall0SBytes X86.Pilot.NewCall0W3

@[expose] public section

theorem adrs_split (l a b c d e : Nat) : be32 l ++ (adrs l a b c d e).drop 4 = adrs l a b c d e := by
  simp [adrs, be32]

variable [AllocModel] [XHostV] {m : MachineData}

omit [AllocModel] [XHostV] in
/-- A walk writing its return slot and a callee writing from `SP m + o` (`o ≥ 1216`) or under the frame keep the
frame below 1216. -/
theorem lo_call {o c e : Nat} (ho : 1216 ≤ o) {q : BitVec 64}
    (h : WY m [(0, 8, 16)] q ∨ ((R m).toNat + 16 + o ≤ q.toNat ∧ q.toNat < (R m).toNat + 16 + o + c ∨
      (R m).toNat - e ≤ q.toNat ∧ q.toNat < (R m).toNat + 8)) : Lo m q := by
  unfold Lo
  rcases h with ⟨r, hr, h1, h2⟩ | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    dsimp only at h1 h2
    omega
  · omega

omit [XHostV] in
/-- A walk writing its return slot writes `StkY`. -/
theorem stk_ret (hpre : Pre m) {q : BitVec 64} (h : WY m [(0, 8, 16)] q) : StkY m q := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨r, hr, h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  dsimp only at h1 h2
  refine ⟨by omega, by omega, by omega, fun o ho => ?_⟩
  have : 832 ≤ o := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
  omega

end

end X86.Pilot.NewCall0SSteps5
