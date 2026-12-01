module

public import X86.Auto.ViewSpec

/-!
# The callee-saved registers at a leaf

`At2H.savedOf`: a leaf whose walk keeps the six callee-saved registers as the entry's variables (one decision over
the walk's state) holds the entry's values in them: a tail jump's or a return's `Saved` part.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg

@[expose] public section

variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState} {d : MachineData}

/-- **The callee-saved registers at a leaf are the entry's**, from one decision over the walk's state. -/
theorem At2H.savedOf (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S d)
    (h : [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun r => S.reg r == some (.var r.idx)) = true) :
    ∀ r, calleeSaved r = true → reg d r = reg m0 r := fun r hr => by
  have : S.reg r = some (.var r.idx) := by
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h
    cases r <;> simp [calleeSaved] at hr <;> simp only [h]
  exact At2H.regKept hA hm this

end

end X86.Auto.V
