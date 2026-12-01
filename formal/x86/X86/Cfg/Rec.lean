module

public import X86.Spec.Kit

/-!
# Recursion: a function's contract at its own recursive call

`Spec.rec`: a contract follows by strong induction on a measure `μ` of the entry state, each step proving it for the
states of measure `n` from the same contract at the states of smaller measure. `Spec.rec_placed` states that
hypothesis at the function's label, the form `call_leaf` takes, so a recursive call is a call leaf like any other:
its precondition `P m ∧ μ m < n`.
-/

namespace X86

public section

variable [XHostV]

/-- **Recursion**: from the contract at every measure `n`, given it below `n`. -/
theorem Spec.rec {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (μ : MachineData → Nat)
    (h : ∀ n, Spec entry (fun m => P m ∧ μ m < n) Q → Spec entry (fun m => P m ∧ μ m = n) Q) :
    Spec entry P Q := by
  have key : ∀ n, Spec entry (fun m => P m ∧ μ m < n) Q := by
    intro n
    induction n with
    | zero => intro m hm; exact absurd hm.2 (Nat.not_lt_zero _)
    | succ n ih =>
      intro m ⟨hP, hlt⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hl | he
      · exact ih m ⟨hP, hl⟩
      · exact h n ih m ⟨hP, he⟩
  intro m hP
  exact key (μ m + 1) m ⟨hP, Nat.lt_succ_self _⟩

/-- **Recursion at the label**: a function placed at `k`, entered at its first label `l`, has its contract if each
measure's case holds given the contract at `l` below it, the hypothesis a recursive call's `call_leaf` takes. -/
theorem Spec.rec_placed {F : List Directive} {k : Nat} {l : Label} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (hp : Placed F k) (he : F[0]? = some (.label l))
    (μ : MachineData → Nat)
    (h : ∀ n, Spec (Labels.label l) (fun m => P m ∧ μ m < n) Q → Spec (Host.addrOf k) (fun m => P m ∧ μ m = n) Q) :
    Spec (Host.addrOf k) P Q :=
  Spec.rec μ fun n ih => h n (Spec.at_entry hp he ih)

/-- Weakening a contract's precondition. -/
theorem Spec.pre {entry : Int64} {P P' : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : Spec entry P Q) (hP : ∀ m, P' m → P m) : Spec entry P' Q :=
  fun m hm => h m (hP m hm)

/-- Weakening a contract's postcondition. -/
theorem Spec.post {entry : Int64} {P : MachineData → Prop} {Q Q' : MachineData → MachineData → Prop}
    (h : Spec entry P Q) (hQ : ∀ m m', P m → Q m m' → Q' m m') : Spec entry P Q' :=
  fun m hm => Eventually.mono (h m hm) fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, hQ _ _ hm h3⟩

end

end X86
