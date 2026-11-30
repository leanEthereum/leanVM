module

public import LeanVM.Ram.Compile

/-!
# What the simulation proves of a term, a list of terms, a body

The conclusions of the induction (`Ram/Simulate.lean`, `simulate_all`), the hypotheses of each
construct's lemma (`Ram/SimPrim.lean`, `Ram/SimData.lean`, `Ram/SimCall.lean`), so that those are
independent of the induction.

**The invariant.** A set `D` of frozen cells, which only grows and whose values never change
(`Extends`): the static cells with their values (`StaticOK`), no register, nothing at or above the
heap pointer, which stays within `[heapBase, Hmax]` (`Inv`). The current activation's frame is
allocated, its slots from the counter `next` on not yet written (`FrameInv`); the compile-time
environment's operands hold the run-time environment's values (`EnvOK`), each slot frozen with a
word representing its value (`ValRep`). Write-once memory makes a value's representation stable:
a word that represents a value keeps representing it.

* `SimTerm P a Hmax env t v c`: a run of `t` in `env` to `v` at price `c` is simulated by `t`'s
  code from any state where the invariants hold: the code ends past itself, `v` in its destination,
  at most `priceFactor a · c` spent with the consumer's reserve left, the heap grown by at most
  `(maxFrame + 2) · c`, new frozen cells only in its own slots, its destination and the new heap
  (`Footprint`); and, for a leaf (no code: its operand is the consumer's), its operand holds `v`
  wherever the environment's do, at a price of at least `1` (the reserve).
* `SimList`: the same for a list of terms, each value in its operand, a reserve each.
* `SimBody`: a call of function `f` on `vs`, from its entry (the caller's sequence done,
  `CallFrame`) to its return: the caller's frame pointer back, `v` in `rRes`, new frozen cells only
  from the callee's frame on.

`Hmax` bounds every address the run computes, so where `limbs Hmax ≤ a`, each `load`, `store` and
address addition costs at most `a`.
-/

namespace LeanVM.Ram

open LeanVM.Cost (MachineValue MachineProgram Term PrimitiveOperation)

open LeanVM.Machine (Instruction Program State Op limbs)

@[expose] public section

/-- What the induction gives for a term (the conclusion of `sim_term`): a leaf's operand, and the
run of its code. The environment's slots are below the counter, so their offsets index
the pool. -/
def SimTerm (P : MachineProgram) (a Hmax : ℕ) (env : List MachineValue) (t : Term)
    (v : MachineValue) (c : ℕ) : Prop :=
  (isLeaf t = true → 1 ≤ c ∧ ∀ ⦃ops : List Operand⦄ ⦃D : ℕ → Prop⦄ ⦃m : ℕ → ℕ⦄ ⦃fp : ℕ⦄,
    InProgram P t → StaticOK (layoutOf P) D m → EnvOK (layoutOf P) D m fp ops env →
    OpOK (layoutOf P) D m fp (leafOp (layoutOf P) ops t) v) ∧
  ∀ ⦃ops : List Operand⦄ ⦃next pc : ℕ⦄ ⦃dest : Dest⦄ ⦃s : State⦄ ⦃D : ℕ → Prop⦄ ⦃f fp : ℕ⦄,
    let L := layoutOf P
    let r := compileTerm L ops next pc dest t
    InProgram P t → CodeAt (compile P) pc r.1 → s.pc = pc → r.2 ≤ L.frameSize f →
    Inv L D s Hmax → FrameInv L D s f fp next → EnvOK L D s.m fp ops env →
    (∀ off, Operand.slot off ∈ ops → off < next) →
    DestFree D fp next dest → s.m rHP + (L.maxFrame + 2) * c ≤ Hmax →
    ∃ s' D', Steps (compile P) s s' ∧ s'.pc = pc + r.1.length ∧ Inv L D' s' Hmax ∧
      FrameInv L D' s' f fp r.2 ∧ Extends D D' s.m s'.m ∧
      Footprint D D' fp next r.2 dest (s.m rHP) ∧
      DestHolds L D' s'.m fp dest v ∧ s.m rHP ≤ s'.m rHP ∧
      s'.m rHP ≤ s.m rHP + (L.maxFrame + 2) * c ∧
      s'.cost + reserve a ≤ s.cost + priceFactor a * c ∧ s'.input = s.input ∧
      s'.output = s.output

/-- What the induction gives for a list of terms: each value in its operand, a reserve each. -/
def SimList (P : MachineProgram) (a Hmax : ℕ) (env : List MachineValue) (ts : List Term)
    (vs : List MachineValue) (c : ℕ) : Prop :=
  ∀ ⦃ops : List Operand⦄ ⦃next pc : ℕ⦄ ⦃s : State⦄ ⦃D : ℕ → Prop⦄ ⦃f fp : ℕ⦄,
    let L := layoutOf P
    let r := compileArgs L ops next pc ts
    (∀ t ∈ ts, InProgram P t) → CodeAt (compile P) pc r.1 → s.pc = pc → r.2.2 ≤ L.frameSize f →
    Inv L D s Hmax → FrameInv L D s f fp next → EnvOK L D s.m fp ops env →
    (∀ off, Operand.slot off ∈ ops → off < next) → s.m rHP + (L.maxFrame + 2) * c ≤ Hmax →
    ∃ s' D', Steps (compile P) s s' ∧ s'.pc = pc + r.1.length ∧ Inv L D' s' Hmax ∧
      FrameInv L D' s' f fp r.2.2 ∧ Extends D D' s.m s'.m ∧
      Footprint D D' fp next r.2.2 .res (s.m rHP) ∧ EnvOK L D' s'.m fp r.2.1 vs ∧
      r.2.1.length = vs.length ∧ (∀ off, Operand.slot off ∈ r.2.1 → off < r.2.2) ∧
      s.m rHP ≤ s'.m rHP ∧ s'.m rHP ≤ s.m rHP + (L.maxFrame + 2) * c ∧
      s'.cost + reserve a * vs.length ≤ s.cost + priceFactor a * c ∧ s'.input = s.input ∧
      s'.output = s.output

/-- What the induction gives for a call of function `f` on `vs`, from its entry (the caller's
sequence done, `CallFrame`) to its return: the caller's frame pointer back, the value in `rRes`.
The frame is allocated here, so the heap's bound is for `c + 1`; the prologue and the epilogue
are the caller's to pay (`bodyOverhead`), the body's reserve left to it. -/
def SimBody (P : MachineProgram) (a Hmax : ℕ) (f : ℕ) (vs : List MachineValue) (v : MachineValue)
    (c : ℕ) : Prop :=
  ∀ ⦃s : State⦄ ⦃D : ℕ → Prop⦄ ⦃callerFp ret : ℕ⦄,
    let L := layoutOf P
    s.pc = L.entry f → Inv L D s Hmax → CallFrame L D s f vs callerFp ret →
    s.m rHP + (L.maxFrame + 2) * (c + 1) ≤ Hmax →
    ∃ s' D', Steps (compile P) s s' ∧ s'.pc = ret ∧ s'.m rFP = callerFp ∧ Inv L D' s' Hmax ∧
      Extends D D' s.m s'.m ∧ (∀ x, D' x → ¬ D x → s.m rFP ≤ x) ∧
      ValRep L D' s'.m (s'.m rRes) v ∧ s.m rHP ≤ s'.m rHP ∧
      s'.m rHP ≤ s.m rHP + (L.maxFrame + 2) * (c + 1) ∧
      s'.cost + reserve a ≤ s.cost + priceFactor a * c + bodyOverhead a ∧ s'.input = s.input ∧
      s'.output = s.output

end

end LeanVM.Ram
