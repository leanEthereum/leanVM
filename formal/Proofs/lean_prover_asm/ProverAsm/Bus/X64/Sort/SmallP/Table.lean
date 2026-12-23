module

public import ProverAsm.Bus.X64.Sort.SmallP.Ins

/-!
# `small_sort_general<(usize, Placement)>`: the cuts as a table

The cuts after the entry (`node`), their facts (`fact`) and the measure each step decreases (`μ`): the stage
(`rank`: the presort, the left half's insertion, the right half's, the merge, its end), then within an insertion the
element `i` (ghost 22) and the hole's place `24 p` (ghost 25), within the merge the steps left (ghost 36). `Next`: where
a step from a cut ends.
-/

namespace ProverAsm.Bus.X64.Sort.SmallP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort

set_option Elab.async false

@[expose] public section

/-- The cuts after the entry. -/
def node : Nat → Cut2
  | 0 => s8 | 1 => q1 | 2 => q2 | 3 => s2 | 4 => la | 5 => lb | 6 => lz | 7 => ra | 8 => rb | 9 => rz | 10 => mg
  | _ => od

/-- The cuts' facts. -/
def fact [Kraken.Labels] (rt : Runtime) (σ : RtState) (xs : List T) (m0 : MachineData) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PS8 rt σ xs m0 | 1 => PQ1 rt σ xs m0 | 2 => PQ2 rt σ xs m0 | 3 => PS2 rt σ xs m0 | 4 => PLa rt σ xs m0
  | 5 => PLb rt σ xs m0 | 6 => PLz rt σ xs m0 | 7 => PRa rt σ xs m0 | 8 => PRb rt σ xs m0 | 9 => PRz rt σ xs m0
  | 10 => PMg rt σ xs m0 | _ => POd rt σ xs m0

/-- The stage. -/
def rank : Nat → Nat
  | 0 => 9 | 1 => 8 | 2 | 3 => 7 | 4 | 5 | 6 => 5 | 7 | 8 | 9 => 3 | 10 => 1 | _ => 0

/-- Within an insertion, the element and the phase: the head, the hole by its place, the hole at `0`; within the
merge, the steps left. -/
def inner (n : Nat) (g : Nat → BitVec 64) : Nat :=
  match n with
  | 4 | 7 => (64 - min 64 (g 22).toNat) * 2048 + 1000
  | 5 | 8 => (64 - min 64 (g 22).toNat) * 2048 + min 999 (g 25).toNat
  | 6 | 9 => (64 - min 64 (g 22).toNat) * 2048
  | 10 => min 1000 (g 36).toNat
  | _ => 0

/-- The measure. -/
def μ (n : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat := rank n * 2 ^ 20 + inner n g

theorem inner_lt (n : Nat) (g : Nat → BitVec 64) : inner n g < 2 ^ 20 := by
  unfold inner
  split <;> omega

/-- A step to a later stage. -/
theorem μ_rank {n n' : Nat} (h : rank n' < rank n) (g g' : Nat → BitVec 64) (d d' : MachineData) :
    μ n' g' d' < μ n g d := by
  have := inner_lt n' g'
  unfold μ
  have : rank n' * 2 ^ 20 + 2 ^ 20 ≤ rank n * 2 ^ 20 := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
  omega

/-- A step within a stage. -/
theorem μ_inner {n n' : Nat} (h : rank n' = rank n) {g g' : Nat → BitVec 64} (hi : inner n' g' < inner n g)
    (d d' : MachineData) : μ n' g' d' < μ n g d := by
  unfold μ; rw [h]; omega

section
variable [Host]

/-- Where a step from cut `n` ends: the return, or a cut of smaller measure. -/
def Next (k S : Nat) (rt : Runtime) (σ : RtState) (xs : List T) (m0 : MachineData) (n : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : MachineState → Prop := fun st' =>
  DoneP rt S σ xs m0 st' ∨ ∃ n' g', AtP k S xs m0 (node n') (fact rt σ xs m0 n') g' st' ∧ μ n' g' st'.data < μ n g d

variable {k S : Nat} {rt : Runtime} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- At cut `n'`, of smaller measure. -/
theorem Next.to {n : Nat} {g : Nat → BitVec 64} {d : MachineData} (n' : Nat) {g' : Nat → BitVec 64}
    {st' : MachineState} (h : AtP k S xs m0 (node n') (fact rt σ xs m0 n') g' st') (hμ : μ n' g' st'.data < μ n g d) :
    Next k S rt σ xs m0 n g d st' :=
  .inr ⟨n', g', h, hμ⟩

end

end

end ProverAsm.Bus.X64.Sort.SmallP
