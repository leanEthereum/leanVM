module

public import ProverAsm.Bus.X64.Sort.InsUU.Insert
public import ProverAsm.Heavy

/-!
# `insertion_sort_shift_left<(usize, usize)>`'s contract

`insertion_uu_spec`: the ingested code placed on the host meets `InsertionUUSpec`, with any stack (it pushes nothing).
The cuts as a table (`node`, `fact`), each step strictly decreasing `μ`: the outer step left (ghost 20, `v + 16 i`),
then the cut's phase, the inner loop's position (ghost 24, `16 p`) within it.
-/

namespace ProverAsm.Bus.X64.Sort.InsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverX64V3Clmul.Std.UsizeUsizeLt4

set_option Elab.async false

@[expose] public section

/-- The cuts after the entry. -/
def node : Nat → Cut2
  | 0 => h | 1 => InsUU.i | 2 => InsUU.k | _ => t

/-- The phase within an outer step: the inner loop's copy and compare at `2 v + 3` and `2 v + 2` for the position `v`,
which only decreases. -/
def phase : Nat → (Nat → BitVec 64) → Nat
  | 0, _ => 2 ^ 66 | 1, g => 2 * (g 24).toNat + 3 | 2, g => 2 * (g 24).toNat + 2 | _, _ => 0

/-- The measure: the outer step left, then the phase. -/
def μ (n : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat :=
  2 ^ 70 * (2 ^ 64 - (g 20).toNat) + phase n g

theorem phase_lt (n : Nat) (g : Nat → BitVec 64) : phase n g < 2 ^ 70 := by
  have := (g 24).isLt
  unfold phase
  split <;> omega

/-- A step within the outer step. -/
theorem μ_same {n n' : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData} (h : g' 20 = g 20)
    (hp : phase n' g' < phase n g) : μ n' g' d' < μ n g d := by
  unfold μ; rw [h]; omega

/-- A step to the next outer step. -/
theorem μ_next {n n' : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h : (g 20).toNat < (g' 20).toNat) : μ n' g' d' < μ n g d := by
  have h1 := phase_lt n' g'
  have h2 := (g' 20).isLt
  unfold μ
  have : 2 ^ 70 * (2 ^ 64 - (g' 20).toNat) + 2 ^ 70 ≤ 2 ^ 70 * (2 ^ 64 - (g 20).toNat) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List (Nat × Nat)} {m0 : MachineData}

/-- The cuts' facts. -/
def fact [Kraken.Labels] (rt : Runtime) (σ : RtState) (xs : List (Nat × Nat)) (m0 : MachineData) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PH rt σ xs m0 | 1 => PI rt σ xs m0 | 2 => PK rt σ xs m0 | _ => PT rt σ xs m0

/-- **Each cut's step.** -/
theorem cut_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (n : Nat) (g : Nat → BitVec 64)
    (st : MachineState)
    (hA : At2 k m0 0 (Out S m0) (Hs m0 xs.length) (node n) (fact rt σ xs m0 n) g st) :
    Eventually (step1 Host.exe) (fun st' => DoneU rt S σ xs m0 st' ∨ ∃ n' g',
      At2 k m0 0 (Out S m0) (Hs m0 xs.length) (node n') (fact rt σ xs m0 n') g' st' ∧
        μ n' g' st'.data < μ n g st.data) st := by
  match n, hA with
  | 0, hA =>
    exact Eventually.mono (h_step hp hpre hA) fun st' h => by
      rcases h with h | ⟨g', h, hl⟩ | ⟨g', h, h20⟩
      · exact .inl h
      · exact .inr ⟨0, g', h, μ_next hl⟩
      · have := (g' 24).isLt
        exact .inr ⟨1, g', h, μ_same h20 (by simp only [phase]; omega)⟩
  | 1, hA =>
    exact Eventually.mono (i_step hp hpre hA) fun st' h => by
      rcases h with ⟨g', h, h20⟩ | ⟨g', h, h20, h24⟩
      · exact .inr ⟨3, g', h, μ_same h20 (by simp only [phase]; omega)⟩
      · exact .inr ⟨2, g', h, μ_same h20 (by simp only [phase, h24]; omega)⟩
  | 2, hA =>
    exact Eventually.mono (k_step hp hpre hA) fun st' h => by
      rcases h with ⟨g', h, h20, h24⟩ | ⟨g', h, h20⟩
      · exact .inr ⟨1, g', h, μ_same h20 (by simp only [phase]; omega)⟩
      · exact .inr ⟨3, g', h, μ_same h20 (by simp only [phase]; omega)⟩
  | n + 3, hA =>
    exact Eventually.mono (t_step hp hpre hA) fun st' h =>
      h.imp id fun ⟨g', h, hl⟩ => ⟨0, g', h, μ_next hl⟩

/-- **`insertion_sort_shift_left<(usize, usize)>` meets its contract**, with any stack. -/
theorem insertion_uu_spec (hp : Placed code k) : InsertionUUSpec rt S := by
  intro σ xs m0 hpre
  have hl : Kraken.label! insertionUULabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hpre) fun st ⟨g, hA⟩ => ?_
  exact Cfg.spec2 node (fun _ => Hs m0 xs.length) (fact rt σ xs m0) μ
    (fun n g st hA => cut_step hp hpre n g st hA) (j := 0) hA

end

end

#guard_axioms insertion_uu_spec

end ProverAsm.Bus.X64.Sort.InsUU
