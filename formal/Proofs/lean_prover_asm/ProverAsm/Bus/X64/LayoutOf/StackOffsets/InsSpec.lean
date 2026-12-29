module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.InsJ

/-!
# `insertion_sort_shift_left`'s contract

`insertion_spec`: the ingested code placed on the host meets `InsertionSpec` with `48` bytes of
stack or more (its five pushes and a call's return address). The cuts as a table (`node`, `fact`),
each step strictly decreasing `μ`: the outer step left (ghost 19, `v + 8 i`), then the cut's phase,
the inner loop's distance (ghost 26, `-8 (i - p)`) within it.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure04

set_option Elab.async false

@[expose] public section

/-- The cuts after the entry. -/
def node : Nat → Cut2
  | 0 => h | 1 => h2 | 2 => c | 3 => Ins.i | 4 => Ins.k | 5 => j | _ => t

/-- The inner loop's distance. -/
def dist (g : Nat → BitVec 64) : Nat := (0#64 - g 26).toNat

/-- The phase within an outer step. -/
def phase : Nat → (Nat → BitVec 64) → Nat
  | 0, _ => 2 ^ 67 + 3 | 1, _ => 2 ^ 67 + 2 | 2, _ => 2 ^ 67 + 1
  | 3, g => 4 * (2 ^ 64 - dist g) + 3 | 4, g => 4 * (2 ^ 64 - dist g) + 2
  | 5, g => 4 * (2 ^ 64 - dist g) + 1 | _, _ => 0

/-- The measure: the outer step left, then the phase. -/
def μ (j : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat :=
  2 ^ 70 * (2 ^ 64 - (g 19).toNat) + phase j g

theorem phase_lt (j : Nat) (g : Nat → BitVec 64) : phase j g < 2 ^ 70 := by
  unfold phase
  split <;> omega

/-- A step within the outer step. -/
theorem μ_same {j j' : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData} (h : g' 19 = g 19)
    (hp : phase j' g' < phase j g) : μ j' g' d' < μ j g d := by
  unfold μ; rw [h]; omega

/-- A step to the next outer step. -/
theorem μ_next {j j' : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h : (g 19).toNat < (g' 19).toNat) : μ j' g' d' < μ j g d := by
  have h1 := phase_lt j' g'
  have h2 := (g' 19).isLt
  unfold μ
  have : 2 ^ 70 * (2 ^ 64 - (g' 19).toNat) + 2 ^ 70 ≤ 2 ^ 70 * (2 ^ 64 - (g 19).toNat) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {sizes xs : List Nat}
  {sp : BitVec 64} {m0 : MachineData}

/-- The cuts' facts. -/
def fact [Kraken.Labels] (rt : Runtime) (σ : RtState) (sizes xs : List Nat) (sp : BitVec 64) (m0 : MachineData) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PH rt σ sizes xs m0 | 1 => PH2 rt σ sizes xs m0 | 2 => PC rt σ sizes xs sp m0
  | 3 => PI rt σ sizes xs m0 | 4 => PK rt σ sizes xs m0 | 5 => PJ rt σ sizes xs sp m0
  | _ => PT rt σ sizes xs m0

/-- **Each cut's step.** -/
theorem cut_step {Stp : MachineState → Prop} (hp : Placed code k) (hpre : Pre rt S σ sizes xs sp m0) (hS : 48 ≤ S)
    (n : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 48 (Out S m0) (fun _ => Hs m0 xs.length g) (node n) (fact rt σ sizes xs sp m0 n) g st) :
    Eventually (step1 Host.exe) (fun st' => Done Stp rt S σ sizes xs m0 st' ∨ ∃ n' g',
      At2 k m0 48 (Out S m0) (fun _ => Hs m0 xs.length g') (node n') (fact rt σ sizes xs sp m0 n') g' st' ∧
        μ n' g' st'.data < μ n g st.data) st := by
  match n, hA with
  | 0, hA =>
    exact Eventually.mono (h_step hp hpre hS hA) fun st' h =>
      h.imp id fun ⟨g', h, h19⟩ => ⟨1, g', h, μ_same h19 (by simp [phase])⟩
  | 1, hA =>
    exact Eventually.mono (h2_step hp hpre hS hA) fun st' h =>
      h.imp id fun ⟨g', h, h19⟩ => ⟨2, g', h, μ_same h19 (by simp [phase])⟩
  | 2, hA =>
    exact Eventually.mono (c_step hp hpre hS hA) fun st' h => by
      rcases h with h | ⟨g', h, hl⟩ | ⟨g', h, h19⟩
      · exact .inl h
      · exact .inr ⟨0, g', h, μ_next hl⟩
      · exact .inr ⟨3, g', h, μ_same h19 (by simp only [phase]; omega)⟩
  | 3, hA =>
    exact Eventually.mono (i_step hp hpre hS hA) fun st' h => by
      rcases h with ⟨g', h, h19⟩ | ⟨g', h, h19, h26⟩
      · exact .inr ⟨6, g', h, μ_same h19 (by simp only [phase]; omega)⟩
      · exact .inr ⟨4, g', h, μ_same h19 (by simp only [phase, dist, h26]; omega)⟩
  | 4, hA =>
    exact Eventually.mono (k_step hp hpre hS hA) fun st' h =>
      h.imp id fun ⟨g', h, h19, h26⟩ => ⟨5, g', h, μ_same h19 (by simp only [phase, dist, h26]; omega)⟩
  | 5, hA =>
    exact Eventually.mono (j_step hp hpre hS hA) fun st' h => by
      rcases h with ⟨g', h, h19, hd⟩ | ⟨g', h, h19⟩
      · have := (0#64 - g 26).isLt
        exact .inr ⟨3, g', h, μ_same h19 (by simp only [phase, dist]; omega)⟩
      · exact .inr ⟨6, g', h, μ_same h19 (by simp only [phase]; omega)⟩
  | n + 6, hA =>
    exact Eventually.mono (t_step hp hpre hS hA) fun st' h =>
      h.imp id fun ⟨g', h, hl⟩ => ⟨0, g', h, μ_next hl⟩

/-- **`insertion_sort_shift_left` has no stop**, with `48` bytes of stack or more: its indexes are in range. -/
theorem insertion_to {Stp : MachineState → Prop} (hp : Placed code k) (hS : 48 ≤ S) : InsertionS Stp rt S := by
  intro σ sizes xs sp m0 hpre
  have hl : Kraken.label! insertionLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hpre hS) fun st ⟨g, hA⟩ => ?_
  exact Cfg.spec2 node (fun _ => Hs m0 xs.length) (fact rt σ sizes xs sp m0) μ
    (fun n g st hA => cut_step hp hpre hS n g st hA) (j := 0) hA

/-- **`insertion_sort_shift_left` meets its contract**, with `48` bytes of stack or more. -/
theorem insertion_spec (hp : Placed code k) (hS : 48 ≤ S) : InsertionSpec rt S := insertion_to hp hS

end

end

/-- info: 'ProverAsm.Bus.X64.LayoutOf.StackOffsets.Ins.insertion_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms insertion_spec

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Ins
