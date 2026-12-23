module

public import ProverAsm.Bus.X64.Sort.InsBlocks.Insert
public import ProverAsm.Heavy

/-!
# `insertion_sort_shift_left<&LeafBlock>`'s contract

`insertion_blocks_spec`: the ingested code placed on the host meets `InsertionBlocksSpec`, with any stack (it pushes
nothing). The cuts as a table (`node`, `fact`), each step strictly decreasing `μ`: the outer step left (ghost 19,
`v + 8 i`), then the cut's phase, the inner loop's position (ghost 26, `8 p`) within it.
-/

namespace ProverAsm.Bus.X64.Sort.InsBlocks

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure03

set_option Elab.async false

@[expose] public section

/-- The cuts after the entry. -/
def node : Nat → Cut2
  | 0 => h | 1 => c | 2 => InsBlocks.i | 3 => InsBlocks.k | 4 => j | _ => t

/-- The phase within an outer step: the inner loop's store, read and compare at `4 v + 1`, `4 v`, `4 v + 2` for the
position `v`, which only decreases. -/
def phase : Nat → (Nat → BitVec 64) → Nat
  | 0, _ => 2 ^ 67 + 2 | 1, _ => 2 ^ 67 + 1
  | 2, g => 4 * (g 26).toNat + 1 | 3, g => 4 * (g 26).toNat | 4, g => 4 * (g 26).toNat + 2 | _, _ => 0

/-- The measure: the outer step left, then the phase. -/
def μ (n : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat :=
  2 ^ 70 * (2 ^ 64 - (g 19).toNat) + phase n g

theorem phase_lt (n : Nat) (g : Nat → BitVec 64) : phase n g < 2 ^ 70 := by
  have := (g 26).isLt
  unfold phase
  split <;> omega

/-- A step within the outer step. -/
theorem μ_same {n n' : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData} (h : g' 19 = g 19)
    (hp : phase n' g' < phase n g) : μ n' g' d' < μ n g d := by
  unfold μ; rw [h]; omega

/-- A step to the next outer step. -/
theorem μ_next {n n' : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h : (g 19).toNat < (g' 19).toNat) : μ n' g' d' < μ n g d := by
  have h1 := phase_lt n' g'
  have h2 := (g' 19).isLt
  unfold μ
  have : 2 ^ 70 * (2 ^ 64 - (g' 19).toNat) + 2 ^ 70 ≤ 2 ^ 70 * (2 ^ 64 - (g 19).toNat) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {ps : List Nat} {key : Nat → Nat}
  {m0 : MachineData}

/-- The cuts' facts. -/
def fact [Kraken.Labels] (rt : Runtime) (σ : RtState) (ps : List Nat) (key : Nat → Nat) (m0 : MachineData) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PH rt σ ps key m0 | 1 => PC rt σ ps key m0 | 2 => PI rt σ ps key m0 | 3 => PK rt σ ps key m0
  | 4 => PJ rt σ ps key m0 | _ => PT rt σ ps key m0

/-- **Each cut's step.** -/
theorem cut_step (hp : Placed code k) (hpre : Pre rt S σ ps key m0) (n : Nat) (g : Nat → BitVec 64)
    (st : MachineState)
    (hA : At2 k m0 0 (Out S m0) (Hs m0 ps.length) (node n) (fact rt σ ps key m0 n) g st) :
    Eventually (step1 Host.exe) (fun st' => DoneB rt S σ ps key m0 st' ∨ ∃ n' g',
      At2 k m0 0 (Out S m0) (Hs m0 ps.length) (node n') (fact rt σ ps key m0 n') g' st' ∧
        μ n' g' st'.data < μ n g st.data) st := by
  match n, hA with
  | 0, hA =>
    exact Eventually.mono (h_step hp hpre hA) fun st' ⟨g', h, h19⟩ =>
      .inr ⟨1, g', h, μ_same h19 (by simp only [phase]; omega)⟩
  | 1, hA =>
    exact Eventually.mono (c_step hp hpre hA) fun st' h => by
      rcases h with h | ⟨g', h, hl⟩ | ⟨g', h, h19, -⟩
      · exact .inl h
      · exact .inr ⟨0, g', h, μ_next hl⟩
      · have := (g' 26).isLt
        exact .inr ⟨2, g', h, μ_same h19 (by simp only [phase]; omega)⟩
  | 2, hA =>
    exact Eventually.mono (i_step hp hpre hA) fun st' h => by
      rcases h with ⟨g', h, h19⟩ | ⟨g', h, h19, h26⟩
      · exact .inr ⟨5, g', h, μ_same h19 (by simp only [phase]; omega)⟩
      · exact .inr ⟨3, g', h, μ_same h19 (by simp only [phase, h26]; omega)⟩
  | 3, hA =>
    exact Eventually.mono (k_step hp hpre hA) fun st' ⟨g', h, h19, h26⟩ =>
      .inr ⟨4, g', h, μ_same h19 (by simp only [phase]; omega)⟩
  | 4, hA =>
    exact Eventually.mono (j_step hp hpre hA) fun st' h => by
      rcases h with ⟨g', h, h19, h26⟩ | ⟨g', h, h19⟩
      · exact .inr ⟨2, g', h, μ_same h19 (by simp only [phase, h26]; omega)⟩
      · exact .inr ⟨5, g', h, μ_same h19 (by simp only [phase]; omega)⟩
  | n + 5, hA =>
    exact Eventually.mono (t_step hp hpre hA) fun st' h =>
      h.imp id fun ⟨g', h, hl⟩ => ⟨0, g', h, μ_next hl⟩

/-- **`insertion_sort_shift_left<&LeafBlock>` meets its contract**, with any stack. -/
theorem insertion_blocks_spec (hp : Placed code k) : InsertionBlocksSpec rt S := by
  intro σ ps key m0 hpre
  have hl : Kraken.label! insertionBlocksLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hpre) fun st ⟨g, hA⟩ => ?_
  exact Cfg.spec2 node (fun _ => Hs m0 ps.length) (fact rt σ ps key m0) μ
    (fun n g st hA => cut_step hp hpre n g st hA) (j := 0) hA

end

end

#guard_axioms insertion_blocks_spec

end ProverAsm.Bus.X64.Sort.InsBlocks
