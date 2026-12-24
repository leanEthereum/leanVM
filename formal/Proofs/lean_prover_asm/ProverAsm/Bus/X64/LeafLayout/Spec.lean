module

public import ProverAsm.Bus.X64.LeafLayout.Tail
public import ProverAsm.Heavy

/-!
# `leaf::layout`'s contract

`leafLayout_spec`: the ingested code placed on the host meets `LeafLayoutSpec`, given the contracts of `malloc`,
`free` and `stack_offsets` (`StackOffsetsSpec`, a hypothesis here; its proof is `stackOffsets_spec`) with `Sr` bytes
of stack, and `Sr + 80` bytes for `layout`. The cuts as a table (`node`, `fact`), each step strictly decreasing `μ`:
the cut's rank along the function, then a copy loop's progress (the blocks copied, ghost 24).
-/

namespace ProverAsm.Bus.X64.LeafLayout

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.LeafLayout ProverAsm.Model.Bus.Balance
open ProverAsm.Bus.X64.LayoutOf.StackOffsets (Out Hp StackOffsetsSpec)
open ProverX64V3Clmul.Bus.LeafLayout

set_option Elab.async false

@[expose] public section

/-- The cuts after the entry. -/
def node : Nat → Cut2
  | 0 => pm | 1 => v16 | 2 => v4 | 3 => v1 | 4 => so | _ => ret

/-- A cut's rank: each edge between two cuts of different ranks lowers it. -/
def rank : Nat → Nat
  | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | _ => 0

/-- A copy loop's progress: the blocks copied. -/
def prog : Nat → (Nat → BitVec 64) → Nat
  | 1, g => (g 24).toNat | 2, g => (g 24).toNat | 3, g => (g 24).toNat | _, _ => 0

/-- The measure: the rank, then the progress left. -/
def μ (j : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat := 2 ^ 65 * rank j + (2 ^ 64 - prog j g)

theorem prog_le (j : Nat) (g : Nat → BitVec 64) : prog j g ≤ 2 ^ 64 := by
  have h24 := (g 24).isLt
  unfold prog
  split <;> omega

/-- A step to a lower rank. -/
theorem μ_rank {j j' : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData} (h : rank j' < rank j) :
    μ j' g' d' < μ j g d := by
  have := prog_le j' g'
  unfold μ
  have : 2 ^ 65 * rank j' + 2 ^ 65 ≤ 2 ^ 65 * rank j := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
  omega

/-- A loop's step: the same cut, further. -/
theorem μ_prog {j : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData} (hp : prog j g < prog j g') :
    μ j g' d' < μ j g d := by
  have := prog_le j g'
  unfold μ
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {bs : List Block} {m0 : MachineData}

/-- The cuts' facts. -/
def fact [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (bs : List Block) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PPm rt σ0 m0 bs | 1 => PV16 rt σ0 m0 bs | 2 => PV4 rt σ0 m0 bs | 3 => PV1 rt σ0 m0 bs
  | 4 => PSo rt σ0 m0 bs | _ => PRt rt σ0 m0 bs

/-- **Each cut's step.** -/
theorem cut_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hso : StackOffsetsSpec rt Sr) (hSr : Sr + 80 ≤ S)
    (hpre : LeafLayoutPre rt S σ0 bs m0) (j : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) (node j) (fact rt σ0 m0 bs j) g st) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 bs m0 st' ∨ ∃ j' g',
      At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) (node j') (fact rt σ0 m0 bs j') g' st' ∧
        μ j' g' st'.data < μ j g st.data) st := by
  have hS : 80 ≤ S := by omega
  match j, hA with
  | 0, hA =>
    exact Eventually.mono (pm_step hp hpre hS hA) fun st' h => by
      rcases h with h | ⟨g', h⟩ | ⟨g', h⟩ | ⟨g', h⟩
      · exact .inl h
      · exact .inr ⟨1, g', h, μ_rank (by decide)⟩
      · exact .inr ⟨2, g', h, μ_rank (by decide)⟩
      · exact .inr ⟨3, g', h, μ_rank (by decide)⟩
  | 1, hA =>
    exact Eventually.mono (v16_step hp hpre hS hA) fun st' h => by
      rcases h with ⟨g', h, hl⟩ | ⟨g', h⟩ | ⟨g', h⟩
      · exact .inr ⟨1, g', h, μ_prog hl⟩
      · exact .inr ⟨2, g', h, μ_rank (by decide)⟩
      · exact .inr ⟨3, g', h, μ_rank (by decide)⟩
  | 2, hA =>
    exact Eventually.mono (v4_step hp hpre hS hA) fun st' h => by
      rcases h with ⟨g', h, hl⟩ | ⟨g', h⟩
      · exact .inr ⟨2, g', h, μ_prog hl⟩
      · exact .inr ⟨3, g', h, μ_rank (by decide)⟩
  | 3, hA =>
    exact Eventually.mono (v1_step hp hpre hS hA) fun st' h => by
      rcases h with ⟨g', h, hl⟩ | ⟨g', h⟩
      · exact .inr ⟨3, g', h, μ_prog hl⟩
      · exact .inr ⟨4, g', h, μ_rank (by decide)⟩
  | 4, hA =>
    exact Eventually.mono (so_step hp hso hSr hpre hA) fun st' h =>
      h.elim (fun ⟨g', h⟩ => .inr ⟨5, g', h, μ_rank (by decide)⟩) fun h => .inl (.inr h)
  | j + 5, hA =>
    exact Eventually.mono (rt_step hp hfree hSr hpre hA) fun st' h => .inl h

/-- **`leaf::layout` meets its contract**, with the contracts of `malloc`, `free` and `stack_offsets` for `Sr`
bytes of stack and `Sr + 80` bytes for `layout`. -/
theorem leafLayout_spec (hp : Placed code k) (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hso : StackOffsetsSpec rt Sr) (hSr : Sr + 80 ≤ S) : LeafLayoutSpec rt S := by
  intro σ0 bs m0 hpre
  have hl : Kraken.label! leafLayoutLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hmal hSr hpre) fun st h => ?_
  have hcut := fun j g st hA => cut_step hp hfree hso hSr hpre j g st hA
  rcases h with ⟨g, hA⟩ | ⟨g, hA⟩
  · exact Cfg.spec2 node (fun _ => Hp σ0 m0) (fact rt σ0 m0 bs) μ hcut (j := 4) hA
  · exact Cfg.spec2 node (fun _ => Hp σ0 m0) (fact rt σ0 m0 bs) μ hcut (j := 0) hA

end

end

#guard_axioms leafLayout_spec

end ProverAsm.Bus.X64.LeafLayout
