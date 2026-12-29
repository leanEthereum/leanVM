module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Ret
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.InsSpec

/-!
# `stack_offsets`' contract

`stackOffsets_spec`: the ingested code placed on the host meets `StackOffsetsSpec`, given the
contracts of `malloc`, `calloc`, `free` and of the sort's two entry points (`InsertionSpec`,
`DriftsortSpec`, hypotheses until their proofs land) with `Sr` bytes of stack, and `Sr + 80` bytes for
`stack_offsets`. The cuts as a table (`node`, `fact`), each step strictly decreasing `μ`: the cut's
rank along the function, then a loop's progress (`prog`). `stackOffsets_spec'`: the same with
`insertion_sort_shift_left`'s contract discharged by its proof (`Ins.insertion_spec`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Verifier.MultilinearStackOffsets

set_option Elab.async false

@[expose] public section

/-- The cuts after the entry. -/
def node : Nat → Cut2
  | 0 => pm | 1 => v | 2 => t4 | 3 => t1 | 4 => si | 5 => sd | 6 => ri | 7 => rd | 8 => pc
  | 9 => f | 10 => gq | 11 => e | _ => x

/-- A cut's rank: each edge between two cuts of different ranks lowers it. -/
def rank : Nat → Nat
  | 0 => 13 | 1 => 12 | 2 => 11 | 3 => 10 | 4 => 9 | 5 => 9 | 6 => 8 | 7 => 8 | 8 => 7
  | 9 => 6 | 10 => 6 | 11 => 5 | _ => 4

/-- A loop's progress: the fill's position, the fold's (its body one further than its head). -/
def prog : Nat → (Nat → BitVec 64) → Nat
  | 1, g => (g 29).toNat / 8 | 2, g => (g 29).toNat | 3, g => (g 29).toNat
  | 9, g => 2 * (g 33).toNat | 10, g => 2 * (g 33).toNat + 1 | _, _ => 0

/-- The measure: the rank, then the progress left. -/
def μ (j : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat := 2 ^ 66 * rank j + (2 ^ 65 - prog j g)

theorem prog_le (j : Nat) (g : Nat → BitVec 64) : prog j g ≤ 2 ^ 65 := by
  have h29 := (g 29).isLt
  have h33 := (g 33).isLt
  unfold prog
  split <;> omega

/-- A step to a lower rank. -/
theorem μ_rank {j j' : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData} (h : rank j' < rank j) :
    μ j' g' d' < μ j g d := by
  have := prog_le j' g'
  unfold μ
  have : 2 ^ 66 * rank j' + 2 ^ 66 ≤ 2 ^ 66 * rank j := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
  omega

/-- A loop's step: the same rank, further. -/
theorem μ_prog {j j' : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData} (h : rank j' = rank j)
    (hp : prog j g < prog j' g') : μ j' g' d' < μ j g d := by
  have := prog_le j' g'
  unfold μ
  rw [h]
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {sizes : List Nat}
  {m0 : MachineData}

/-- The cuts' facts. -/
def fact [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (sizes : List Nat) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PPm rt σ0 m0 sizes | 1 => PV rt σ0 m0 sizes | 2 => PT4 rt σ0 m0 sizes
  | 3 => PT1 rt σ0 m0 sizes | 4 => PS true rt σ0 m0 sizes | 5 => PS false rt σ0 m0 sizes
  | 6 => PR rt σ0 m0 sizes | 7 => PR rt σ0 m0 sizes | 8 => PPc rt σ0 m0 sizes
  | 9 => PF rt σ0 m0 sizes | 10 => PG rt σ0 m0 sizes | 11 => PE rt σ0 m0 sizes
  | _ => PX rt σ0 m0 sizes

/-- **Each cut's step.** -/
theorem cut_step {Stp : MachineState → Prop} (hst : ∀ st, AllocStop st → Stp st) (hp : Placed code k)
    (hcal : CallocSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hins : InsertionS Stp rt Sr) (hdrift : DriftsortS Stp rt Sr) (hSr : Sr + 80 ≤ S)
    (hpre : StackOffsetsPre rt S σ0 sizes m0) (j : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 80 (Out σ0 S m0) (fun _ => Hp σ0 m0 g) (node j) (fact rt σ0 m0 sizes j) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done Stp rt S σ0 sizes m0 st' ∨ ∃ j' g',
      At2 k m0 80 (Out σ0 S m0) (fun _ => Hp σ0 m0 g') (node j') (fact rt σ0 m0 sizes j') g' st' (rtRel σ0.own) ∧
        μ j' g' st'.data < μ j g st.data) st := by
  have hS : 80 ≤ S := by omega
  match j, hA with
  | 0, hA =>
    exact Eventually.mono (pm_step hst hp hpre hS hA) fun st' h => by
      rcases h with h | ⟨g', h⟩ | ⟨g', h⟩ | ⟨g', h⟩
      · exact .inl h
      · exact .inr ⟨1, g', h, μ_rank (by decide)⟩
      · exact .inr ⟨2, g', h, μ_rank (by decide)⟩
      · exact .inr ⟨3, g', h, μ_rank (by decide)⟩
  | 1, hA =>
    exact Eventually.mono (v_step hp hpre hS hA) fun st' h => by
      rcases h with ⟨g', h, hl⟩ | ⟨g', h, -⟩ | ⟨g', h, -⟩ | ⟨g', h⟩ | ⟨g', h⟩
      · exact .inr ⟨1, g', h, μ_prog rfl hl⟩
      · exact .inr ⟨2, g', h, μ_rank (by decide)⟩
      · exact .inr ⟨3, g', h, μ_rank (by decide)⟩
      · exact .inr ⟨4, g', h, μ_rank (by decide)⟩
      · exact .inr ⟨5, g', h, μ_rank (by decide)⟩
  | 2, hA =>
    exact Eventually.mono (t4_step hp hpre hS hA) fun st' h => by
      rcases h with ⟨g', h, hl⟩ | ⟨g', h, -⟩ | ⟨g', h⟩ | ⟨g', h⟩
      · exact .inr ⟨2, g', h, μ_prog rfl hl⟩
      · exact .inr ⟨3, g', h, μ_rank (by decide)⟩
      · exact .inr ⟨4, g', h, μ_rank (by decide)⟩
      · exact .inr ⟨5, g', h, μ_rank (by decide)⟩
  | 3, hA =>
    exact Eventually.mono (t1_step hp hcal hSr hpre hA) fun st' h => by
      rcases h with ⟨g', h, hl⟩ | ⟨g', h⟩ | ⟨g', h⟩ | ⟨g', h⟩
      · exact .inr ⟨3, g', h, μ_prog rfl hl⟩
      · exact .inr ⟨4, g', h, μ_rank (by decide)⟩
      · exact .inr ⟨5, g', h, μ_rank (by decide)⟩
      · exact .inr ⟨8, g', h, μ_rank (by decide)⟩
  | 4, hA =>
    exact Eventually.mono (si_step hp hins hSr hpre hA) fun st' h =>
      h.elim (fun ⟨g', h⟩ => .inr ⟨6, g', h, μ_rank (by decide)⟩) fun h => .inl (.inr h)
  | 5, hA =>
    exact Eventually.mono (sd_step hp hdrift hSr hpre hA) fun st' h =>
      h.elim (fun ⟨g', h⟩ => .inr ⟨7, g', h, μ_rank (by decide)⟩) fun h => .inl (.inr h)
  | 6, hA =>
    exact Eventually.mono (ri_step hp hcal hSr hpre hA) fun st' ⟨g', h⟩ =>
      .inr ⟨8, g', h, μ_rank (by decide)⟩
  | 7, hA =>
    exact Eventually.mono (rd_step hp hcal hSr hpre hA) fun st' ⟨g', h⟩ =>
      .inr ⟨8, g', h, μ_rank (by decide)⟩
  | 8, hA =>
    exact Eventually.mono (pc_step hst hp hpre hS hA) fun st' h =>
      h.imp id fun ⟨g', h⟩ => ⟨9, g', h, μ_rank (by decide)⟩
  | 9, hA =>
    exact Eventually.mono (f_step hp hpre hS hA) fun st' h =>
      h.imp id fun ⟨g', h, h33⟩ => ⟨10, g', h, μ_prog rfl (by simp only [prog, h33]; omega)⟩
  | 10, hA =>
    exact Eventually.mono (gq_step hp hpre hS hA) fun st' h => by
      rcases h with ⟨g', h, hl⟩ | ⟨g', h⟩
      · exact .inr ⟨9, g', h, μ_prog rfl (by simp only [prog]; omega)⟩
      · exact .inr ⟨11, g', h, μ_rank (by decide)⟩
  | 11, hA =>
    exact Eventually.mono (e_step hp hfree hSr hpre hA) fun st' ⟨g', h⟩ =>
      .inr ⟨12, g', h, μ_rank (by decide)⟩
  | j + 12, hA =>
    exact Eventually.mono (x_step hp hpre hS hA) fun st' h => .inl h

/-- **A run of `stack_offsets`** ends at its return with `StackOffsetsPostK`, or at a stop in `Stp`: a failed allocation
or a stop of its sorts. -/
theorem stackOffsets_to {Stp : MachineState → Prop} (hst : ∀ st, AllocStop st → Stp st) (hp : Placed code k)
    (hmal : MallocSpec rt Sr) (hcal : CallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hins : InsertionS Stp rt Sr)
    (hdrift : DriftsortS Stp rt Sr) (hSr : Sr + 80 ≤ S) (σ : RtState) (sizes : List Nat) :
    Sort.SpecS Stp (Kraken.label! stackOffsetsLabel) (StackOffsetsPre rt S σ sizes)
      (StackOffsetsPostK rt S σ sizes) := by
  intro m0 hpre
  have hl : Kraken.label! stackOffsetsLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hmal hSr hpre) fun st h => ?_
  have hcut := fun j g st hA => cut_step hst hp hcal hfree hins hdrift hSr hpre j g st hA
  rcases h with ⟨g, hA⟩ | ⟨g, hA⟩
  · exact Cfg.spec2 node (fun _ => Hp σ m0) (fact rt σ m0 sizes) μ hcut (j := 12) hA
  · exact Cfg.spec2 node (fun _ => Hp σ m0) (fact rt σ m0 sizes) μ hcut (j := 0) hA

/-- **`verifier::multilinear::stack_offsets` meets its contract**, with the contracts of `malloc`,
`calloc`, `free`, `insertion_sort_shift_left` and `driftsort_main` for `Sr` bytes of stack and
`Sr + 80` bytes for `stack_offsets`. -/
theorem stackOffsets_spec (hp : Placed code k) (hmal : MallocSpec rt Sr) (hcal : CallocSpec rt Sr)
    (hfree : FreeSpec rt Sr) (hins : InsertionSpec rt Sr) (hdrift : DriftsortSpec rt Sr)
    (hSr : Sr + 80 ≤ S) : StackOffsetsSpec rt S := by
  exact fun σ sizes m hpre => (stackOffsets_to (fun _ h => h.atStop) hp hmal hcal hfree hins hdrift.toS hSr σ sizes m
    hpre).mono fun _ h => h.imp_left fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.post⟩

/-- **`stack_offsets` meets its contract**, `insertion_sort_shift_left` placed at `ki` and proved
(`Ins.insertion_spec`), with `Sr ≥ 48` bytes of stack for the callees. -/
theorem stackOffsets_spec' {ki : Nat} (hp : Placed code k)
    (hpi : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure04.code ki)
    (hmal : MallocSpec rt Sr) (hcal : CallocSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hdrift : DriftsortSpec rt Sr) (hSr48 : 48 ≤ Sr) (hSr : Sr + 80 ≤ S) : StackOffsetsSpec rt S :=
  stackOffsets_spec hp hmal hcal hfree (Ins.insertion_spec hpi hSr48) hdrift hSr

end

end

/-- info: 'ProverAsm.Bus.X64.LayoutOf.StackOffsets.stackOffsets_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stackOffsets_spec

/-- info: 'ProverAsm.Bus.X64.LayoutOf.StackOffsets.stackOffsets_spec'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stackOffsets_spec'

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
