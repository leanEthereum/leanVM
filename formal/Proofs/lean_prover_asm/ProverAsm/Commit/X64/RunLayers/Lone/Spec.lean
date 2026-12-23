module

public import ProverAsm.Commit.X64.RunLayers.Lone.Add311
public import ProverAsm.Commit.X64.RunLayers.Lone.Mul109
public import ProverAsm.Commit.X64.RunLayers.Lone.MulTail
public import ProverAsm.Heavy

/-!
# The lone-layer closure's contract

`lone_spec`: the closure `s2` of `run_layers` (`RunLayersClosure4.code`) meets `LoneSpec`, given
`twiddle`'s and `memcpy`'s contracts. From the entry, `entry_step`, `c10_step` and `c11_step` reach
`c22`; from there the cuts `c22` to `c311` form a table (`Cfg.spec2`) whose steps go down in the
measure `μ` (`Head.lean`) or end the closure.

The table's index `i` names a cut: `0` `c22`, `1` `c45`, `2` `c109`, `3` `c125`, `4` `c168`, `5`
`c180`, `6` `c203`, `7` `c211`, `8` `c239`, `9` `c265`, `10` `c294`, and `11` on `c311`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Lone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit.X64 (twiddleLabel TwiddlePre TwiddlePost TwiddleSpec OffStack nttRegions twiddleStack twiddleTables
  layersShuffleBytes reduceShuffleBytes)
open ProverAsm.Statement (TableAt TablesAt tableAlign)
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure4

set_option Elab.async false

@[expose] public section

/-- The table's cuts. -/
def node : Nat → Cut2
  | 0 => c22 | 1 => c45 | 2 => c109 | 3 => c125 | 4 => c168 | 5 => c180 | 6 => c203 | 7 => c211
  | 8 => c239 | 9 => c265 | 10 => c294 | _ => c311

/-- The table's measure. -/
def μ (a : LoneArgs) : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, _, _ => (a.half + 2) * Wd a
  | 1, _, _ => (a.half + 1) * Wd a
  | 2, g, _ => μHead a g
  | 3, g, _ => μ125 a g
  | 4, g, _ => μTail a 0 g
  | 5, g, _ => μTail a 1 g
  | 6, g, _ => μTail a 2 g
  | 7, g, _ => μTail a 3 g
  | 8, g, _ => μHead a g
  | 9, g, _ => μ265 a g
  | 10, g, _ => μ294 a g
  | _, g, _ => μ311 a g

/-- `c45`'s measure below `c22`'s. -/
theorem lt22 (a : LoneArgs) : (a.half + 1) * Wd a < (a.half + 2) * Wd a :=
  Nat.mul_lt_mul_of_pos_right (by omega) (by unfold Wd; omega)

section
variable [Host] {k S : Nat} {a : LoneArgs} {m0 : MachineData}

/-- The table's facts. -/
def fact (S : Nat) (a : LoneArgs) (m0 : MachineData) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => P22B S a m0 | 1 => P45 S a m0 | 2 => P109 S a m0 | 3 => P125 S a m0 | 4 => P168 S a m0
  | 5 => P180 S a m0 | 6 => P203 S a m0 | 7 => P211 S a m0 | 8 => P239 S a m0 | 9 => P265 S a m0
  | 10 => P294 S a m0 | _ => P311 S a m0

/-- **A step of the table**: from cut `i`, the closure's end or a cut of smaller measure. -/
theorem table_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpec Sm) (hSm : Sm + 400 ≤ S)
    (h : LonePre S a m0) (i : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (node i) (fact S a m0 i) g st) :
    Eventually (step1 Host.exe) (fun st' => Fin S a m0 st' ∨ ∃ i' g',
      At2 k m0 48 (OutB S a m0) (HB a) (node i') (fact S a m0 i') g' st' ∧
        μ a i' g' st'.data < μ a i g st.data) st :=
  have hS : 400 ≤ S := by omega
  match i, hA with
  | 0, hA => (c22_step hp hmc hSm h hS hA).mono fun _ h' => match h' with
    | .inl hf => .inl hf
    | .inr (.inl ⟨g', hA'⟩) => .inr ⟨1, g', hA', lt22 a⟩
    | .inr (.inr (.inl ⟨g', hA'⟩)) =>
      .inr ⟨2, g', hA', (rowM_lt a g' 0).trans (lt22 a)⟩
    | .inr (.inr (.inr ⟨g', hA'⟩)) =>
      .inr ⟨8, g', hA', (rowM_lt a g' 0).trans (lt22 a)⟩
  | 1, hA => (c45_step hp h hS hA).mono fun _ h' => match h' with
    | .inl hf => .inl hf
    | .inr (.inl ⟨g', hA'⟩) => .inr ⟨2, g', hA', rowM_lt a g' 0⟩
    | .inr (.inr ⟨g', hA'⟩) => .inr ⟨8, g', hA', rowM_lt a g' 0⟩
  | 2, hA => (c109_step hp hmc hSm h hS hA).mono fun _ h' => match h' with
    | .inl hf => .inl hf
    | .inr (.inl ⟨g', hA', hlt⟩) => .inr ⟨2, g', hA', hlt⟩
    | .inr (.inr (.inl ⟨g', hA', hlt⟩)) => .inr ⟨3, g', hA', hlt⟩
    | .inr (.inr (.inr ⟨g', hA', hlt⟩)) => .inr ⟨4, g', hA', hlt⟩
  | 3, hA => (c125_step hp hmc hSm h hS hA).mono fun _ h' => match h' with
    | .inl hf => .inl hf
    | .inr (.inl ⟨g', hA', hlt⟩) => .inr ⟨3, g', hA', hlt⟩
    | .inr (.inr (.inl ⟨g', hA', hlt⟩)) => .inr ⟨2, g', hA', hlt⟩
    | .inr (.inr (.inr ⟨g', hA', hlt⟩)) => .inr ⟨4, g', hA', hlt⟩
  | 4, hA => (c168_step hp hmc hSm h hS hA).mono
    fun _ ⟨g', hA', hlt⟩ => .inr ⟨5, g', hA', hlt⟩
  | 5, hA => (c180_step hp hmc hSm h hS hA).mono
    fun _ ⟨g', hA', hlt⟩ => .inr ⟨6, g', hA', hlt⟩
  | 6, hA => (c203_step hp hmc hSm h hS hA).mono
    fun _ ⟨g', hA', hlt⟩ => .inr ⟨7, g', hA', hlt⟩
  | 7, hA => (c211_step hp h hS hA).mono fun _ h' => match h' with
    | .inl hf => .inl hf
    | .inr ⟨g', hA', hlt⟩ => .inr ⟨2, g', hA', hlt⟩
  | 8, hA => (c239_step hp h hS hA).mono fun _ h' => match h' with
    | .inl hf => .inl hf
    | .inr (.inl ⟨g', hA', hlt⟩) => .inr ⟨9, g', hA', hlt⟩
    | .inr (.inr (.inl ⟨g', hA', hlt⟩)) => .inr ⟨10, g', hA', hlt⟩
    | .inr (.inr (.inr ⟨g', hA', hlt⟩)) => .inr ⟨11, g', hA', hlt⟩
  | 9, hA => (c265_step hp h hS hA).mono fun _ h' => match h' with
    | .inl hf => .inl hf
    | .inr (.inl ⟨g', hA', hlt⟩) => .inr ⟨9, g', hA', hlt⟩
    | .inr (.inr (.inl ⟨g', hA', hlt⟩)) => .inr ⟨8, g', hA', hlt⟩
    | .inr (.inr (.inr (.inl ⟨g', hA', hlt⟩))) => .inr ⟨10, g', hA', hlt⟩
    | .inr (.inr (.inr (.inr ⟨g', hA', hlt⟩))) => .inr ⟨11, g', hA', hlt⟩
  | 10, hA => (c294_step hp h hS hA).mono fun _ h' => match h' with
    | .inl hf => .inl hf
    | .inr (.inl ⟨g', hA', hlt⟩) => .inr ⟨10, g', hA', hlt⟩
    | .inr (.inr (.inl ⟨g', hA', hlt⟩)) => .inr ⟨8, g', hA', hlt⟩
    | .inr (.inr (.inr ⟨g', hA', hlt⟩)) => .inr ⟨11, g', hA', hlt⟩
  | i + 11, hA => (c311_step hp h hS hA).mono fun _ h' => match h' with
    | .inl hf => .inl hf
    | .inr (.inl ⟨g', hA', hlt⟩) => .inr ⟨11, g', hA', hlt⟩
    | .inr (.inr ⟨g', hA', hlt⟩) => .inr ⟨8, g', hA', hlt⟩

end

/-- **The lone-layer closure's contract**, at the code's first label, given `twiddle`'s and
`memcpy`'s contracts and 400 bytes of stack more than `memcpy` needs. -/
theorem lone_spec [Host] {k S Sm : Nat} (hp : Placed code k) {lone : Label}
    (hl : ProverX64V3Clmul.Ntt.RunLayersClosure4.code[0]? = some (.label lone)) (htw : TwiddleSpec) (hmc : MemcpySpec Sm)
    (hSm : Sm + 400 ≤ S) : LoneSpec lone S := by
  intro a m0 h
  have hS : 400 ≤ S := by omega
  rw [hp.label hl, Nat.add_zero]
  refine (entry_step hp h hS).bind fun _ ⟨_, h10⟩ => (c10_step hp h hS h10).bind
    fun _ ⟨_, h11⟩ => (c11_step hp htw h hS h11).bind fun _ ⟨_, h22⟩ => ?_
  exact Cfg.spec2 node (fun _ => HB a) (fact S a m0) (μ a) (Q := Fin S a m0)
    (table_step hp hmc hSm h) (j := 0) (c22_at h hS h22)

end

#guard_axioms lone_spec

end ProverAsm.Commit.X64.RunLayers.Lone
