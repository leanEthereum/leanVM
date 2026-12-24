module

public import ProverAsm.Commit.X64.RunLayers.Driver.LiveOct
public import ProverAsm.Commit.X64.RunLayers.Driver.LiveQuad
public import ProverAsm.Commit.X64.RunLayers.Driver.LiveLone
public import ProverAsm.Commit.X64.RunLayers.Oct.Spec
public import ProverAsm.Commit.X64.RunLayers.Quad.Spec
public import ProverAsm.Commit.X64.RunLayers.Lone.Spec

/-!
# `run_layers`' contract

`run_layers_spec_of`: the driver meets `RunLayersSpec` given its closures' contracts (`OctSpec`, `QuadSpec`,
`LoneSpec`) with `Sc` bytes of stack and `memcpy`'s, `Sc + 224 ≤ S`. From the layers' head the cuts form a table
(`node`, `fact`), each step dropping the measure `μD`: layers left first, then the sweep's blocks or live rows
left (`Layer.lean`). `run_layers_spec`: the closures' contracts from `oct_spec`, `quad_spec` and `lone_spec`, given
`twiddle`'s and `memcpy`'s contracts.
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.RunLayers (OctSpec QuadSpec LoneSpec)
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers

set_option Elab.async false

@[expose] public section

/-- The cuts from the layers' head on. -/
def node : Nat → Cut2
  | 0 => c44 | 1 => c250 | 2 => c254 | 3 => c261 | 4 => c265 | 5 => c275 | 6 => c279 | 7 => c117 | 8 => c124
  | 9 => c115 | 10 => c173 | 11 => c180 | 12 => c171 | 13 => c229 | 14 => c236 | _ => c227

/-- The cuts' facts. -/
def fact [Kraken.Labels] (S : Nat) (a : RunLayersArgs) (m0 : MachineData) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => Inv44 S a m0 | 1 => AllP 3 S a m0 | 2 => RetP 3 S a m0 | 3 => AllP 2 S a m0 | 4 => RetP 2 S a m0
  | 5 => AllP 1 S a m0 | 6 => RetP 1 S a m0 | 7 => LvP 3 S a m0 | 8 => RunP 3 S a m0 | 9 => EndP 3 S a m0
  | 10 => LvP 2 S a m0 | 11 => RunP 2 S a m0 | 12 => EndP 2 S a m0 | 13 => LvP 1 S a m0 | 14 => RunP 1 S a m0
  | _ => EndP 1 S a m0

/-- The measure. -/
def μD (a : RunLayersArgs) : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, g, _ => μHead a g | 1, g, _ => μAll a g | 2, g, _ => μRet a g | 3, g, _ => μAll a g | 4, g, _ => μRet a g
  | 5, g, _ => μAll a g | 6, g, _ => μRet a g | 7, g, _ => μLv a g | 8, g, _ => μRun a g | 9, g, _ => μEnd a g
  | 10, g, _ => μLv a g | 11, g, _ => μRun a g | 12, g, _ => μEnd a g | 13, g, _ => μLv a g
  | 14, g, _ => μRun a g | _, g, _ => μEnd a g

section
variable [Host] {k S Sc : Nat} {a : RunLayersArgs} {m0 : MachineData}

/-- A cut of the table, its measure. -/
abbrev AtN (k S : Nat) (a : RunLayersArgs) (m0 : MachineData) (j : Nat) (g : Nat → BitVec 64) (st : MachineState) :
    Prop :=
  At2 k m0 224 (Out S a m0) NoH (node j) (fact S a m0 j) g st

/-- **Each cut's step.** -/
theorem cut_step (hp : Placed code k) (h : RunLayersPre S a m0) (hSc : Sc + 224 ≤ S) (hoct : OctSpec s0Label Sc)
    (hquad : QuadSpec s1Label Sc) (hlone : LoneSpec s2Label Sc) (j : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : AtN k S a m0 j g st) :
    Eventually (step1 Host.exe) (fun st' => Fin S a m0 st' ∨ ∃ j' g',
      AtN k S a m0 j' g' st' ∧ μD a j' g' st'.data < μD a j g st.data) st := by
  have hS : 224 ≤ S := by omega
  have go : ∀ {j' : Nat} {g' : Nat → BitVec 64} {st' : MachineState}, AtN k S a m0 j' g' st' →
      μD a j' g' st'.data < μD a j g st.data →
      Fin S a m0 st' ∨ ∃ j' g', AtN k S a m0 j' g' st' ∧ μD a j' g' st'.data < μD a j g st.data :=
    fun hA hlt => .inr ⟨_, _, hA, hlt⟩
  have stop : ∀ {st' : MachineState}, AtStop st' →
      Fin S a m0 st' ∨ ∃ j' g', AtN k S a m0 j' g' st' ∧ μD a j' g' st'.data < μD a j g st.data :=
    fun hs => .inl (.inr hs)
  match j, hA with
  | 0, hA =>
    refine (c44_step hp h hS hA).mono fun st' h' => ?_
    rcases h' with hf | ⟨g', hA', hlt⟩ | ⟨g', hA', hlt⟩ | ⟨g', hA', hlt⟩ | ⟨g', hA', hlt⟩ | ⟨g', hA', hlt⟩ |
      ⟨g', hA', hlt⟩ | ⟨g', hA', hlt⟩
    · exact .inl hf
    · exact go (j' := 0) hA' hlt
    · exact go (j' := 1) hA' hlt
    · exact go (j' := 3) hA' hlt
    · exact go (j' := 5) hA' hlt
    · exact go (j' := 7) hA' hlt
    · exact go (j' := 10) hA' hlt
    · exact go (j' := 13) hA' hlt
  | 1, hA =>
    exact (c250_step hp h hSc hoct hA).mono fun _ h' => h'.elim (fun ⟨_, hA', hlt⟩ => go (j' := 2) hA' hlt) stop
  | 2, hA =>
    refine (c254_step hp h hS hA).mono fun st' h' => ?_
    rcases h' with hf | ⟨g', hA', hlt⟩ | ⟨g', hA', hlt⟩
    · exact .inl hf
    · exact go (j' := 0) hA' hlt
    · exact go (j' := 1) hA' hlt
  | 3, hA =>
    exact (c261_step hp h hSc hquad hA).mono fun _ h' => h'.elim (fun ⟨_, hA', hlt⟩ => go (j' := 4) hA' hlt) stop
  | 4, hA =>
    refine (c265_step hp h hS hA).mono fun st' h' => ?_
    rcases h' with hf | ⟨g', hA', hlt⟩ | ⟨g', hA', hlt⟩
    · exact .inl hf
    · exact go (j' := 0) hA' hlt
    · exact go (j' := 3) hA' hlt
  | 5, hA =>
    exact (c275_step hp h hSc hlone hA).mono fun _ h' => h'.elim (fun ⟨_, hA', hlt⟩ => go (j' := 6) hA' hlt) stop
  | 6, hA =>
    refine (c279_step hp h hS hA).mono fun st' h' => ?_
    rcases h' with hf | ⟨g', hA', hlt⟩ | ⟨g', hA', hlt⟩
    · exact .inl hf
    · exact go (j' := 0) hA' hlt
    · exact go (j' := 5) hA' hlt
  | 7, hA =>
    refine (c117_step hp h hSc hoct hA).mono fun st' h' => ?_
    rcases h' with ⟨g', hA', hlt⟩ | ⟨g', hA', hlt⟩ | hs
    · exact go (j' := 9) hA' hlt
    · exact go (j' := 8) hA' hlt
    · exact stop hs
  | 8, hA =>
    refine (c124_step hp h hSc hoct hA).mono fun st' h' => ?_
    rcases h' with ⟨g', hA', hlt⟩ | ⟨g', hA', hlt⟩ | hs
    · exact go (j' := 9) hA' hlt
    · exact go (j' := 8) hA' hlt
    · exact stop hs
  | 9, hA =>
    refine (c115_step hp h hS hA).mono fun st' h' => ?_
    rcases h' with hf | ⟨g', hA', hlt⟩ | ⟨g', hA', hlt⟩
    · exact .inl hf
    · exact go (j' := 0) hA' hlt
    · exact go (j' := 7) hA' hlt
  | 10, hA =>
    refine (c173_step hp h hSc hquad hA).mono fun st' h' => ?_
    rcases h' with ⟨g', hA', hlt⟩ | ⟨g', hA', hlt⟩ | hs
    · exact go (j' := 12) hA' hlt
    · exact go (j' := 11) hA' hlt
    · exact stop hs
  | 11, hA =>
    refine (c180_step hp h hSc hquad hA).mono fun st' h' => ?_
    rcases h' with ⟨g', hA', hlt⟩ | ⟨g', hA', hlt⟩ | hs
    · exact go (j' := 12) hA' hlt
    · exact go (j' := 11) hA' hlt
    · exact stop hs
  | 12, hA =>
    refine (c171_step hp h hS hA).mono fun st' h' => ?_
    rcases h' with hf | ⟨g', hA', hlt⟩ | ⟨g', hA', hlt⟩
    · exact .inl hf
    · exact go (j' := 0) hA' hlt
    · exact go (j' := 10) hA' hlt
  | 13, hA =>
    refine (c229_step hp h hSc hlone hA).mono fun st' h' => ?_
    rcases h' with ⟨g', hA', hlt⟩ | ⟨g', hA', hlt⟩ | hs
    · exact go (j' := 15) hA' hlt
    · exact go (j' := 14) hA' hlt
    · exact stop hs
  | 14, hA =>
    refine (c236_step hp h hSc hlone hA).mono fun st' h' => ?_
    rcases h' with ⟨g', hA', hlt⟩ | ⟨g', hA', hlt⟩ | hs
    · exact go (j' := 15) hA' hlt
    · exact go (j' := 14) hA' hlt
    · exact stop hs
  | j + 15, hA =>
    refine (c227_step hp h hS hA).mono fun st' h' => ?_
    rcases h' with hf | ⟨g', hA', hlt⟩ | ⟨g', hA', hlt⟩
    · exact .inl hf
    · exact go (j' := 0) hA' hlt
    · exact go (j' := 13) hA' hlt

/-- **`run_layers` meets its contract**, given its closures' contracts with `Sc` bytes of stack and `memcpy`'s with
`Sm`, `Sm + 224 ≤ S` and `Sc + 224 ≤ S`. -/
theorem run_layers_spec_of (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpec Sm) (hSm : Sm + 224 ≤ S)
    (hSc : Sc + 224 ≤ S) (hoct : OctSpec s0Label Sc) (hquad : QuadSpec s1Label Sc) (hlone : LoneSpec s2Label Sc) :
    RunLayersSpec S := by
  intro a m0 h
  have hS : 224 ≤ S := by omega
  have hl : Kraken.label! runLayersLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  show Eventually (step1 Host.exe) (Fin S a m0) ⟨m0, Host.addrOf k⟩
  refine (entry_step hp h hS).bind fun _ ⟨_, h8⟩ => (c8_step hp hmc hSm h h8).bind fun _ ⟨_, h27⟩ =>
    (c27_step hp h hS h27).bind fun _ h' => ?_
  rcases h' with hf | ⟨g, h44⟩
  · exact .done _ hf
  · exact Cfg.spec2 node (fun _ => NoH) (fact S a m0) (μD a) (Q := Fin S a m0)
      (cut_step hp h hSc hoct hquad hlone) (j := 0) h44

/-- **`run_layers` meets its contract**, its code and its closures' placed, given `twiddle`'s contract and
`memcpy`'s with `Sm` bytes of stack, `Sm + 1688 ≤ S` and `1824 ≤ S` (the radix-8 closure's bound and the driver's
`224` bytes). -/
theorem run_layers_spec (hp : Placed code k) {kO kQ kL : Nat}
    (hpO : Placed ProverX64V3Clmul.Ntt.RunLayersClosure2.code kO)
    (hpQ : Placed ProverX64V3Clmul.Ntt.RunLayersClosure3.code kQ)
    (hpL : Placed ProverX64V3Clmul.Ntt.RunLayersClosure4.code kL) (htw : TwiddleSpec) {Sm : Nat}
    (hmc : MemcpySpec Sm) (hSm : Sm + 1688 ≤ S) (hS : 1824 ≤ S) : RunLayersSpec S :=
  run_layers_spec_of (Sc := S - 224) hp hmc (by omega) (by omega)
    (Oct.oct_spec hpO rfl htw hmc (by omega) (by omega)) (Quad.quad_spec hpQ rfl htw hmc (by omega))
    (Lone.lone_spec hpL rfl htw hmc (by omega))

end

end

#guard_axioms run_layers_spec

end ProverAsm.Commit.X64.RunLayers.Driver
