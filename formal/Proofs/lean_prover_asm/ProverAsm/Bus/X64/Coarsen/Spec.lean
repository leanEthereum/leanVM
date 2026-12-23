module

public import ProverAsm.Bus.X64.Coarsen.Push

/-!
# `gkr::coarsen`'s contract

`coarsen_spec`: the ingested code placed on the host meets `CoarsenSpec` (`Contract/Bus/Balance.lean`),
given `malloc`'s contract and `lean_vm_core`'s `do_reserve_and_handle`'s (`RawVec.ReserveSpecFor` for
`Range<usize>`, 16 bytes aligned to 8; `reserve_core_spec` proves it) with `Sr` bytes of stack, and
`Sr + 96` bytes for `coarsen`. The cuts as a table (`node`, `fact`), each step strictly decreasing
`μ`: ten per run left (`jOf`) and the cut's phase.
-/

namespace ProverAsm.Bus.X64.Coarsen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverX64V3Clmul.Bus.GkrCoarsen
open ProverAsm.Statement.RawVec

set_option Elab.async false

@[expose] public section

/-- The cuts. -/
def node : Nat → Cut2
  | 0 => h1 | 1 => l1 | 2 => pm | 3 => blk | 4 => h2 | 5 => l2 | 6 => rv | _ => t

/-- The order of the cuts within a run. -/
def phase : Nat → Nat
  | 0 => 9 | 1 => 8 | 2 => 7 | 3 => 6 | 4 => 3 | 5 => 2 | 6 => 5 | _ => 4

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {ones : List (Nat × Nat)}
  {m0 : MachineData}

/-- The cuts' facts. -/
def fact [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ones : List (Nat × Nat)) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PH1 rt σ0 m0 ones | 1 => PL1 rt σ0 m0 ones | 2 => PPm rt σ0 m0 ones
  | 3 => PBlk rt σ0 m0 ones | 4 => PH2 rt σ0 m0 ones | 5 => PL2 rt σ0 m0 ones
  | 6 => PRv rt σ0 m0 ones | _ => PT rt σ0 m0 ones

/-- The measure: ten per run left, and the cut's phase. -/
def μ (ones : List (Nat × Nat)) (m0 : MachineData) (j : Nat) (g : Nat → BitVec 64) (_ : MachineData) :
    Nat := 10 * (ones.length - jOf m0 g) + phase j

/-- **Each cut's step.** -/
theorem cut_step (hp : Placed code k) (hmal : MallocSpec rt Sr)
    (hres : ReserveSpecFor coreReserveSym 16 8 true rt Sr) (hSr : Sr + 96 ≤ S)
    (hpre : CoarsenPre rt S σ0 ones m0)
    (j : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 96 (Out σ0 S m0) (fun _ => Hp σ0 m0 g) (node j) (fact rt σ0 m0 ones j) g st) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 ones m0 st' ∨ ∃ j' g',
      At2 k m0 96 (Out σ0 S m0) (fun _ => Hp σ0 m0 g') (node j') (fact rt σ0 m0 ones j') g' st' ∧
        μ ones m0 j' g' st'.data < μ ones m0 j g st.data) st := by
  have hS : 96 ≤ S := by omega
  match j, hA with
  | 0, hA =>
    exact Eventually.mono (h1_step hp hpre hS hA) fun st' h =>
      h.imp id fun h => ⟨1, g, h, by simp [μ, phase]⟩
  | 1, hA =>
    obtain ⟨-, -, j, hj, hpos, -⟩ := hA.p
    have hJ := jOf_eq hpre hj.le hpos.2
    exact Eventually.mono (l1_step hp hmal hSr hpre hA) fun st' h => .inr (h.elim
      (fun ⟨g', h, he⟩ => ⟨0, g', h, by simp only [μ, phase, he, hJ]; omega⟩)
      fun ⟨g', h, he⟩ => ⟨2, g', h, by simp only [μ, phase, he, hJ]; omega⟩)
  | 2, hA =>
    exact Eventually.mono (pm_step hp hpre hS hA) fun st' h =>
      h.imp id fun ⟨g', h, he⟩ => ⟨3, g', h, by simp only [μ, phase, he]; omega⟩
  | 3, hA =>
    exact Eventually.mono (blk_step hp hpre hS hA) fun st' ⟨g', h, he⟩ =>
      .inr ⟨4, g', h, by simp only [μ, phase, he]; omega⟩
  | 4, hA =>
    exact Eventually.mono (h2_step hp hpre hS hA) fun st' h =>
      h.imp id fun h => ⟨5, g, h, by simp [μ, phase]⟩
  | 5, hA =>
    obtain ⟨-, j, hj, hpos, -⟩ := hA.p
    have hJ := jOf_eq hpre hj.le hpos.2
    exact Eventually.mono (l2_step hp hres hSr hpre hA) fun st' h => by
      rcases h with ⟨g', h, he⟩ | ⟨g', h, he⟩ | ⟨g', h, he⟩ | h
      · exact .inr ⟨4, g', h, by simp only [μ, phase, he, hJ]; omega⟩
      · exact .inr ⟨7, g', h, by simp only [μ, phase, he, hJ]; omega⟩
      · exact .inr ⟨6, g', h, by simp only [μ, phase, he, hJ]; omega⟩
      · exact .inl (.inr h)
  | 6, hA =>
    exact Eventually.mono (rv_step hp hpre hS hA) fun st' ⟨g', h, he⟩ =>
      .inr ⟨7, g', h, by simp only [μ, phase, he]; omega⟩
  | j + 7, hA =>
    exact Eventually.mono (t_step hp hpre hS hA) fun st' ⟨g', h, he⟩ =>
      .inr ⟨4, g', h, by simp only [μ, phase, he]; omega⟩

/-- **`gkr::coarsen` meets its contract**, with `malloc`'s and `do_reserve_and_handle`'s contracts
for `Sr` bytes of stack and `Sr + 96` bytes for `coarsen`. -/
theorem coarsen_spec (hp : Placed code k) (hmal : MallocSpec rt Sr)
    (hres : ReserveSpecFor coreReserveSym 16 8 true rt Sr) (hSr : Sr + 96 ≤ S) :
    CoarsenSpec rt S := by
  intro σ0 ones m0 hpre
  have hS : 96 ≤ S := by omega
  have hl : Kraken.label! coarsenLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hpre hS) fun st ⟨g, hA⟩ => ?_
  exact Cfg.spec2 (node) (fun _ => Hp σ0 m0) (fact rt σ0 m0 ones) (μ ones m0)
    (fun j g st hA => cut_step hp hmal hres hSr hpre j g st hA) (j := 0) hA

end

end

/-- info: 'ProverAsm.Bus.X64.Coarsen.coarsen_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coarsen_spec

end ProverAsm.Bus.X64.Coarsen
