module

public import ProverAsm.Layout.X64.GPowInit.FromIter.Grow
public import ProverAsm.Layout.X64.GPowInit.FromIter.Entry
public import ProverAsm.Heavy

/-!
# `spec_from_iter`'s contract

`from_iter_spec`: the ingested code placed on the host meets `FromIterSpec` (`Contract/Layout/GPowInit.lean`), given
`clmul`'s, `malloc`'s and `isa`'s `do_reserve_and_handle`'s contracts (`RawVec.ReserveSpecFor` for `K`, 8 bytes
aligned to 8; `reserve_isa_spec` proves it) with `Sc` bytes of stack, and `Sc + 96` bytes for `spec_from_iter`. The
cuts as a table (`node`, `fact`), each step strictly decreasing `μ`: before the loop, `4 · n` and the cut's place;
in it, four per term left (`n - i`, `i` at ghost 33) and the cut's phase.
-/

namespace ProverAsm.Layout.X64.GPowInit.FromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout.GPowInit ProverX64V3Clmul.Isa.FieldKFromIter
open ProverAsm.Bus.X64.Coarsen (Out Hp)
open ProverAsm.Bus.X64.LayoutTables (ClmulSpec)
open ProverAsm.Runtime.X64.Reserve (isaReserveSym)
open ProverAsm.Statement.RawVec

set_option Elab.async false

@[expose] public section

/-- The cuts. -/
def node : Nat → Cut2
  | 0 => a | 1 => c1 | 2 => pm | 3 => blk | 4 => c2 | 5 => h | 6 => rv | _ => t

/-- The measure: before the loop, `4 · n` and the cut's place; in it, four per term left and the cut's phase. -/
def μ (n : Nat) : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, _, _ => 4 * n + 12
  | 1, _, _ => 4 * n + 11
  | 2, _, _ => 4 * n + 10
  | 3, _, _ => 4 * n + 9
  | 4, _, _ => 4 * n + 8
  | 5, g, _ => 4 * (n - (g 33).toNat) + 3
  | 6, g, _ => 4 * (n - (g 33).toNat) + 2
  | _, g, _ => 4 * (n - (g 33).toNat) + 1

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {x s : K} {ps : BitVec 64} {n : Nat}
  {m0 : MachineData}

/-- The cuts' facts. -/
def fact [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (x s : K) (ps : BitVec 64) (n : Nat) (m0 : MachineData) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PA rt σ0 x ps n m0 | 1 => PC1 rt σ0 x s ps n m0 | 2 => PPm rt σ0 x s ps n m0
  | 3 => PBlk rt σ0 x s ps n m0 | 4 => PC2 rt σ0 x s ps n m0 | 5 => PH rt σ0 x s ps n m0
  | 6 => PRv rt σ0 x s ps n m0 | _ => PT rt σ0 x s ps n m0

/-- **Each cut's step.** -/
theorem cut_step (hp : Placed code k) (hc : ClmulSpec Sc) (hmal : MallocSpec rt Sc)
    (hres : ReserveSpecFor isaReserveSym 8 8 true rt Sc) (hSc : Sc + 96 ≤ S)
    (hpre : FromIterPre rt S σ0 x s ps n m0) (j : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) (node j) (fact rt σ0 x s ps n m0 j) g st) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 x s n m0 st' ∨ ∃ j' g',
      At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) (node j') (fact rt σ0 x s ps n m0 j') g' st' ∧
        μ n j' g' st'.data < μ n j g st.data) st := by
  have hS : 96 ≤ S := by omega
  match j, hA with
  | 0, hA =>
    exact Eventually.mono (a_step hp hc hSc hpre hA) fun st' ⟨g', h'⟩ => .inr ⟨1, g', h', by simp only [μ]; omega⟩
  | 1, hA =>
    exact Eventually.mono (c1_step hp hmal hSc hpre hA) fun st' ⟨g', h'⟩ =>
      .inr ⟨2, g', h', by simp only [μ]; omega⟩
  | 2, hA =>
    exact Eventually.mono (pm_step hp hpre hS hA) fun st' h' => h'.elim (fun h' => .inl (.inr h'))
      fun ⟨g', h'⟩ => .inr ⟨3, g', h', by simp only [μ]; omega⟩
  | 3, hA =>
    exact Eventually.mono (blk_step hp hc hSc hpre hA) fun st' h' =>
      h'.imp id fun ⟨g', h'⟩ => ⟨4, g', h', by simp only [μ]; omega⟩
  | 4, hA =>
    exact Eventually.mono (c2_step hp hc hSc hpre hA) fun st' ⟨g', h'⟩ =>
      .inr ⟨5, g', h', by simp only [μ]; omega⟩
  | 5, hA =>
    exact Eventually.mono (h_step hp hres hSc hpre hA) fun st' h' => by
      rcases h' with ⟨g', h', he⟩ | ⟨g', h', he⟩ | h'
      · exact .inr ⟨7, g', h', by simp only [μ, he]; omega⟩
      · exact .inr ⟨6, g', h', by simp only [μ, he]; omega⟩
      · exact .inl (.inr h')
  | 6, hA =>
    exact Eventually.mono (rv_step hp hpre hS hA) fun st' ⟨g', h', he⟩ =>
      .inr ⟨7, g', h', by simp only [μ, he]; omega⟩
  | j + 7, hA =>
    have hin : (g 33).toNat < n := hA.p.2.2.2.1.2.1
    exact Eventually.mono (t_step hp hc hSc hpre hA) fun st' h' =>
      h'.imp id fun ⟨g', h', he⟩ => ⟨5, g', h', by
        show 4 * (n - (g' 33).toNat) + 3 < 4 * (n - (g 33).toNat) + 1
        omega⟩

/-- **`spec_from_iter` meets its contract**, with `clmul`'s, `malloc`'s and `do_reserve_and_handle`'s contracts for
`Sc` bytes of stack and `Sc + 96` bytes for `spec_from_iter`. -/
theorem from_iter_spec (hp : Placed code k) (hc : ClmulSpec Sc) (hmal : MallocSpec rt Sc)
    (hres : ReserveSpecFor isaReserveSym 8 8 true rt Sc) (hSc : Sc + 96 ≤ S) : FromIterSpec rt S := by
  intro σ0 x s ps n m0 hpre
  have hS : 96 ≤ S := by omega
  have hl : Kraken.label! gPowFromIterLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hpre hS) fun st ⟨g, hA⟩ => ?_
  exact Cfg.spec2 node (fun _ => Hp σ0 m0) (fact rt σ0 x s ps n m0) (μ n)
    (fun j g st hA => cut_step hp hc hmal hres hSc hpre j g st hA) (j := 0) hA

end

end

#guard_axioms from_iter_spec

end ProverAsm.Layout.X64.GPowInit.FromIter
