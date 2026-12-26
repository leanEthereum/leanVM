module

public import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Entry
public import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Out
public import ProverAsm.Heavy

/-!
# `from_iter<F192>` meets its contract

The cuts as a table (`node`, `fact`), each cut's step (`cut_step`), and `Cfg.spec2` with the measure `μ`: past the
cuts before the loop (each above every loop cut), twice the pairs left at the loop's head (ghost 28) and one less
before the reduction.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.FoldHalves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.BalanceCallees
open ProverX64V3Clmul.Bus.Closure7Closure0FromIter (code)

set_option Elab.async false

@[expose] public section

/-- The cuts after the entry. -/
def node : Nat → Cut2
  | 0 => pm | 1 => rc | 2 => hd | _ => rq

/-- The cuts' facts. -/
def fact [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (v : List E) (r : E)
    (ptr rp : BitVec 64) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PPm rt σ0 m0 v ptr | 1 => PRc rt σ0 m0 v r ptr rp | 2 => PHd rt σ0 m0 v r ptr
  | _ => PRq rt σ0 m0 v r ptr

/-- Above every loop cut's measure. -/
def big : Nat := 2 ^ 66

/-- The measure. -/
def μ : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, _, _ => big + 2 | 1, _, _ => big + 1 | 2, g, _ => 2 * (g 28).toNat + 1 | _, g, _ => 2 * (g 28).toNat

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {v : List E} {r : E} {ptr rp : BitVec 64}
  {m0 : MachineData}

/-- **Each cut's step.** -/
theorem cut_step (hp : Placed code k) (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S)
    (j : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 48 (Ou σ0 S m0) (Hp σ0 m0) (node j) (fact rt σ0 m0 v r ptr rp j) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 v r m0 st' ∨ ∃ j' g',
      At2 k m0 48 (Ou σ0 S m0) (Hp σ0 m0) (node j') (fact rt σ0 m0 v r ptr rp j') g' st' (rtRel σ0.own) ∧
        μ j' g' st'.data < μ j g st.data) st := by
  have hb : ∀ g : Nat → BitVec 64, 2 * (g 28).toNat + 1 < big := fun g => by
    have := (g 28).isLt; unfold big; omega
  match j, hA with
  | 0, hA =>
    exact Eventually.mono (pm_step hp hpre hS hA) fun st' h =>
      h.imp id fun ⟨g', h⟩ => ⟨1, g', h, by simp [μ]⟩
  | 1, hA =>
    exact Eventually.mono (rc_step hp hpre hS hA) fun st' ⟨g', h⟩ =>
      .inr ⟨2, g', h, by have := hb g'; simp only [μ]; omega⟩
  | 2, hA =>
    exact Eventually.mono (hd_step hp hpre hS hA) fun st' ⟨g', h, e⟩ =>
      .inr ⟨3, g', h, by simp only [μ, e]; omega⟩
  | j + 3, hA =>
    have hμ : μ (j + 3) g st.data = 2 * (g 28).toNat := by unfold μ; split <;> omega
    exact Eventually.mono (rq_step hp hpre hS hA) fun st' h =>
      h.imp id fun ⟨g', h, e⟩ => ⟨2, g', h, by rw [hμ]; simp only [μ]; omega⟩

/-- **`Vec<F192>::from_iter` of `prove_bytecode_share`'s fold meets `FoldHalvesSpec`**, with `malloc`'s contract
for `Sr` bytes of stack and `Sr + 48` bytes for `from_iter`. -/
theorem foldHalvesSpec (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 48 ≤ S) :
    FoldHalvesSpec rt S := by
  intro σ0 v r ptr rp m0 hpre
  have hS : 48 ≤ S := by omega
  have hl : Kraken.label! foldHalvesLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hmal hSr hpre) fun st h => ?_
  rcases h with h | ⟨g, hA⟩
  · exact .done _ h
  · exact Cfg.spec2 node (fun _ => Hp σ0 m0) (fact rt σ0 m0 v r ptr rp) μ
      (fun j g st hA => cut_step hp hpre hS j g st hA) (j := 0) hA

end

end

#guard_axioms foldHalvesSpec

end ProverAsm.Bus.X64.BalanceCallees.FoldHalves
