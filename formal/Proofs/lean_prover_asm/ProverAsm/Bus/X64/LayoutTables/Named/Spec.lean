module

public import ProverAsm.Bus.X64.LayoutTables.Named.Entry
public import ProverAsm.Bus.X64.LayoutTables.Named.Head
public import ProverAsm.Bus.X64.LayoutTables.Named.Fill
public import ProverAsm.Heavy

/-!
# `named`'s contract

The loop ends (`loop_run`, by induction on the names left): each name's cuts, `lh` to `lp`, `lk`, `lq`, `lc`,
end at the return, a stop entry, or the next name's head. With the entry and the buffer, `named_spec`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Named

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.LayoutTables.Term (Out Hp)
open ProverX64V3Clmul.Verifier.TablesClosure1

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {cs : List String}
  {ps : List (BitVec 64)} {m0 : MachineData}

/-- **A name's cuts end** at the return, a stop entry, or the next name's head. -/
theorem name_run (hp : Placed code k) (hmal : MallocSpec rt Sr) (hcpy : MemcpySpec Sr) (hSr : Sr + 80 ≤ S)
    (hpre : NamedPre rt S σ0 cs ps m0) {i : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) lh (PH rt σ0 m0 cs i) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 cs m0 st' ∨
      ∃ g', At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) lh (PH rt σ0 m0 cs (i + 1)) g' st' (rtRel σ0.own)) st := by
  have hS : 80 ≤ S := by omega
  refine Eventually.bind (lh_step hp hpre hS hA) fun st1 h1 => ?_
  rcases h1 with h | h | ⟨g1, hA1⟩
  · exact .done _ (.inl h)
  · exact .done _ (.inr h)
  refine Eventually.bind (lp_step hp hmal hSr hpre hA1) fun st2 ⟨g2, hA2⟩ => ?_
  refine Eventually.bind (lk_step hp hpre hS hA2) fun st3 h3 => ?_
  rcases h3 with h | ⟨g3, hA3⟩
  · exact .done _ (.inl h)
  refine Eventually.bind (lq_step hp hcpy hSr hpre hA3) fun st4 ⟨g4, hA4⟩ => ?_
  exact lc_step hp hpre hS hA4

/-- **The loop ends** at the return or a stop entry. -/
theorem loop_run (hp : Placed code k) (hmal : MallocSpec rt Sr) (hcpy : MemcpySpec Sr) (hSr : Sr + 80 ≤ S)
    (hpre : NamedPre rt S σ0 cs ps m0) :
    ∀ n i (g : Nat → BitVec 64) (st : MachineState), cs.length - i = n →
      At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) lh (PH rt σ0 m0 cs i) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (Done rt S σ0 cs m0) st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i g st hn hA
    have hi := hA.p.2.1.1
    refine Eventually.bind (name_run hp hmal hcpy hSr hpre hA) fun st' h => ?_
    rcases h with h | ⟨g', hA'⟩
    · exact .done _ h
    · exact ih _ (by omega) (i + 1) g' st' rfl hA'

/-- **`named` meets `NamedSpec`**, the runtime's callees needing `Sr` bytes of stack. -/
theorem named_spec (hp : Placed code k) (hlab : Kraken.label! namedLabel = Host.addrOf (k + 0))
    (hmal : MallocSpec rt Sr) (hcpy : MemcpySpec Sr) : NamedSpec rt Sr := by
  intro S σ0 cs ps hS m0 hpre
  have hSr : Sr + 80 ≤ S := hS
  rw [hlab, Nat.add_zero]
  refine Eventually.bind (entry_step hp hmal hSr hpre) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (pm_step hp hpre (by omega) hA) fun st' h => ?_
  rcases h with h | ⟨g', hA'⟩
  · exact .done _ h
  · exact loop_run hp hmal hcpy hSr hpre _ 0 g' st' rfl hA'

end

end

#guard_axioms named_spec

end ProverAsm.Bus.X64.LayoutTables.Named
