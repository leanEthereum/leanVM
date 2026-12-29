module

public import ProverAsm.Bus.X64.Sort.IpnP.Rev
public import ProverAsm.Bus.X64.Sort.IpnKey.Table
public import ProverAsm.Heavy

/-!
# `ipnsort<(usize, Placement)>`'s contract

`ipnsort_specS`: given its `quicksort`'s contract for limits up to `127` with the same stack, the ingested code placed
on the host meets `IpnsortSpec`, a run ending at its return or where the `quicksort`'s may (`Stp`); `ipnsort_spec` is
the contract with a stop entry. The cuts are `IpnKey`'s table, the reverse's after `fin`: `rv` by its offset `24 k`
(ghost 24). `IpnP.Closed` has the `quicksort`'s contract from the placed code.
-/

namespace ProverAsm.Bus.X64.Sort.IpnP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure0

set_option Elab.async false

@[expose] public section

/-- The reverse's cut. -/
def tail : Nat → Cut2 := fun _ => rv

/-- The reverse's measure, by its offset `24 k`. -/
def tμ : Nat → (Nat → BitVec 64) → MachineData → Nat := fun _ g _ => 2 ^ 64 - (g 24).toNat

/-- The reverse's facts. -/
def tfact (rt : Runtime) (σ : RtState) (xs : List T) (m0 : MachineData) : Nat → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ => PRv rt σ xs m0

section
variable [Host] {Stp : MachineState → Prop} {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List T}
  {m0 : MachineData}

/-- **Each cut's step.** -/
theorem cut_step (hq : QuicksortS Stp quicksortLabel rt S TripleAt 24 elem.Le 127) (hp : Placed code k)
    (hpre : Pre elem rt S σ xs m0) (n : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : AtP elem k S xs m0 (node elem tail n) (fact elem rt σ xs m0 (tfact rt σ xs m0) n) g st) :
    Eventually (step1 Host.exe) (NextS Stp elem k S rt σ xs m0 tail (tfact rt σ xs m0) tμ (μ tμ n g st.data)) st := by
  have h24 : ∀ g' : Nat → BitVec 64, (g' 24).toNat < 2 ^ 64 := fun g' => (g' 24).isLt
  match n, hA with
  | 0, hA | 1, hA | 2, hA => exact scan_cut_step (C := elem) (Cd := scanCode) hq hp hpre (Nat.zero_le S) (by decide) hA
  | 3, hA =>
    exact Eventually.mono (fin_step hp hpre hA) fun st' h =>
      h.imp id fun ⟨g', h⟩ => ⟨4, g', h, by show 2 ^ 64 - _ < 2 ^ 65; omega⟩
  | n + 4, hA =>
    exact Eventually.mono (rv_step hp hpre hA) fun st' h =>
      h.imp id fun ⟨g', h, hl⟩ => ⟨4, g', h, by show 2 ^ 64 - _ < 2 ^ 64 - _; have := h24 g'; omega⟩

/-- **`ipnsort<(usize, Placement)>` meets its contract**, given its `quicksort`'s for limits up to `127`, a run ending
at its return or where the `quicksort`'s may. -/
theorem ipnsort_specS (hp : Placed code k) (hq : QuicksortS Stp quicksortLabel rt S TripleAt 24 elem.Le 127) :
    IpnsortS Stp rt S := by
  intro σ xs m0 hpre
  have hl : Kraken.label! ipnsortLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  exact table_spec (Cd := scanCode) hp hpre (Nat.zero_le S) (cut_step hq hp hpre)

/-- **`ipnsort<(usize, Placement)>` meets its contract**, given its `quicksort`'s for limits up to `127`. -/
theorem ipnsort_spec (hp : Placed code k) (hq : QuicksortSpec quicksortLabel rt S TripleAt 24 elem.Le 127) :
    IpnsortSpec rt S :=
  ipnsort_specS hp hq

end

end

#guard_axioms ipnsort_spec

end ProverAsm.Bus.X64.Sort.IpnP
