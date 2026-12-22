module

public import ProverAsm.Bus.X64.Sort.IpnP.Rev
public import ProverAsm.Heavy

/-!
# `ipnsort<(usize, Placement)>`'s contract

`ipnsort_spec`: given its `quicksort`'s contract for limits up to `127` with the same stack, the ingested code placed on
the host meets `IpnsortSpec`. The cuts as a table (`node`, `fact`), each step strictly decreasing `μ`: `c0`, then the
scan by its element `i` (ghost 20), then `fin`, then the reverse by its offset `24 k` (ghost 24).
-/

namespace ProverAsm.Bus.X64.Sort.IpnP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure0

set_option Elab.async false

@[expose] public section

/-- The cuts after the entry. -/
def node : Nat → Cut2
  | 0 => c0 24 | 1 => scanCut true | 2 => scanCut false | 3 => fin | _ => rv

/-- The measure. -/
def μ : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, _, _ => 2 ^ 70
  | 1, g, _ | 2, g, _ => 2 ^ 69 + (2 ^ 64 - (g 20).toNat)
  | 3, _, _ => 2 ^ 65
  | _, g, _ => 2 ^ 64 - (g 24).toNat

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- The cuts' facts. -/
def fact (rt : Runtime) (σ : RtState) (xs : List T) (m0 : MachineData) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PC0 elem rt σ xs m0 | 1 => PScan elem rt σ xs m0 true | 2 => PScan elem rt σ xs m0 false
  | 3 => PFin elem rt σ xs m0
  | _ => PRv rt σ xs m0

/-- The scan's node. -/
def scanNode : Bool → Nat
  | true => 1
  | false => 2

omit [Host] in
theorem scan_node (down : Bool) : node (scanNode down) = scanCut down ∧
    fact rt σ xs m0 (scanNode down) = PScan elem rt σ xs m0 down := by cases down <;> exact ⟨rfl, rfl⟩

omit [Host] in
theorem μ_scan (down : Bool) (g : Nat → BitVec 64) (d : MachineData) :
    μ (scanNode down) g d = 2 ^ 69 + (2 ^ 64 - (g 20).toNat) := by cases down <;> rfl

/-- **Each cut's step.** -/
theorem cut_step (hq : QuicksortSpec quicksortLabel rt S TripleAt 24 elem.Le 127) (hp : Placed code k)
    (hpre : Pre elem rt S σ xs m0) (n : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : AtP 24 k S xs m0 (node n) (fact rt σ xs m0 n) g st) :
    Eventually (step1 Host.exe) (fun st' => DoneP elem rt S σ xs m0 st' ∨ ∃ n' g',
      AtP 24 k S xs m0 (node n') (fact rt σ xs m0 n') g' st' ∧ μ n' g' st'.data < μ n g st.data) st := by
  have h20 : ∀ g' : Nat → BitVec 64, (g' 20).toNat < 2 ^ 64 := fun g' => (g' 20).isLt
  have h24 : ∀ g' : Nat → BitVec 64, (g' 24).toNat < 2 ^ 64 := fun g' => (g' 24).isLt
  have scan : ∀ down, AtP 24 k S xs m0 (scanCut down) (PScan elem rt σ xs m0 down) g st →
      Eventually (step1 Host.exe) (fun st' => DoneP elem rt S σ xs m0 st' ∨ ∃ n' g',
        AtP 24 k S xs m0 (node n') (fact rt σ xs m0 n') g' st' ∧
          μ n' g' st'.data < 2 ^ 69 + (2 ^ 64 - (g 20).toNat)) st := fun down hA =>
    Eventually.mono (scan_step (K := elem) (C := scanCode) hq hp hpre hA) fun st' h => by
      rcases h with h | ⟨g', h, hl⟩ | ⟨g', h⟩
      · exact .inl h
      · refine .inr ⟨scanNode down, g', ?_, ?_⟩
        · rw [(scan_node (rt := rt) (σ := σ) (xs := xs) (m0 := m0) down).1,
          (scan_node (rt := rt) (σ := σ) (xs := xs) (m0 := m0) down).2]; exact h
        · rw [μ_scan]; have := h20 g'; omega
      · exact .inr ⟨3, g', h, by show 2 ^ 65 < _; have := h20 g; omega⟩
  match n, hA with
  | 0, hA =>
    exact Eventually.mono (c0_step (K := elem) (C := scanCode) hp hpre hA) fun st' ⟨down, g', h⟩ => .inr ⟨scanNode down, g', by
      rw [(scan_node (rt := rt) (σ := σ) (xs := xs) (m0 := m0) down).1,
          (scan_node (rt := rt) (σ := σ) (xs := xs) (m0 := m0) down).2]; exact h, by rw [μ_scan]; show _ < 2 ^ 70; have := h20 g'; omega⟩
  | 1, hA => exact scan true hA
  | 2, hA => exact scan false hA
  | 3, hA =>
    exact Eventually.mono (fin_step hp hpre hA) fun st' h =>
      h.imp id fun ⟨g', h⟩ => ⟨4, g', h, by show 2 ^ 64 - _ < 2 ^ 65; omega⟩
  | n + 4, hA =>
    exact Eventually.mono (rv_step hp hpre hA) fun st' h =>
      h.imp id fun ⟨g', h, hl⟩ => ⟨4, g', h, by show 2 ^ 64 - _ < 2 ^ 64 - _; have := h24 g'; omega⟩

/-- **`ipnsort<(usize, Placement)>` meets its contract**, given its `quicksort`'s for limits up to `127`. -/
theorem ipnsort_spec (hp : Placed code k) (hq : QuicksortSpec quicksortLabel rt S TripleAt 24 elem.Le 127) :
    IpnsortSpec rt S := by
  intro σ xs m0 hpre
  have hl : Kraken.label! ipnsortLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step (K := elem) (C := scanCode) hp hpre) fun st ⟨g, hA⟩ => ?_
  exact Cfg.spec2 node (fun _ => Hs m0 24 xs.length) (fact rt σ xs m0) μ
    (fun n g st hA => cut_step hq hp hpre n g st hA) (j := 0) hA

end

end

#guard_axioms ipnsort_spec

end ProverAsm.Bus.X64.Sort.IpnP
