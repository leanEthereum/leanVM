module

public import ProverAsm.Bus.X64.LayoutTables.Tables.A.Entry
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.A.Cuts

/-!
# `tables`' phase A: `"cnt_bc"`'s `malloc(6)`

From `aE` the code calls `malloc(6)` (`aE_step`); a null block ends at `raw_vec::handle_error`, a stop entry, and a
block is region 53 of `aB0` (`aM0_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

sym_walk wAE := run code jt cutsA aE.i aE.S

theorem aE_regs : wAE.S0.reg .rsp = some (.ptr 0 0) ∧ wAE.S0.reg .rdi = some (.lit 6) := by decide +kernel

theorem aE_call : callOk2 [] [(.rax, 103)] [] aE aM0 aE.rs.length wAE.S0 [(0, 0, 2064)] [] [] = true := by
  decide +kernel

theorem aE_cov : (aE.dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [(.rax, 103)] []) aE aM0 aE.rs.length) =
    true := by
  decide +kernel

sym_walk wAM0 := run code jt cutsA aM0.i aM0.S

theorem aM0_edge : edgeOk2 [] aM0 aB0 aM0.rs.length wAM0.S1 [] = true := by decide +kernel

theorem aM0_within : writesWithin wAM0.S1 [] = true := by decide +kernel

/-- The cuts of phase A's start: standard, before the result's buffer, A's label regions, born region 6 only. -/
theorem aStart_std : (Std0 aE && Std0 aM0 && Std0 aB0 && LabsOk aE && LabsOk aM0 && BornG aE && BornG aM0 &&
    aE.rs.take 10 == rsGb false && aM0.rs.take 10 == rsGb false && aM0.rs == aE.rs && aM0.aliases.isEmpty &&
    aM0.bounds == alignedG && aB0.rs == aM0.rs ++ [(103, 6)] && aB0.born.contains aM0.rs.length &&
    aB0.aliases.isEmpty && aB0.bounds == alignedG && aE.born == [6] && aM0.born == [6] &&
    aM0.rs.all (fun q => decide (0 < q.2) || q == (22, 0)) && aM0.dirty.all (aB0.dirty.contains ·)) = true := by
  decide +kernel

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

omit [Host] in
/-- A cut whose born region is region 6, of no bytes: its born bytes lie in any blocks. -/
theorem born6 {c : Cut2} (hc : c.born = [6]) {buf : Bool} (hr : c.rs.take 10 = rsGb buf) (hb : buf = false)
    {g : Nat → BitVec 64} {L : List (BitVec 64 × Nat)} :
    ∀ j ∈ c.born, ∀ b sz, (c.regions g)[j]? = some (b, sz) → ∀ i < sz, InRegions L (b + BitVec.ofNat 64 i) := by
  intro j hj b sz hb' i hi
  rw [hc, List.mem_singleton] at hj
  subst hj hb
  rw [Cut.regions_get, ← List.take_append_drop 10 c.rs, hr] at hb'
  simp [rsGb, rbSize] at hb'
  omega

/-- **`malloc(6)`**, from `aE` to `aM0`. -/
theorem aE_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 aE (AFacts rt σ0 m0 { vec := false } []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 aM0 (fun g d => AMal rt σ0 m0 { vec := false } [] 103 6 g d ∧ True) g' st')
      st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wAE ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hA0 : Std0 aE = true := by decide +kernel
  have hF : AFacts rt σ0 m0 { vec := false } [] g st1.data :=
    a_leaf (c := aE) (r := { vec := false }) (r' := { vec := false }) (pad := []) (pad' := []) hpre hS
        (hA.reP (P' := fun g d => AFacts rt σ0 m0 { vec := false } [] g d ∧ True) ⟨hA.p, trivial⟩)
      hA0 hm (callOk2_within aE_call) (fun _ _ _ h => .inl h) fun _ s _ _ _ hat _ => ⟨s, ⟨fun h => absurd h (by decide),
        hat.2.1, fun i h => absurd h (by simp), fun q h => absurd h (by simp)⟩, .refl _⟩
  exact a_malloc (A := aE) (B := aM0) (r := { vec := false }) (j := 103) (sz := 6)
      (padF := fun _ => []) hmal hSr hpre hA0 (by decide +kernel) (buf := false) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA hm hpc hF
    (fun s _ => born6 (by decide +kernel) (by decide +kernel) rfl) aE_call aE_cov aE_regs.1
    (by rw [show reg st1.data .rdi = _ from hm.regs .rdi _ aE_regs.2]; rfl) (by decide)
        (fun q hq => by simp [ARecs.recs] at hq)
    (fun d2 j' h => by rcases h with rfl | rfl | rfl <;> rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => trivial)

/-- **After `malloc(6)`**: a null block ends at `raw_vec::handle_error`, a stop entry; a block is region 53 of
`aB0`. -/
theorem aM0_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 aM0 (fun g d => AMal rt σ0 m0 { vec := false } [] 103 6 g d ∧ True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 aB0 (fun g d => AFacts rt σ0 m0 { vec := false } [(g 103, 6)] g d ∧ True) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wAM0 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hnz : g 103 ≠ 0 := fun h0 => by
    have := (zero_test (.var 103) hc.1).mpr h0
    cases this
  have h := a_blk (A := aM0) (B := aB0) (r := { vec := false }) (pad := []) (j := 103) (sz := 6) hpre hS
      (by decide +kernel) (by decide +kernel) (buf := false) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel) hA hnz
    (fun s _ => born6 (by decide +kernel) (by decide +kernel) rfl) hm hpc aM0_edge aM0_within
  refine .done _ (.inr ⟨_, h.reP ?_⟩)
  have hp := h.p
  simp only [List.nil_append] at hp
  exact hp

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
