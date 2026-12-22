module

public import NativeRustcVmArm.Sumcheck.QueryOpenings.Head
public import NativeRustcVmArm.Sumcheck.QueryOpenings.InitNodes
public import NativeRustcVmArm.Sumcheck.QueryOpenings.Climb

/-! `TState::query_openings` on AArch64: read rows from the back and authenticate their leaves. -/

namespace NativeRustcVmArm.Sumcheck.QueryOpenings

open NativeRustcArm NativeRustcVmArm.Vm.TStateQueryOpenings NativeVm.Model
open NativeRustcVm.Transcript (queryCap)
open NativeRustcVm (Region)

public section

private theorem tail_run (root : RootW) (rows : RowsW) (sr : TState) :
    (do let top ← climbLevels root.height (leavesOf rows)
        require (top.all (·.digest == root.digest)); pure rows).run sr =
      tailRun root rows root.height (leavesOf rows) sr := by
  rw [tailRun, StateT.run_bind, Option.bind_eq_bind]
  generalize (climbLevels root.height (leavesOf rows)).run sr = r
  cases r with
  | none => rfl
  | some p =>
    obtain ⟨ns, u⟩ := p
    cases h : ns.all (·.digest == root.digest) <;> simp only [Option.bind_some, h, Bool.false_eq_true,
      ↓reduceIte, require] <;> rfl

variable [Host] {k : Nat}

/-- The placed routine meets the transcript's query opening contract. -/
theorem queryOpenings_spec (hp : Placed code k)
    (hins : ∀ ps, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TranscriptInsD.entryLabel) (InsDPre ps) (InsDPost ps))
    (hleaf : ∀ a q rows, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.entryLabel)
      (Keccak256WordsLeafPre a q rows) (Keccak256WordsLeafPost rows))
    (hclimb : ∀ a s ns, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TStateClimbLevel.entryLabel)
      (ClimbLevelPre a s ns) (ClimbLevelPost a s ns))
    (hmemcpy : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (a : Region) (s : TState) (Q : Array UInt64) :
    Spec (Kraken.Labels.label! entryLabel) (QueryOpeningsPre a s Q) (QueryOpeningsPost a s Q) := by
  intro m0 hpre
  rw [hp.label entry_at]
  refine head_spec hp hpre hins (fun _ hc hb hx hr ↦ reject25 hp hpre hc hb hx hr) ?_
  intro root st sr rows hrows hpc hrun
  refine Eventually.bind (initNodes_spec hp hleaf hpre hrows hpc) fun u ⟨hcu, hu, hn⟩ ↦ ?_
  have hcap : (leavesOf rows).length ≤ queryCap := by rw [leavesOf_length]; exact hu.rows.positions.1
  exact tail_spec hp hpre hclimb hmemcpy hcu hu.body hu.rows hu.digest hu.ts hn hcap hu.x19
    (hu.x20.trans (leavesOf_length rows).symm) hu.x23 hu.x27 hu.x28 hu.x29 (hrun.trans (tail_run root rows sr))

end
end NativeRustcVmArm.Sumcheck.QueryOpenings

/-- info: 'NativeRustcVmArm.Sumcheck.QueryOpenings.queryOpenings_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmArm.Sumcheck.QueryOpenings.queryOpenings_spec
