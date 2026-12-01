module

public import X86.Pilot.NC18Lane4

/-!
# Pilot: `build_leaves`' pool task (`New_call_18`)

The task of `build_leaves`' `map_collect` (`crates/stable_prover/lean_vm_core/src/leaf.rs`) over its range `lo..hi`:
row `k` is `at(8k).leaves(cols, 8k - offset)` for a block of eight rows or more, else lane by lane
`at(8k + e).leaves(cols, 8k + e - offset)[0]` below `len` and `ONE` past it, `at` `partition_point` as `core` runs
it. The contract (`spec`, `NC18Model`): every row of the range holds `rowW`, `Formula::leaves`' contract given.
Loops: the rows (`rowSpec`), the two searches (`srchStep`, `srch2Step`), the lanes (`laneSpec`).
-/

namespace X86.Pilot.NC18

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Turn X86.Pilot.NC18Call X86.Pilot.NC18Disp X86.Pilot.NC18After
open X86.Pilot.NC18Lane X86.Pilot.NC18LaneHead X86.Pilot.NC18Lane2 X86.Pilot.NC18Lane3 X86.Pilot.NC18Lane4

@[expose] public section

variable [XHostV]

/-- **A lane**: to lane `j + 1`, or the row out. -/
theorem laneSpec {k : Nat} (hp : Placed code k)
    (hlv : Spec (Labels.label leavesL) LeavesModel.Pre LeavesModel.Post) {m : MachineData} (hpre : Pre m)
    {r j : Nat} (st : MachineState) (hL : Lane k m r j st) :
    Eventually (stepX) (fun st' => Lane k m r (j + 1) st' ∨ (Ret m st' ∨ Row k m (r + 1) st')) st := by
  refine Eventually.bind (laneStep hp hpre st hL) fun st1 h1 => ?_
  have tail : ∀ st2, Last2 k m r j st2 →
      Eventually (stepX) (fun st' => Lane k m r (j + 1) st' ∨ (Ret m st' ∨ Row k m (r + 1) st')) st2 :=
    fun st2 h2 => Eventually.bind (last2Step hp hpre st2 h2) fun st3 h3 =>
      Eventually.bind (disp2Step hp hlv hpre st3 h3) fun st4 h4 => after2Step hp hpre st4 h4
  rcases h1 with h | h | h | h
  · exact .done _ (.inl h)
  · exact .done _ (.inr h)
  · refine Eventually.bind (Sym.loop (Q := Last2 k m r j) (fun n st => ∃ b s, n = s ∧ Srch2 k m r j b s st)
      (fun _ st ⟨b, s, hn, hS⟩ => Eventually.mono (srch2Step hp hpre st hS) fun st' h =>
        h.elim (fun ⟨b', s', hS', hlt⟩ => .inr ⟨s', by omega, b', s', rfl, hS'⟩) .inl) ⟨0, nF m, rfl, h⟩) tail
  · exact tail st1 h

/-- **A row**: to row `r + 1`'s head, or the return. -/
theorem rowSpec {k : Nat} (hp : Placed code k)
    (hlv : Spec (Labels.label leavesL) LeavesModel.Pre LeavesModel.Post) {m : MachineData} (hpre : Pre m)
    {r : Nat} (st : MachineState) (hR : Row k m r st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ Row k m (r + 1) st') st := by
  refine Eventually.bind (rowStep hp hpre st hR) fun st1 h1 => ?_
  have hlast : Eventually (stepX) (Last k m r) st1 := by
    rcases h1 with hS | hL
    · exact Sym.loop (Q := Last k m r) (fun n st => ∃ b s, n = s ∧ Srch k m r b s st)
        (fun _ st ⟨b, s, hn, hS⟩ => Eventually.mono (srchStep hp hpre st hS) fun st' h =>
          h.elim (fun ⟨b', s', hS', hlt⟩ => .inr ⟨s', by omega, b', s', rfl, hS'⟩) .inl) ⟨0, nF m, rfl, hS⟩
    · exact .done _ hL
  refine Eventually.bind hlast fun st2 h2 => Eventually.bind (lastStep hp hpre st2 h2) fun st3 h3 => ?_
  refine Eventually.bind (dispStep hp hlv hpre st3 h3) fun st4 h4 => ?_
  rcases h4 with hA | hL
  · exact after1Step hp hpre st4 hA
  · exact Sym.loop (Q := fun st' => Ret m st' ∨ Row k m (r + 1) st') (fun n st => ∃ j, n = 8 - j ∧ Lane k m r j st)
      (fun _ st ⟨j, hn, hL⟩ => Eventually.mono (laneSpec hp hlv hpre st hL) fun st' h =>
        h.elim (fun h' => .inr ⟨8 - (j + 1), by have := h'.j8; omega, j + 1, rfl, h'⟩) .inl) ⟨0, rfl, hL⟩

/-- **The contract**, `Formula::leaves`' given: placed anywhere, the task writes every row of its range. -/
theorem spec {k : Nat} (hp : Placed code k) (hlv : Spec (Labels.label leavesL) LeavesModel.Pre LeavesModel.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st h => ?_
  rcases h with hR | hRow
  · exact .done _ hR
  · exact Sym.loop (Q := Ret m) (fun n st => ∃ r, n = hiN m - r ∧ Row k m r st)
      (fun _ st ⟨r, hn, hR⟩ => Eventually.mono (rowSpec hp hlv hpre st hR) fun st' h =>
        h.elim .inl fun h' => .inr ⟨hiN m - (r + 1), by have := hR.fx.lt; omega, r + 1, rfl, h'⟩) ⟨loN m, rfl, hRow⟩

end

end X86.Pilot.NC18
