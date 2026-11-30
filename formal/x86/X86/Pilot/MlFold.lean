module

public import X86.Pilot.MlFoldTurn

/-!
# Pilot: `multilinear::fold`, a table's lowest row variable bound at a challenge

`fold(table, width, challenge)` (`crates/stable_prover/primitives/src/multilinear.rs`): `Vec::with_capacity(n / 2)`
(`malloc`, the block's facts `Body`), `n % (2 width)` by a `DIV` (`MlFoldDiv`), then per pair of rows the row of
`lo + t (lo + hi)` (`MlFoldTurn`, the product `LayerMulAdd.mulE` by `MlFoldMul`), the vector returned in `out`
(`MlFoldRet`). `reserve`'s call is never reached: the capacity always holds another row (`MlFoldOuter`).
-/

namespace X86.Pilot.MlFold

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Multilinear_fold

@[expose] public section

section
variable [AllocModel] [XHost]

/-- The return's condition. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- **A row**: the outer head with `p + 1`, or the return's start. -/
theorem outer_turn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {blk : BitVec 64} {p : Nat}
    {st : MachineState} (hH : OH k m blk p st) :
    Eventually (stepX) (fun st' => OH k m blk (p + 1) st' ∨ AtR k m blk st') st :=
  Eventually.bind (outer hp hpre hH) fun st1 h1 =>
    Sym.loop (Q := fun st => OH k m blk (p + 1) st ∨ AtR k m blk st)
      (fun n st => ∃ j, n = wOf m - j ∧ IH k m blk p j st)
      (fun _ st ⟨j, hn, hI⟩ => Eventually.mono (inner hp hpre hI) fun st' h =>
        h.elim (fun h => .inr ⟨wOf m - (j + 1), by have := hI.jlt; omega, j + 1, rfl, h⟩) .inl)
      ⟨0, rfl, h1⟩

/-- **The contract**: placed anywhere, given `malloc`'s with a nonnull result, `fold` returns the folded table in a
new vector. -/
theorem spec {k : Nat} (hp : Placed code k) (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hmal hpre) fun st1 ⟨blk, h29⟩ => ?_
  refine Eventually.bind (mid29 hp hpre h29) fun st2 h48 => ?_
  refine Eventually.bind (mid48 hp hpre h48) fun st3 h3 => ?_
  rcases h3 with hR | hO
  · exact ret hp hpre hR
  · refine Eventually.bind (Sym.loop (Q := AtR k m blk) (fun n st => ∃ p, n = pairsOf m - p ∧ OH k m blk p st)
      (fun _ st ⟨p, hn, hO⟩ => Eventually.mono (outer_turn hp hpre hO) fun st' h =>
        h.elim (fun h => .inr ⟨pairsOf m - (p + 1), by have := hO.lp.lt; omega, p + 1, rfl, h⟩) .inl)
      ⟨0, rfl, hO⟩) fun st4 h4 => ret hp hpre h4

end

end

end X86.Pilot.MlFold
