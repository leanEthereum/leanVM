module

public import X86.Pilot.STETurnC3

/-!
# Pilot: `aggregation::hints::Hints::extend`

`extend(&mut self, other: &mut Hints)` (`crates/aggregation/src/hints.rs`): `entry` (`w0`), then each turn `turnA`
(`w15` and `Hints::stream`), `turnB` (`w20`: `grow_amortized` and `turn53`, or straight to the copy, or the empty
append), `turn30` (`memcpy`), `turn38` (the lengths). `spec`: `STE.Pre` to `STE.Post` given the callees' contracts.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Model X86.Pilot.STHPush X86.Code.F.Extend_1a6ad599

@[expose] public section

variable [AllocModel] [XHostV] {K : Nat} {o : BitVec 64} {hs os : List Strm}

/-- **`Hints::extend`'s contract**, given `Hints::stream`'s, `grow_amortized`'s (verifier's copy, succeeding) and
`memcpy`'s: a window of at least 344 bytes, a nonempty registry. -/
theorem spec (hsz : 0 < size) (hK : 344 ≤ K) {k : Nat} (hp' : Placed code k)
    (hstr : Spec (Labels.label stL) STStream.Pre STStream.Post)
    (hga : Spec (Labels.label gaL) GrowAmortized.PreNN GrowAmortized.PostNN)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    Spec (Host.addrOf k) (Pre K o hs os) (Post K o hs os) := by
  intro m hpre
  refine (entry hsz hK hp' hpre).bind fun st0 h0 => ?_
  rcases h0 with h0 | h0
  · exact .done _ h0
  refine Sym.loop (Q := Ret K o hs os m) (fun n st => ∃ t, n = os.length - t ∧ Inv K o hs os k m t st)
    (fun n st ⟨t, hn, hI⟩ => ?_) ⟨0, rfl, h0⟩
  have fin : ∀ st', Done K o hs os k m t st' →
      Ret K o hs os m st' ∨ ∃ n' < n, ∃ t', n' = os.length - t' ∧ Inv K o hs os k m t' st' := fun st' h => by
    rcases h with h | h
    · exact .inl h
    · exact .inr ⟨os.length - (t + 1), by have := hI.lt; omega, t + 1, rfl, h⟩
  refine (turnA hsz hK hp' hstr hpre hI).bind fun st1 ⟨i, hA⟩ => ?_
  refine (turnB hsz hK hp' hga hpre hA).bind fun st2 h2 => ?_
  rcases h2 with h2 | h2 | h2
  · exact .done _ (fin _ h2)
  · exact (turn53 hsz hK hp' hpre h2).bind fun st3 h3 => (turn30 hsz hK hp' hmc hpre h3).bind fun st4 h4 =>
      (turn38 hsz hK hp' hpre h4).mono fin
  · exact (turn30 hsz hK hp' hmc hpre h2).bind fun st4 h4 => (turn38 hsz hK hp' hpre h4).mono fin

end

end X86.Pilot.STE
