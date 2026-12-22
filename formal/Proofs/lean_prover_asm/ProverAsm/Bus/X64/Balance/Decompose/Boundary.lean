module

public import ProverAsm.Bus.X64.Balance.Decompose.Need
public import ProverAsm.Bus.X64.Balance.Forms.Facts

/-!
# `prove_balance`'s decomposition: what the part before gives at the sides loop's head

At the sides loop's head (`cD 0`) the part before (`BalanceC1`'s `PD`) gives its own facts on a snapshot
(`Forms.Snap`): `X` on some `σS`, `dS`, `gS`, and what changed since. When `X` gives `DecNeed`, the data, the model
and the blocks the drops free hold now (`decNeed_of_snap`): every buffer `DecStatic` reads is a block handed out
since the entry (`Held`), so it is neither the stack below the pushes, which the runtime did not own and which was
data memory at the entry, nor the runtime's memory, and `Snap` changed none of its bytes (`blkKept_of_snap`). The
transcript is the snapshot's.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance.Forms

@[expose] public section

section
variable {σ0 σS σ : RtState} {m0 dS d : MachineData} {S : Nat}

/-- **A block handed out since the entry, across `Snap`'s changes**: kept, none of it the runtime's. -/
theorem blkKept_of_snap (hstk : ∀ p, Below S m0 p → ¬σ0.own p ∧ ¬Unm m0 p)
    (ho : ∀ p, σ.own p → σS.own p ∨ dS.dmem.get? p = none)
    (hc : ∀ p, d.dmem.get? p ≠ dS.dmem.get? p → σS.own p ∨ dS.dmem.get? p = none ∨ Below S m0 p)
    (b : BitVec 64) : BlkKept σ0 m0 σS σ dS d b := by
  intro k _ ⟨hm, _, hnew⟩ i hi
  have hmS : dS.dmem.get? (b + BitVec.ofNat 64 i) ≠ none := fun h => by
    have := hm i hi
    rw [h] at this
    cases this
  refine ⟨Classical.byContradiction fun hne => ?_, fun hown => ?_⟩
  · rcases hc _ hne with h | h | h
    · exact (hnew i hi).2 h
    · exact hmS h
    · obtain ⟨h1, h2⟩ := hstk _ h
      exact (hnew i hi).1.elim h1 h2
  · rcases ho _ hown with h | h
    · exact (hnew i hi).2 h
    · exact hmS h

end

/-- **What the part before gives at the sides loop's head**: when its facts `X` give `DecNeed`, the model, the data
and the blocks the drops free hold now, the transcript on the snapshot. `hstk`: the stack below the pushes was data
memory at the entry and not the runtime's (`RtPre`). -/
theorem decNeed_of_snap [Kraken.Labels] {a : BalanceArgs} {σ0 σ : RtState} {m0 d : MachineData} {S : Nat}
    {X : XFacts} {g : Nat → BitVec 64} {L : List (BitVec 64 × Nat)}
    (hX : ∀ g σ (md : MachineData), X g σ md.dmem → DecNeed a σ0 m0 σ g md)
    (hstk : ∀ p, Below S m0 p → ¬σ0.own p ∧ ¬Unm m0 p) (h : Snap X S m0 σ g d.dmem L) :
    ∃ w beta zeta sp bytes, DecModel a w beta zeta sp bytes ∧ DecStatic a σ0 m0 w beta zeta σ g d ∧
      DecLive σ0 m0 σ g d ∧ ∃ (σS : RtState) (gS : Nat → BitVec 64) (dS : MachineData),
        DecTranscript a σ0 m0 sp bytes σS gS dS ∧
        (∀ j, XGhost j → gS j = g j) ∧ KeepsLive σS σ ∧ Kept dS.dmem d.dmem ∧
        (∀ p, σ.own p → σS.own p ∨ dS.dmem.get? p = none) ∧
        ∀ p, d.dmem.get? p ≠ dS.dmem.get? p → σS.own p ∨ dS.dmem.get? p = none ∨ Below S m0 p := by
  obtain ⟨σS, dS, gS, hXS, hg, hl, hk, ho, hc, -⟩ := h
  let mdS : MachineData := { d with dmem := dS }
  obtain ⟨w, beta, zeta, sp, bytes, hM, hS, hT, hL⟩ := hX gS σS mdS hXS
  have hb := blkKept_of_snap (σS := σS) (dS := mdS) (d := d) hstk ho hc
  have hgX : ∀ j, 37 ≤ j → j < 78 → g j = gS j := fun j h1 h2 =>
    (hg j ⟨h2, by omega, by omega, by omega⟩).symm
  refine ⟨w, beta, zeta, sp, bytes, hM, ((hS.keep hl hk fun b _ => hb b).ghosts hgX), fun j hj => ?_,
    σS, gS, mdS, hT, hg, hl, hk, ho, hc⟩
  have hjX : XGhost j := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    unfold XGhost
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨n, hn, hlv, hm, hnw, hnew⟩ := hL j hj
  rw [← hg j hjX]
  have hkb := hb (gS j) n hlv ⟨hm, hnw, hnew⟩
  exact ⟨n, hn, hl _ hlv, fun i hi => hk _ (hm i hi), hnw, fun i hi => ⟨(hnew i hi).1, (hkb i hi).2⟩⟩

end

end ProverAsm.Bus.X64.Balance.Decompose
