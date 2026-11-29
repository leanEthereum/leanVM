/-
  Aggregation.Guest.Bridge.AlignTrack

  The alignment read by the tree track: at an offset a frame is at, its hints' atoms are the next moves of the frame, and past a straight-line instruction the frame is at the next offset.
-/

module

public import Aggregation.Guest.Bridge.AlignSpec
public import Aggregation.Guest.Bridge.RefTrace

/-!
# The alignment and the tree track

`atPc_of_lands`: a frame at a position an offset lands at (`Lands flowAtom`: past atoms that are no flow hints, which pop nothing) is at that offset. `atPc_step`: a frame at an offset of a function whose positions `al` meet the interface (`AlignSpec`, its entry `ent` the context's) moves past the atoms its offset's hints consume, the flow ones compiling the offset's flow hints one for one, to the position its instruction steps from; past a straight-line instruction it is at the next pc, at a jump the jump's step is `JumpAtA`.
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory

public section

variable {P : Core.Program} {rd : Reader} {Is : List Inst}

/-- **A frame at a position an offset lands at is at its pc.** -/
theorem atPc_of_lands {X : AlignCtx} {ent : FnId → ℕ} {al : FnId → ℕ → Option (List Stmt)} {e : Ent}
    (hent : ent e.I.t.name = X.entry) {o : ℕ} {p : List Stmt} (hp : e.pos = p) (hl : Lands flowAtom (al e.I.t.name) o p) :
    AtPc ent al e (X.entry + o) := by
  obtain ⟨p', ⟨as, has, rfl⟩, ho⟩ := hl
  exact ⟨o, by rw [hent], p', ho, as, fun a ha ↦ flowAtom_pops (has a ha), hp⟩

/-- **A frame at an aligned offset**: it moves past its offset's hints' atoms (the flow ones
compiling the offset's flow hints one for one) to the position its instruction steps from; past a
straight-line instruction it is at the next pc, at a jump the jump steps as `JumpAtA` says. -/
theorem atPc_step {X : AlignCtx} {body : List Stmt} {code : List OffsetInstruction}
    {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} {al : ℕ → Option (List Stmt)} (hs : AlignSpec X body code d al)
    {ent : FnId → ℕ} {alF : FnId → ℕ → Option (List Stmt)} {e : Ent} {pc : ℕ}
    (hent : ent e.I.t.name = X.entry) (hal : alF e.I.t.name = al)
    (hat : AtPc ent alF e pc) (done : List Pop) (st : List Ent) :
    ∃ off ins, ∃ as : List Atom, ∃ p : List Stmt, pc = X.entry + off ∧ code[off]? = some ins ∧
      (∃ bs : List Atom, e.pos = bs.map Stmt.atom ++ p) ∧
      List.Forall₂ (Pairs X) (as.filter flowAtom) (((d.2.2.lookup pc).getD []).filter isaFlowHint) ∧
      ∃ e', Relation.ReflTransGen (Move P rd Is) (done, e :: st)
        (done ++ as.flatMap (fun a ↦ a.pops rd e.σ), e' :: st) ∧ e'.I = e.I ∧ e'.fn = e.fn ∧ e'.pos = p ∧
        e'.nb = e.nb ∧ ((∀ oc od of, ins ≠ .jump oc od of) → AtPc ent alF e' (pc + 1)) ∧
        ∀ oc od of, ins = .jump oc od of → JumpAtA X body al off oc od of p := by
  obtain ⟨off, hpc, p0, hal', as0, hpops, hpos0⟩ := hat
  rw [hal] at hal'
  rw [hent] at hpc
  obtain ⟨ins, as, p, hins, hpos, hpair, hcase⟩ := hs.step hal'
  obtain ⟨e', hm, hI, hfn, hp, hnb⟩ := moves_atoms (P := P) (rd := rd) (Is := Is) (as0 ++ as) (done := done)
    (st := st) (ps := p) (by rw [hpos0, hpos, List.map_append, List.append_assoc])
  have h0 : as0.flatMap (fun a ↦ a.pops rd e.σ) = [] :=
    List.flatMap_eq_nil_iff.mpr fun a ha ↦ hpops a ha rd e.σ
  rw [List.flatMap_append, h0, List.nil_append] at hm
  refine ⟨off, ins, as, p, hpc, hins, ⟨as0 ++ as, by rw [hpos0, hpos, List.map_append, List.append_assoc]⟩,
    by rw [hpc]; exact hpair, e', hm, hI, hfn, hp, hnb, fun hnj ↦ ?_, fun oc od of hj ↦ ?_⟩
  · rcases hcase with ⟨-, hl⟩ | ⟨oc, od, of, rfl, -⟩
    · rw [hpc, Nat.add_assoc]
      exact atPc_of_lands (by rw [hI, hent]) hp (by rw [hI, hal]; exact hl)
    · exact absurd rfl (hnj oc od of)
  · rcases hcase with ⟨hnj, -⟩ | ⟨oc', od', of', heq, hj'⟩
    · exact absurd hj (hnj oc od of)
    · rw [hj] at heq
      simp only [OffsetInstruction.jump.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact hj'

end

end LeanVM.Guest.Bridge
