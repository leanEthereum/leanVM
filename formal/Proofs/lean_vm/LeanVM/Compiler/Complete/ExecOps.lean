/-
  LeanVM.Compiler.Complete.ExecOps

  The tracked walk through a placed instruction (`PStmt.op`), from A1's `OpTrackedStmt`.
-/

module

public import LeanVM.Compiler.Complete.ExecFin

/-!
# A placed instruction, tracked

The walk's invariant carries through one placed instruction and the core atoms it computes.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

namespace IW

variable {X : IW}

theorem lead_split : ∀ cs : List Stmt, ∃ rest, cs = (IW.leadAtoms cs).map Stmt.atom ++ rest
  | [] => ⟨[], rfl⟩
  | .atom a :: cs => by
      obtain ⟨rest, h⟩ := lead_split cs
      exact ⟨rest, by simp only [leadAtoms, List.map_cons, List.cons_append, ← h]⟩
  | .ite .. :: cs => ⟨_, rfl⟩
  | .match_ .. :: cs => ⟨_, rfl⟩
  | .call .. :: cs => ⟨_, rfl⟩
  | .callIf .. :: cs => ⟨_, rfl⟩
  | .dispatch .. :: cs => ⟨_, rfl⟩
  | .ret _ :: cs => ⟨_, rfl⟩

theorem PathK.atoms {en : List Ev} {as : List Atom} {cs : List Stmt} {K : List Ev}
    (h : X.PathK en (as.map Stmt.atom ++ cs) K) : X.PathK (en ++ as.map .atom) cs K := by
  unfold PathK at h ⊢
  rw [walk_atoms] at h
  cases hw : walk X.σ cs with
  | fall E => rw [hw] at h; simpa [Out.pre, List.append_assoc] using h
  | ret E vs => rw [hw] at h; simpa [Out.pre, List.append_assoc] using h
  | stuck => rw [hw] at h; exact h

theorem PathK.lead {en : List Ev} {cs : List Stmt} {K : List Ev} (h : X.PathK en cs K) :
    en ++ (IW.leadAtoms cs).map .atom <+: X.es := by
  obtain ⟨rest, hr⟩ := lead_split cs
  rw [hr] at h
  have h' := h.atoms
  unfold PathK at h'
  split at h'
  · rename_i E _
    exact ⟨E ++ K, by rw [← h']; simp⟩
  · rename_i E _ _
    exact ⟨E, by rw [← h'.1]⟩
  · exact h'.elim

theorem nxtOf_add (nb k nc : ℕ) :
    X.nxtOf nb nc + ((X.bufs.drop nb).take k).sum = X.nxtOf (nb + k) nc := by
  simp only [nxtOf, List.take_add, List.sum_append]
  omega

variable (X)

theorem ts_op (hX : X.Ok) (hop : OpTrackedStmt) (ck : List (Opcode → ℕ)) (fin : Track → Prop)
    (kret khalt : Prop)
    (h : List LHint) (o : LOp) : X.TS ck fin kret khalt (.op h o) := by
  intro pos exit cs csk csk' st st' next kj en nb nc a K Fpost hat hc hcpl hkb hcur hA hp hpr
    hlen hF1 hF2 hex hsl _
  have hat' : (blockOps X.pf.fn.body 0)[pos]? = some o := (codeAt_cons.mp hat).1
  obtain ⟨hlf, -⟩ := look_stmt (.op h o) pos exit csk st st' csk' hc hp.ns
  obtain ⟨-, -, E, -, hb⟩ := hlf rfl
  have hpairs : X.PairsAt pos nb := hpr.take
  have hnxt : IW.bufsOf (hintsAt X.cx pos) ≠ [] → X.nxtOf nb nc = X.I.cur + (X.bufs.take nb).sum := by
    intro hne
    exact nxtOf_nil (hA.take_nil fun r => hne (by simpa [pbS, bufsAt] using (hb.2 r).1)) nb
  obtain ⟨as, rfl, T⟩ := hop X hX h o pos exit csk csk' st st' hc (fun e => hex e ⟨h, o, rfl⟩) hat' _ _
    hcpl.2 hcpl.1 (hkb _) (fun e x first dst ho => hsl e h x first dst (by rw [ho])) en nb
      (X.nxtOf nb nc) a hA.inv hp.lead hpairs hnxt
  obtain ⟨as0, rfl⟩ := hcur
  have hpk := hp.atoms
  have hres : st.res = true → st'.res = true := fun r => (hb.2 r).2
  refine T.mono (fun a' h' => ?_) (fun d f a' h' => ?_) (fun _ h => h.elim) (fun _ h => h.elim)
  · refine ⟨rfl, ⟨as0 ++ as, by simp [opsS]⟩, en ++ as.map .atom, nc, ⟨?_, ?_, ?_, hA.lastU⟩, hpk, h'.1⟩
    · rw [← nxtOf_add]; exact h'.2
    · rw [calls_atomsEv]; exact hA.calls
    · exact fun h => hres (hA.res h)
  · refine ⟨rfl, en ++ as.map .atom, nc, ⟨?_, ?_, ?_, hA.lastU⟩, hpk, h'.1⟩
    · rw [← nxtOf_add]; exact h'.2
    · rw [calls_atomsEv]; exact hA.calls
    · exact fun h => hres (hA.res h)


end IW

end
end LeanVM.Compiler.Complete
