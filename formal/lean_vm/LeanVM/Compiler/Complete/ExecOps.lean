/-
  LeanVM.Compiler.Complete.ExecOps

  The tracked walk through a placed instruction (`PStmt.op`), from A1's `OpTrackedStmt`.
-/

module

public import LeanVM.Compiler.Complete.ExecBlock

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
    hlen hF1 hF2 hex hsl
  have hat' : (blockOps X.pf.fn.body 0)[pos]? = some o := (codeAt_cons.mp hat).1
  obtain ⟨hlf, -⟩ := look_stmt (.op h o) pos exit csk st st' csk' hc hp.ns
  obtain ⟨-, E, -, hb⟩ := hlf rfl
  have hpairs : X.PairsAt pos nb := hpr.take
  have hnxt : IW.bufsOf (hintsAt X.cx pos) ≠ [] → X.nxtOf nb nc = X.I.cur + (X.bufs.take nb).sum := by
    intro hne
    have hnc : nc = 0 := by
      by_contra hn
      have := (hb.2 (hA.res (by omega))).1
      exact hne (by simpa [pbS, bufsAt] using this)
    subst hnc
    simp [nxtOf]
  obtain ⟨as, rfl, T⟩ := hop X hX h o pos exit csk csk' st st' hc (fun e => hex e ⟨h, o, rfl⟩) hat' _ _
    hcpl (hkb _) (fun e x first dst ho => hsl e h x first dst (by rw [ho])) en nb (X.nxtOf nb nc) a hA.inv hp.lead hpairs hnxt
  obtain ⟨as0, rfl⟩ := hcur
  have hpk := hp.atoms
  have hres : st.res = true → st'.res = true := fun r => (hb.2 r).2
  refine T.mono (fun a' h' => ?_) (fun d f a' h' => ?_) (fun _ h => h.elim) (fun _ h => h.elim)
  · refine ⟨rfl, ⟨as0 ++ as, by simp [opsS]⟩, en ++ as.map .atom, nc, ⟨?_, ?_, ?_⟩, hpk, h'.1⟩
    · rw [← nxtOf_add]; exact h'.2
    · rw [calls_atomsEv]; exact hA.calls
    · exact fun h => hres (hA.res h)
  · refine ⟨rfl, en ++ as.map .atom, nc, ⟨?_, ?_, ?_⟩, hpk, h'.1⟩
    · rw [← nxtOf_add]; exact h'.2
    · rw [calls_atomsEv]; exact hA.calls
    · exact fun h => hres (hA.res h)

/-- **The instance's run done**: every event entered, every `HeapBuf` hint fired, its returned
values' cells written. -/
def Fin (X : IW) (a : Track) : Prop :=
  ∃ nc st, X.At X.es X.bufs.length nc st a ∧ cellsIn X.cx st X.vs = true

theorem ts_ret (hX : X.Ok) (hH : HeadTrackedStmt) (hJ : JumpTrackedStmt) (ck : List (Opcode → ℕ))
    (kret khalt : Prop) (hret : kret → ∃ rpc rfp, retRegs X.L (addressOfIndex X.fp) =
      some ⟨g ^ rpc, g ^ rfp⟩ ∧ rpc < X.C.ops.size ∧ rfp < maxCells) (hh : List LHint) (one : Cell) :
    X.TS ck X.Fin kret khalt (.ret hh one) := by
  intro pos exit cs csk csk' st st' next kj en nb nc a K Fpost hat hc hcpl hkb hcur hA hp hpr
    hlen hF1 hF2 hex hsl
  have hat' : (blockOps X.pf.fn.body 0)[pos]? = some (.jump one 0 1) := (codeAt_cons.mp hat).1
  obtain ⟨hpos, -⟩ := hX.code hat'
  obtain ⟨-, hlr⟩ := look_stmt (.ret hh one) pos exit csk st st' csk' hc hp.ns
  obtain ⟨E0, vs0, hw0, hcq⟩ := hlr rfl
  have hFp : Fpost = [] := hF2 rfl
  simp only [chkS] at hc
  split at hc
  · next st1 vs rest h1 =>
    split at hc
    · next st2 h2 =>
      obtain ⟨hcnd, hc⟩ := ite_none hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hcnd
      have hop : (hintsAt X.cx pos).all opHint = true := by
        unfold fireH at h2
        have := (ite_none h2).1
        simpa using this
      have hnxt : IW.bufsOf (hintsAt X.cx pos) ≠ [] → X.nxtOf nb nc = X.I.cur + (X.bufs.take nb).sum := by
        intro hne
        have hnc : nc = 0 := by
          by_contra hn
          exact hne (by simpa [pbS, bufsAt] using hcq.2 (hA.res (by omega)))
        subst hnc
        simp [nxtOf]
      obtain ⟨as, a2, rfl, hhint, hg2, hI2⟩ := hH X hX pos hpos _ _ st st1 st2 h1 h2 hop en nb
        (X.nxtOf nb nc) a hA.inv hp.lead hpr.take hnxt
      have hW : ∀ c, st2.has c = true → a2.W (X.fp + c) := fun c hc => hI2.minv.S c hc
      rcases hJ X hX pos one 0 1 hat' False _ (jumpAt_reads hcpl) (fun d fv ⟨hk, hd, hf⟩ => by
          obtain ⟨rpc, rfp, hr, hb1, hb2⟩ := hret hk
          have hrr : retRegs X.L (addressOfIndex X.fp) = some ⟨d.limb 0, fv.limb 0⟩ := by
            unfold retRegs; rw [show X.L = X.Γ.L from rfl, hd, hf]; rfl
          rw [hrr, Option.some.injEq] at hr
          obtain ⟨h1, h2⟩ := Registers.mk.inj hr
          exact ⟨rpc, rfp, h1.symm, h2.symm, hb1, hb2⟩) a a2 hhint (hW _ hcnd.1.1.1.1) (hW _ hcnd.1.1.1.2) (hW _ hcnd.1.1.2) with
        ⟨hfalse, -⟩ | ⟨d, fv, pc', fp', ⟨hk, hd, hf⟩, e1, e2, hseg⟩
      · exact hfalse.elim
      · have hrr : retRegs X.L (addressOfIndex X.fp) = some ⟨d.limb 0, fv.limb 0⟩ := by
          unfold retRegs; rw [show X.L = X.Γ.L from rfl, hd, hf]; rfl
        obtain ⟨_, _, hbd⟩ := drain_bq h1
        have hpk := hp
        unfold PathK at hpk
        rw [walk_atoms, walk_ret_cons] at hpk
        simp only [Out.pre, List.append_nil] at hpk
        refine ⟨1, pc', fp', a2, hseg, hg2, Or.inr (Or.inr (Or.inl ⟨by rw [hrr, e1, e2], hk, ?_⟩))⟩
        refine ⟨nc, st2, ⟨?_, ?_, ?_⟩, by rw [← hpk.2]; exact hcnd.1.2⟩
        · have e3 : nb + (IW.bufsOf (hintsAt X.cx pos)).length = X.bufs.length := by
            simpa [hFp, pbS, bufsAt] using hlen
          rw [← hpk.1, ← e3, ← nxtOf_add]
          exact hI2
        · rw [← hpk.1, calls_atomsEv]; exact hA.calls
        · intro h
          exact ((fireH_bq h2).2 ((hbd.2 (hA.res h)).2)).2
    · cases hc
  · cases hc

end IW

end
end LeanVM.Compiler.Complete
