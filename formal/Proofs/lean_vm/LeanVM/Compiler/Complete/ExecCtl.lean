/-
  LeanVM.Compiler.Complete.ExecCtl

  `main`'s end run tracked (`ts_halt`).
-/

module

public import LeanVM.Compiler.Complete.ExecIteRun

/-!
# `main`'s end

`ts_halt`: the tracked run of the `SET` of the halting word and of the closing jump ends in the final registers.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

namespace IW

variable (X : IW)

/-- **`main`'s end**: the `SET` of the halting word, then the closing jump, its words the final
registers (`hfin`, from the layout). -/
theorem ts_halt (hX : X.Ok) (hH : HeadTrackedStmt) (hJ : JumpTrackedStmt) (ck : List (Opcode → ℕ))
    (kret khalt : Prop)
    (hfin : khalt → ∀ d, d = OffsetInstruction.immediateWord (X.Γ.l.pow X.Γ.l.sentinel) 0 0 →
      ∃ pcF, g ^ pcF = d.limb 0 ∧ pcF < X.C.ops.size ∧
        (⟨g ^ pcF, g ^ X.fp⟩ : Registers K) = Registers.final X.prog)
    (hnx : (X.W.core.loop X.f = true → ∀ c ∈ (calls X.es).getLast?, c.taken = false) →
      X.nxtOf X.bufs.length (calls X.es).length =
        X.I.cur + (X.I.t.total X.W.fsB - X.I.t.block X.W.fsB X.W.core.loop))
    (hrc : ∀ k (hk : k < X.vs.length), cellP X.pf.locs X.vs[k] = some (argBase + X.tf.core.params.length + k))
    (hh : List LHint) (one dest : Cell) :
    X.TS ck X.Fin kret khalt (.halt hh one dest) := by
  intro pos exit cs csk csk' st st' next kj en nb nc a K Fpost hat hc hcpl hkb hcur hA hp hpr
    hlen hF1 hF2 hex hsl _
  simp only [stmtOps, codeAt_cons] at hat
  obtain ⟨h0, h1, -⟩ := hat
  obtain ⟨hpos, -⟩ := hX.code h0
  obtain ⟨hpos1, -⟩ := hX.code h1
  obtain ⟨-, hlr⟩ := look_stmt (.halt hh one dest) pos exit csk st st' csk' hc hp.ns
  obtain ⟨E0, vs0, hw0, hcq⟩ := hlr rfl
  have hFp : Fpost = [] := hF2 rfl
  simp only [cplS] at hcpl
  obtain ⟨hset, hjmp⟩ := hcpl
  simp only [chkS] at hc
  obtain ⟨hnh, hc⟩ := ite_none hc
  have hnh1 : noHints X.cx (pos + 1) 1 = true := by revert hnh; cases noHints X.cx (pos + 1) 1 <;> simp
  split at hc
  · next st1 vs rest h1d =>
    split at hc
    · next st2 h2 =>
      obtain ⟨hcnd, hc⟩ := ite_none hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      have hcnd' : st2.has one = true ∧ cellsIn X.cx st2 vs = true := by
        revert hcnd; cases st2.has one <;> cases cellsIn X.cx st2 vs <;> cases bufsDone X.cx st2 <;> simp
      have hop : (hintsAt X.cx pos).all opHint = true := by
        unfold fireH at h2
        simpa using (ite_none h2).1
      have hnxt : IW.bufsOf (hintsAt X.cx pos) ≠ [] → X.nxtOf nb nc = X.I.cur + (X.bufs.take nb).sum := by
        intro hne
        exact nxtOf_nil (hA.take_nil fun r => hne (by simpa [pbS, bufsAt] using hcq.2 r)) nb
      obtain ⟨as, a2, rfl, hhint, hg2, hI2⟩ := hH X hX pos hpos _ _ st st1 st2 h1d h2 hop en nb
        (X.nxtOf nb nc) a hA.inv hp.lead hpr.take hnxt
      have T0 := instr_tracked X hX pos _ h0 rfl hset a a2 (a2.add (· = X.fp + dest)) hhint
        (fun op hop => by cases hop; rfl)
      have hnoh1 := hX.noHint hpos1 (by simpa using noHints_at hnh1 (i := 0) (by omega))
        (a2.add (· = X.fp + dest))
      have hW : ∀ c, st2.has c = true → (a2.add (· = X.fp + dest)).W (X.fp + c) :=
        fun c hc => Or.inl (hI2.minv.S c hc)
      have hsw : X.Γ.L.read (addressOfIndex X.fp * addressOfIndex dest) =
          some (OffsetInstruction.immediateWord (X.Γ.l.pow X.Γ.l.sentinel) 0 0) := hset
      rcases hJ X hX (pos + 1) one dest one h1 False _ (jumpAt_reads hjmp)
          (fun d fv ⟨⟨hf, hk⟩, hd, _⟩ => by
            obtain ⟨pcF, e1, hlt, -⟩ := hfin hk d (Option.some.inj (hd.symm.trans hsw))
            exact ⟨pcF, X.fp, e1, by rw [hf, limb_ofK], hlt, hX.fp_lt⟩)
          _ _ hnoh1 (hW _ hcnd'.1) (Or.inr rfl) (hW _ hcnd'.1) with
        ⟨hfalse, -⟩ | ⟨d, fv, pc', fp', ⟨⟨hf, hk⟩, hd, -⟩, e1, e2, T1⟩
      · exact hfalse.elim
      · obtain ⟨pcF, e3, -, hR⟩ := hfin hk d (Option.some.inj (hd.symm.trans hsw))
        obtain ⟨_, _, hbd⟩ := drain_bq h1d
        have hpk := hp
        unfold PathK at hpk
        rw [walk_atoms, walk_ret_cons] at hpk
        simp only [Out.pre, List.append_nil] at hpk
        refine ⟨1 + 1, pc', fp', a2.add (· = X.fp + dest), T0.trans (by
            rw [show X.pc0 + pos + 1 = X.pc0 + (pos + 1) by omega]; exact T1),
          grows_trans hg2 (grows_add _ _), Or.inr (Or.inr (Or.inr ⟨?_, hk, ?_⟩))⟩
        · rw [← hR, e1, ← e3, e2, hf, limb_ofK]
        have hAt : X.At X.es X.bufs.length nc st2 (a2.add (· = X.fp + dest)) := by
          refine ⟨?_, ?_, ?_, hA.lastU⟩
          · have e4 : nb + (IW.bufsOf (hintsAt X.cx pos)).length = X.bufs.length := by
              simpa [hFp, pbS, bufsAt] using hlen
            rw [← hpk.1, ← e4, ← nxtOf_add]
            exact hI2.cong rfl rfl hI2.hq (grows_add _ _) rfl rfl (hI2.minv.mono (grows_add _ _))
          · rw [← hpk.1, calls_atomsEv]; exact hA.calls
          · intro h
            exact ((fireH_bq h2).2 ((hbd.2 (hA.res h)).2)).2
        exact IW.fin_of_at (X := X) hX hAt (by rw [← hpk.2]; exact hcnd'.2)
          (by rw [(fireH_cur h2).1]; exact drain_cur h1d)
          (by rw [← hAt.calls]; exact hnx fun hl => hAt.lastU hl hAt.calls.symm) hrc
    · cases hc
  · cases hc

end IW

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.IW.ts_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.IW.ts_halt
