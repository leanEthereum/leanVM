/-
  LeanVM.Compiler.Complete.ExecIte

  The tracked walk through a runtime branch (`PStmt.ite`): its head, its jump, the way taken, the
  join.
-/

module

public import LeanVM.Compiler.Complete.ExecJoin

/-!
# A branch, tracked

The walk's invariant carries through a runtime branch: its head and its jump, the block taken, and the join.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

/-- **An event that is neither an atom nor a call entered** (a branch's condition): the walk's
invariant carries to it, on the same track, its values' cells written. -/
def EnterStmt : Prop :=
  ∀ (X : IW), X.Ok → ∀ (en : List Ev) (nb nxt : ℕ) (st : MSt) (a : Track) (e : Ev),
    X.WInv en nb nxt st a → st.cur = none → en ++ [e] <+: X.es → e.call? = none → (∀ x, e ≠ .atom x) →
    (∀ v ∈ e.names, ∀ c, vcell X.pf.locs v = some c → a.W (X.fp + c)) →
    X.WInv (en ++ [e]) nb nxt st a

namespace IW

variable {X : IW}

theorem finish_cur {cx : MCx} {st st' : MSt} (h : finish cx st = some st') : st'.cur = none := by
  unfold finish at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · obtain ⟨-, rfl⟩ := need_some h; rfl
  · obtain ⟨-, rfl⟩ := need_some h; rfl
  · simp only [Option.some.injEq] at h; subst h; assumption

theorem drain_cur {cx : MCx} : ∀ {st : MSt} {cs : List Stmt} {st' : MSt} {cs' : List Stmt},
    drain cx st cs = some (st', cs') → st'.cur = none
  | st, [], st', cs', h => by
      simp only [drain, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨st1, h1, rfl, rfl⟩ := h
      exact finish_cur h1
  | st, s :: cs, st', cs', h => by
      cases s with
      | atom a =>
          simp only [drain] at h
          split at h
          · exact drain_cur h
          · cases h
      | _ =>
          simp only [drain, Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨st1, h1, rfl, rfl⟩ := h
          exact finish_cur h1

theorem cur_foldl {α : Type} (f : MSt → α → MSt) (hf : ∀ st x, (f st x).cur = st.cur) :
    ∀ (l : List α) (st : MSt), (l.foldl f st).cur = st.cur
  | [], _ => rfl
  | x :: l, st => (cur_foldl f hf l _).trans (hf st x)

theorem cur_addRun (st : MSt) (b len : ℕ) : (st.addRun b len).cur = st.cur := by
  unfold MSt.addRun; exact cur_foldl (fun st k => st.add (b + k)) (fun _ _ => rfl) _ _

theorem cur_addHRun (st : MSt) (o lo len : ℕ) : (st.addHRun o lo len).cur = st.cur := by
  unfold MSt.addHRun; exact cur_foldl (fun st k => st.addH o (lo + k)) (fun _ _ => rfl) _ _

theorem cur_lhintIn {cx : MCx} {fired : List Core.Hint} {st st' : MSt} {lh : LHint}
    (h : lhintIn cx fired st lh = some st') : st'.cur = st.cur := by
  cases lh with
  | nextFrameAddress => simp only [lhintIn, Option.some.injEq] at h; subst h; rfl
  | allocLoopFrames ptr _ count _ =>
      simp only [lhintIn] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; rfl
      · obtain ⟨-, rfl⟩ := need_some h; rfl
  | allocFrame ptr _ => simp only [lhintIn, Option.some.injEq] at h; subst h; rfl
  | allocFrameSel ptr sel _ =>
      simp only [lhintIn] at h
      obtain ⟨-, rfl⟩ := need_some h; rfl
  | resolved rh =>
      simp only [lhintIn] at h
      cases rh with
      | frameAddress => simp only [rhintIn, Option.some.injEq] at h; subst h; rfl
      | allocFrames => simp only [rhintIn] at h; obtain ⟨-, rfl⟩ := need_some h; rfl
      | alloc => simp only [rhintIn, Option.some.injEq] at h; subst h; rfl
      | allocDyn => simp only [rhintIn] at h; obtain ⟨-, rfl⟩ := need_some h; rfl
      | allocSel => simp only [rhintIn] at h; obtain ⟨-, rfl⟩ := need_some h; rfl
      | witnessStack =>
          simp only [rhintIn, Option.some.injEq] at h; subst h
          exact cur_addRun _ _ _
      | witnessHeap =>
          simp only [rhintIn] at h; obtain ⟨-, rfl⟩ := need_some h
          exact cur_addHRun _ _ _ _
      | log2Ceil => simp only [rhintIn] at h; obtain ⟨-, rfl⟩ := need_some h; rfl
      | bitDecompose value bits nbits =>
          simp only [rhintIn] at h
          split at h
          · unfold destIn at h
            split at h
            · simp only [Option.some.injEq] at h; subst h
              exact cur_addRun _ _ _
            · split at h
              · simp only [Option.some.injEq] at h; subst h
                exact cur_addHRun _ _ _ _
              · cases h
          · cases h
      | bitDecomposeExp value bits nbits =>
          simp only [rhintIn] at h
          split at h
          · unfold destIn at h
            split at h
            · simp only [Option.some.injEq] at h; subst h
              exact cur_addRun _ _ _
            · split at h
              · simp only [Option.some.injEq] at h; subst h
                exact cur_addHRun _ _ _ _
              · cases h
          · cases h
      | digitDecomposeExp =>
          simp only [rhintIn] at h
          split at h
          · unfold destIn at h
            split at h
            · simp only [Option.some.injEq] at h; subst h
              exact cur_addRun _ _ _
            · split at h
              · simp only [Option.some.injEq] at h; subst h
                exact cur_addHRun _ _ _ _
              · cases h
          · cases h
      | windowsExp =>
          simp only [rhintIn] at h
          split at h
          · unfold destIn at h
            split at h
            · simp only [Option.some.injEq] at h; subst h
              exact cur_addRun _ _ _
            · split at h
              · simp only [Option.some.injEq] at h; subst h
                exact cur_addHRun _ _ _ _
              · cases h
          · cases h
      | fieldLimbs =>
          simp only [rhintIn] at h; obtain ⟨-, rfl⟩ := need_some h
          exact cur_addRun _ _ _
      | inverse => simp only [rhintIn] at h; obtain ⟨-, rfl⟩ := need_some h; rfl
      | cellAddress => simp only [rhintIn, Option.some.injEq] at h; subst h; rfl

theorem cur_foldlM {cx : MCx} {fired : List Core.Hint} : ∀ (hs : List LHint) {st st' : MSt},
    hs.foldlM (lhintIn cx fired) st = some st' → st'.cur = st.cur
  | [], st, st', h => by simp only [List.foldlM_nil] at h; cases h; rfl
  | lh :: hs, st, st', h => by
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨s1, h1, h2⟩ := h
      exact (cur_foldlM hs h2).trans (cur_lhintIn h1)

theorem fire_cur {cx : MCx} {st st' : MSt} {hs : List LHint} (h : fire cx st hs = some st') :
    st'.cur = st.cur := by
  unfold fire at h
  dsimp only at h
  obtain ⟨-, h⟩ := ite_none h
  split at h
  · next st1 h1 =>
    split at h
    · unfold pairBufs at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨q, -, rfl⟩ := h
      show st1.cur = st.cur
      exact cur_foldlM hs h1
    · cases h
  · cases h

theorem fireH_cur {cx : MCx} {st st' : MSt} {hs : List LHint} (h : fireH cx st hs = some st') :
    st'.cur = st.cur ∧ st'.hq = [] := by
  unfold fireH at h
  replace h := (ite_none (ite_none h).2).2
  split at h
  · next s1 h1 =>
    obtain ⟨hq, rfl⟩ := need_some h
    exact ⟨fire_cur h1, by simpa using hq⟩
  · cases h

/-- The path through a branch: the way `σ` takes is entered after the condition, and from its end
the path goes on after the branch. -/
theorem PathK.branch {en : List Ev} {as : List Atom} {cv : V} {z n rest : List Stmt} {K : List Ev}
    (h : X.PathK en (as.map Stmt.atom ++ .ite cv z n :: rest) K) :
    en ++ as.map .atom ++ [.inK cv] <+: X.es ∧ ∃ Kb, X.PathK (en ++ as.map .atom ++ [.inK cv])
      (if X.σ cv = 0 then z else n) Kb ∧ ∀ Ez, walk X.σ (if X.σ cv = 0 then z else n) = .fall Ez →
        ∀ enZ, enZ ++ Kb = X.es → X.PathK enZ rest K := by
  have h' := h.atoms
  unfold PathK at h'
  have hwb : (if X.σ cv = 0 then walk X.σ z else walk X.σ n) = walk X.σ (if X.σ cv = 0 then z else n) := by
    split <;> rfl
  rw [walk_cons, walk1, hwb] at h'
  cases hw : walk X.σ (if X.σ cv = 0 then z else n) with
  | stuck => rw [hw] at h'; exact h'.elim
  | ret Ez vs =>
      rw [hw] at h'
      simp only [Out.pre, Out.seq] at h'
      refine ⟨⟨Ez, by rw [← h'.1]; simp⟩, [], ?_, fun _ he => by cases he⟩
      unfold PathK; rw [hw]; simpa using h'
  | fall Ez =>
      rw [hw] at h'
      simp only [Out.pre, Out.seq] at h'
      cases hr : walk X.σ rest with
      | stuck => rw [hr] at h'; exact h'.elim
      | fall Er =>
          rw [hr] at h'
          simp only at h'
          refine ⟨⟨Ez ++ Er ++ K, by rw [← h']; simp⟩, Er ++ K, ?_, fun _ _ enZ he => ?_⟩
          · unfold PathK; rw [hw, ← h']; simp
          · unfold PathK; rw [hr, ← he]; simp
      | ret Er vs =>
          rw [hr] at h'
          simp only at h'
          refine ⟨⟨Ez ++ Er, by rw [← h'.1]; simp⟩, Er, ?_, fun _ _ enZ he => ?_⟩
          · unfold PathK; rw [hw, ← h'.1]; simp
          · unfold PathK; rw [hr]; exact ⟨he, h'.2⟩

theorem chkL_cur {cx : MCx} : ∀ (ps : List PStmt) (pos ex : ℕ) (cs : List Stmt) (st st' : MSt),
    chkL cx ps pos ex cs st = some st' → st'.cur = none
  | [], pos, ex, cs, st, st', h => by
      simp only [chkL] at h
      split at h
      · next st1 h1 =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact drain_cur h1
      · cases h
  | s :: ps, pos, ex, cs, st, st', h => by
      simp only [chkL] at h
      split at h
      · exact chkL_cur ps _ ex _ _ st' h
      · cases h

theorem Ok.ops_le (hX : X.Ok) : X.C.ops.size ≤ 2 ^ 63 := by
  rw [hX.opsSize]
  exact (Nat.pow_le_pow_right (by norm_num) X.W.prog.logSize_le).trans (by unfold maxLogBytecode; norm_num)

/-- A tracked segment's end is within the program and the cells. -/
theorem TSeg.bound {n pc fp pc' fp' : ℕ} {a a' : Track} (h : TSeg X.prog X.L X.C n pc fp a pc' fp' a')
    (hn : 0 < n) : pc' < X.C.ops.size ∧ fp' < maxCells := by
  induction h with
  | refl => omega
  | @step k pc fp pc1 fp1 pc' fp' a a1 a2 a' op hop hh ho hs hpc hfp hrest ih =>
      cases k with
      | zero => cases hrest; exact ⟨hpc, hfp⟩
      | succ k => exact ih (Nat.succ_pos k)

/-- A tracked segment before a piece. -/
theorem TOut.pre {n pc pc1 e : ℕ} {a a1 : Track} {N : Track → Prop} {kj : E → E → Track → Prop}
    {kr kh : Track → Prop} (hs : TSeg X.prog X.L X.C n pc X.fp a pc1 X.fp a1)
    (hg : LeanVM.Compiler.Grows a a1) (h : X.TOut pc1 a1 e N kj kr kh) : X.TOut pc a e N kj kr kh := by
  obtain ⟨m, pc', fp', a', hs2, hg2, hx⟩ := h
  exact ⟨n + m, pc', fp', a', hs.trans hs2, grows_trans hg hg2, hx⟩

/-- A jump to an instruction of the function at the frame lands there. -/
theorem tgt_land (hX : X.Ok) {q pc' fp' : ℕ} (hq : X.pc0 + q < X.C.ops.size)
    (h1 : g ^ pc' = (X.Γ.tgt q).limb 0) (h2 : g ^ fp' = (ofK (addressOfIndex X.fp)).limb 0)
    (hpc : pc' < X.C.ops.size) (hfp : fp' < maxCells) : pc' = X.pc0 + q ∧ fp' = X.fp := by
  have hle := hX.ops_le
  have hm : maxCells ≤ 2 ^ 63 := by unfold maxCells; norm_num
  rw [tgt_limb] at h1
  rw [limb_ofK] at h2
  exact ⟨gpow_inj (by omega) (by omega) h1, gpow_inj (by omega) (by have := hX.fp_lt; omega) h2⟩

theorem ts_ret (X : IW) (hX : X.Ok) (hH : HeadTrackedStmt) (hJ : JumpTrackedStmt) (ck : List (Opcode → ℕ))
    (kret khalt : Prop) (hret : kret → ∃ rpc rfp, retRegs X.L (addressOfIndex X.fp) =
      some ⟨g ^ rpc, g ^ rfp⟩ ∧ rpc < X.C.ops.size ∧ rfp < maxCells)
    (hnx : (X.W.core.loop X.f = true → ∀ c ∈ (calls X.es).getLast?, c.taken = false) →
      X.nxtOf X.bufs.length (calls X.es).length =
        X.I.cur + (X.I.t.total X.W.fsB - X.I.t.block X.W.fsB X.W.core.loop))
    (hrc : ∀ k (hk : k < X.vs.length), cellP X.pf.locs X.vs[k] = some (2 + X.tf.core.params.length + k))
    (hh : List LHint) (one : Cell) :
    X.TS ck X.Fin kret khalt (.ret hh one) := by
  intro pos exit cs csk csk' st st' next kj en nb nc a K Fpost hat hc hcpl hkb hcur hA hp hpr
    hlen hF1 hF2 hex hsl _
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
        exact nxtOf_nil (hA.take_nil fun r => hne (by simpa [pbS, bufsAt] using hcq.2 r)) nb
      obtain ⟨as, a2, rfl, hhint, hg2, hI2⟩ := hH X hX pos hpos _ _ st st1 st2 h1 h2 hop en nb
        (X.nxtOf nb nc) a hA.inv hp.lead hpr.take hnxt
      have hW : ∀ c, st2.has c = true → a2.W (X.fp + c) := fun c hc => hI2.minv.S c hc
      rcases hJ X hX pos one 0 1 hat' False _ (jumpAt_reads hcpl) (fun d fv ⟨hk, hd, hf, _⟩ => by
          obtain ⟨rpc, rfp, hr, hb1, hb2⟩ := hret hk
          have hrr : retRegs X.L (addressOfIndex X.fp) = some ⟨d.limb 0, fv.limb 0⟩ := by
            unfold retRegs; rw [show X.L = X.Γ.L from rfl, hd, hf]; rfl
          rw [hrr, Option.some.injEq] at hr
          obtain ⟨h1, h2⟩ := Registers.mk.inj hr
          exact ⟨rpc, rfp, h1.symm, h2.symm, hb1, hb2⟩) a a2 hhint (hW _ hcnd.1.1.1.1) (hW _ hcnd.1.1.1.2)
            (hW _ hcnd.1.1.2) with
        ⟨hfalse, -⟩ | ⟨d, fv, pc', fp', ⟨hk, hd, hf, -⟩, e1, e2, hseg⟩
      · exact hfalse.elim
      · have hrr : retRegs X.L (addressOfIndex X.fp) = some ⟨d.limb 0, fv.limb 0⟩ := by
          unfold retRegs; rw [show X.L = X.Γ.L from rfl, hd, hf]; rfl
        obtain ⟨_, _, hbd⟩ := drain_bq h1
        have hpk := hp
        unfold PathK at hpk
        rw [walk_atoms, walk_ret_cons] at hpk
        simp only [Out.pre, List.append_nil] at hpk
        refine ⟨1, pc', fp', a2, hseg, hg2, Or.inr (Or.inr (Or.inl ⟨by rw [hrr, e1, e2], hk, ?_⟩))⟩
        have hAt : X.At X.es X.bufs.length nc st2 a2 := by
          refine ⟨?_, ?_, ?_, hA.lastU⟩
          · have e3 : nb + (IW.bufsOf (hintsAt X.cx pos)).length = X.bufs.length := by
              simpa [hFp, pbS, bufsAt] using hlen
            rw [← hpk.1, ← e3, ← nxtOf_add]
            exact hI2
          · rw [← hpk.1, calls_atomsEv]; exact hA.calls
          · intro h
            exact ((fireH_bq h2).2 ((hbd.2 (hA.res h)).2)).2
        exact IW.fin_of_at (X := X) hX hAt (by rw [← hpk.2]; exact hcnd.1.2)
          (by rw [(fireH_cur h2).1]; exact drain_cur h1)
          (by rw [← hAt.calls]; exact hnx fun hl => hAt.lastU hl hAt.calls.symm) hrc
    · cases hc
  · cases hc

end IW

end
end LeanVM.Compiler.Complete
