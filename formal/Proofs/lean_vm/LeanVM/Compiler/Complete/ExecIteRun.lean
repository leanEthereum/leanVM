/-
  LeanVM.Compiler.Complete.ExecIteRun

  The atoms before a control statement passed (`drain_stmt`), a branch's condition entered
  (`enter_stmt`), and a runtime branch run tracked (`ts_ite`), given its blocks.
-/

module

public import LeanVM.Compiler.Complete.ExecBody
public import LeanVM.Compiler.Complete.ExecOp

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec
open LeanVM.Guest.Memory (splice)

@[expose] public section

namespace IW

variable {X : IW}

/-! ## Passing atoms, entering a condition -/

/-- **The atoms up to a control statement passed**, from A1's `winv_pass`. -/
theorem drain_stmt : DrainStmt := by
  intro X hX cs cs1 st st1 hd hq1 en nb nxt a hI hpfx
  obtain ⟨as, rfl, hp⟩ := drain_pass hd
  have hq : as.flatMap qOf = [] := by
    have := hp.hq
    rw [hq1, hI.hq, List.nil_append] at this
    exact this.symm
  refine ⟨as, rfl, hX.winv_pass hI hp hq ?_⟩
  rw [leadAtoms_append, List.map_append, ← List.append_assoc] at hpfx
  exact (List.prefix_append _ _).trans hpfx

theorem splice_inK (rd : Reader) (σ : Val) (cv : V) :
    ∀ (l : List Ev) (ks : List (List Pop)), splice rd σ (l ++ [.inK cv]) ks = splice rd σ l ks
  | [], ks => by simp [splice]
  | .atom a :: l, ks => by simp [splice, splice_inK rd σ cv l ks]
  | .inK _ :: l, ks => by simp [splice, splice_inK rd σ cv l ks]
  | .call .. :: l, ks => by simp [splice, splice_inK rd σ cv l ks.tail]
  | .skip .. :: l, ks => by simp [splice, splice_inK rd σ cv l ks.tail]

/-- **A branch's condition entered**: the walk's invariant carries to it. -/
theorem enter_stmt : EnterStmt := by
  intro X hX en nb nxt st a e hI hcur hpfx hcall hna hnm
  obtain ⟨cv, rfl⟩ : ∃ cv, e = .inK cv := by
    cases e with
    | atom x => exact absurd rfl (hna x)
    | inK c => exact ⟨c, rfl⟩
    | call f args rets => simp [Ev.call?] at hcall
    | skip f args => simp [Ev.call?] at hcall
  have hd0 : doneEv en st = en := by simp only [doneEv, hcur]
  have hd1 : doneEv (en ++ [.inK cv]) st = en ++ [.inK cv] := by simp only [doneEv, hcur]
  have hds : X.dsteps (en ++ [.inK cv]) st nb =
      X.dsteps en st nb ++ [⟨X.id, X.σ, X.tf.core.params, en, .inK cv⟩] := by
    simp only [dsteps, hd0, hd1, stepsOf, weave_append, List.filter_append, weave, Ev.call?,
      List.nil_append]
    simp [keep]
  refine ⟨hI.minv, ?_, ?_, hI.next, ?_, ?_, hI.hq, hI.tables, hpfx, ?_⟩
  · intro v c hv hvc
    rcases hv with hv | ⟨e', he', hbe, hv⟩ | hv
    · exact hI.names v c (Or.inl hv) hvc
    · rw [hd1] at he'
      rcases List.mem_append.mp he' with he' | he'
      · exact hI.names v c (Or.inr (Or.inl ⟨e', by rw [hd0]; exact he', hbe, hv⟩)) hvc
      · rw [List.mem_singleton] at he'
        subst he'
        exact hnm v hv c hvc
    · exact hI.names v c (Or.inr (Or.inr hv)) hvc
  · intro x b hx hxb hb
    rw [hds, ← List.append_assoc] at hx
    rcases hx with hx | hx | ⟨s, hs, hw⟩ | ⟨s, hs, p, run, k, hev, hk, hN, hxc⟩
    · exact hI.written x b (Or.inl hx) hxb hb
    · exact hI.written x b (Or.inr (Or.inl hx)) hxb hb
    · rcases List.mem_append.mp hs with hs | hs
      · exact hI.written x b (Or.inr (Or.inr (Or.inl ⟨s, hs, hw⟩))) hxb hb
      · rw [List.mem_singleton] at hs
        subst hs
        simp [Step.Writes] at hw
    · have hs' : s ∈ X.pre ++ X.dsteps en st nb := by
        rcases List.mem_append.mp hs with hs | hs
        · exact hs
        · rw [List.mem_singleton] at hs
          subst hs
          cases hev
      rcases hN with hN | ⟨s2, hs2, hs2id, hv⟩
      · exact hI.written x b (Or.inr (Or.inr (Or.inr ⟨s, hs', p, run, k, hev, hk, Or.inl hN, hxc⟩)))
          hxb hb
      · rcases List.mem_append.mp hs2 with hs2 | hs2
        · exact hI.written x b (Or.inr (Or.inr (Or.inr ⟨s, hs', p, run, k, hev, hk,
            Or.inr ⟨s2, hs2, hs2id, hv⟩, hxc⟩))) hxb hb
        · rw [List.mem_singleton] at hs2
          subst hs2
          have hid : s.id = X.id := hs2id.symm
          have hsd : s ∈ X.dsteps en st nb := by
            rcases List.mem_append.mp hs' with hs' | hs'
            · exact absurd (hid ▸ List.prefix_refl _) (hX.preId s hs')
            · exact hs'
          have hsteps : s ∈ X.stepsOf (doneEv en st) := (List.mem_filter.mp hsd).1
          obtain ⟨hσ, -, hpre⟩ := hX.own_step hsteps hid
          have hes : s.ev ∈ X.es := ((hpre.trans (doneEv_prefix _ _)).trans
            ((List.prefix_append _ _).trans hpfx)).subset (by simp)
          rw [hev] at hes
          obtain ⟨c, hc, hcell⟩ := hX.faddr p run hes k hk
          have hlt : c < X.frame :=
            (hX.cell run[k] (hX.mem_reads_uses hes (by simp [Ev.uses, atomUses])) c hc).1
          have hfp : X.fp + c < maxCells := lt_of_le_of_lt (Nat.add_le_add_left hlt.le _) hX.nextFrame
          have hU := hX.U28
          have eb : b = X.fp + c := by
            have e1 : addressOfIndex b = addressOfIndex (X.fp + c) := by
              rw [← hxb, hxc, hσ, hcell]
            exact gpow_inj (by rw [maxCells_eq] at hU; omega) (by rw [maxCells_eq] at hfp; omega) e1
          subst eb
          exact hnm _ hv c hc
  · intro s
    rw [hI.cur s, popsOf, popsOf, splice_inK]
  · have := hI.bufs
    simp only [bufHints, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      List.append_nil] at this ⊢
    exact this
  · intro c h
    rw [hcur] at h
    cases h

/-! ## Helpers -/

theorem codeAt_le {code : List LOp} {p : ℕ} {ops : List LOp} (h : CodeAt code p ops) (hne : ops ≠ []) :
    p + ops.length ≤ code.length := by
  have := h (ops.length - 1) (by cases ops <;> simp_all)
  have := (List.getElem?_eq_some_iff.mp this).1
  cases ops <;> simp_all <;> omega

/-- An instruction of a run of the code is at a position of the code. -/
theorem codeAt_mem {code : List LOp} {p : ℕ} {ops : List LOp} (h : CodeAt code p ops) {o : LOp}
    (ho : o ∈ ops) : ∃ i, code[p + i]? = some o := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
  exact ⟨i, h i hi⟩

theorem Ok.end_lt (hX : X.Ok) {pos q : ℕ} {o : LOp} (ho : (blockOps X.pf.fn.body 0)[pos]? = some o)
    (hq : q ≤ (blockOps X.pf.fn.body 0).length) : X.pc0 + q < X.C.ops.size := by
  have hlen : (blockOps X.pf.fn.body 0).length = X.l.code.size := by
    rw [← hX.codeOps]; simp
  have hp := (List.getElem?_eq_some_iff.mp ho).1
  obtain ⟨o', ho'⟩ : ∃ o', (blockOps X.pf.fn.body 0)[(blockOps X.pf.fn.body 0).length - 1]? = some o' :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have := hX.next_lt ho'
  omega

theorem calls_inK (l : List Ev) (cv : V) : calls (l ++ [.inK cv]) = calls l := by
  simp [calls, List.filterMap_append, Ev.call?]

/-- One piece, then another from where it ends, the track grown seen by the second. -/
theorem TOut.bindG {pc e1 e2 : ℕ} {a : Track} {N1 N : Track → Prop} {kj1 kj : E → E → Track → Prop}
    {kr kh : Track → Prop} (h1 : X.TOut pc a e1 N1 kj1 kr kh)
    (h2 : ∀ a1, LeanVM.Compiler.Grows a a1 → N1 a1 → X.TOut (X.pc0 + e1) a1 e2 N kj kr kh)
    (hj : ∀ d f a1, kj1 d f a1 → kj d f a1) :
    X.TOut pc a e2 N kj kr kh := by
  obtain ⟨n, pc', fp', a', hs, hg, hx⟩ := h1
  rcases hx with ⟨rfl, rfl, hn⟩ | ⟨d, f, e1', e2', hk⟩ | ⟨hr, hk⟩ | ⟨hf, hk⟩
  · obtain ⟨m, pc'', fp'', a'', hs2, hg2, hx2⟩ := h2 a' hg hn
    exact ⟨n + m, pc'', fp'', a'', hs.trans hs2, grows_trans hg hg2, hx2⟩
  · exact ⟨n, pc', fp', a', hs, hg, Or.inr (Or.inl ⟨d, f, e1', e2', hj d f a' hk⟩)⟩
  · exact ⟨n, pc', fp', a', hs, hg, Or.inr (Or.inr (Or.inl ⟨hr, hk⟩))⟩
  · exact ⟨n, pc', fp', a', hs, hg, Or.inr (Or.inr (Or.inr ⟨hf, hk⟩))⟩

/-- The walk's state with one more cell written by an instruction. -/
theorem At.add {en : List Ev} {nb nc : ℕ} {st : MSt} {a : Track} (hA : X.At en nb nc st a) (c : Cell) :
    X.At en nb nc (st.add c) (a.add (· = X.fp + c)) :=
  ⟨hA.inv.cong rfl rfl hA.inv.hq (grows_add _ _) rfl rfl (hA.inv.minv.add (grows_add _ _) (Or.inr rfl)),
    hA.calls, hA.res, hA.lastU⟩

theorem PathK.nil_eq {en : List Ev} {K : List Ev} (h : X.PathK en [] K) : en ++ K = X.es := by
  unfold PathK at h; rw [walk] at h; simpa using h

/-- The invariant with other slots written. -/
theorem WInv.tabTo {t : ℕ → Prop} {en : List Ev} {nb nxt : ℕ} {st : MSt} {a : Track} (hI : X.WInv en nb nxt st a)
    (ht : ∀ s, t s → X.tab s) : (X.withTab t).WInv en nb nxt st a :=
  ⟨hI.minv, hI.names, hI.written, hI.next, hI.cur, hI.bufs, hI.hq, fun s hs h => hI.tables s hs (ht s h), hI.pfx,
    hI.last⟩

/-- A `JUMP` goes by the reference's word of its condition cell. -/
theorem jumpAt_cond (hX : X.Ok) {oc od of : ℕ} (hoc : oc < maxCells) {fall : Prop}
    {taken : E → E → Prop}
    (h : JumpAt X.Γ (addressOfIndex X.fp) oc od of fall taken) :
    JumpAt X.Γ (addressOfIndex X.fp) oc od of (X.M (X.fp + oc) = 0 ∧ fall)
      (fun d f => X.M (X.fp + oc) ≠ 0 ∧ taken d f) := by
  obtain ⟨c, d, f, hc, hd, hf, hcK, hdK, hfK, hfall, htaken⟩ := h
  have e := (hX.readF hoc hc).2
  exact ⟨c, d, f, hc, hd, hf, hcK, hdK, hfK, fun h0 => ⟨e.trans h0, hfall h0⟩,
    fun h0 => ⟨fun h => h0 (e.symm.trans h), htaken h0⟩⟩

/-! ## The branch -/

/-- **A branch runs tracked**, given its blocks: past it the slots `t` are written, if they are past the block run. -/
theorem ts_iteTo (hX : X.Ok) (hH : HeadTrackedStmt) (hEn : EnterStmt) {ck : List (Opcode → ℕ)}
    {kret khalt : Prop} {h : List LHint} {c bdest sfp : Cell} {zero : List PStmt} {hasElse : Bool}
    {edest one : Cell} {nonzero : List PStmt} {t : ℕ → Prop}
    (hz : X.M (X.fp + c) = 0 → X.TLTo (X.withTab t).Mid ck X.Fin kret khalt zero)
    (hn : X.M (X.fp + c) ≠ 0 → X.TLTo (X.withTab t).Mid ck X.Fin kret khalt nonzero)
    (hne : hasElse = false → ∀ s, t s → X.tab s) :
    X.TSTo (X.withTab t).Mid ck X.Fin kret khalt (.ite h c bdest sfp zero hasElse edest one nonzero) := by
  intro pos exit cs csk csk' st st' next kj en nb nc a K Fpost hat hc hcpl hkb hcur hA hp hpr hlen hF1
    hF2 hex hsl hsk
  have hall := codeAt_le hat (by simp [stmtOps])
  rw [stmtOps_length] at hall
  simp only [stmtOps, List.cons_append, List.nil_append, codeAt_cons, codeAt_append, blockOps_length] at hat
  obtain ⟨h0, h1, hzat, hnat⟩ := hat
  obtain ⟨hpos, -⟩ := hX.code h0
  obtain ⟨hpos1, -⟩ := hX.code h1
  simp only [chkS] at hc
  obtain ⟨hnh, hc⟩ := ite_none hc
  have hnh1 : noHints X.cx (pos + 1) 1 = true := by
    revert hnh; cases noHints X.cx (pos + 1) 1 <;> simp
  have hnh2 : hasElse = true → noHints X.cx (pos + 2 + blockSize zero) 2 = true := by
    revert hnh; cases hasElse <;> cases noHints X.cx (pos + 2 + blockSize zero) 2 <;> simp
  split at hc
  swap
  · cases hc
  next st1 cv z n rest h1d =>
  split at hc
  swap
  · cases hc
  next st2 h2 =>
  obtain ⟨hcnd, hc⟩ := ite_none hc
  have hcnd' : st2.has c = true ∧ st2.has sfp = true ∧ cellsIn X.cx st2 [cv] = true := by
    revert hcnd; cases st2.has c <;> cases st2.has sfp <;> cases cellsIn X.cx st2 [cv] <;> simp
  split at hc
  swap
  · cases hc
  next stZ hZ =>
  -- the join
  obtain ⟨stZ', stN, hZe, hZn, hsZ, hsN, hZres, rfl, rfl⟩ : ∃ stZ' stN,
      (hasElse = true → stZ.has one = true ∧ stZ.has sfp = true ∧ stZ' = stZ.add edest ∧
        chkL X.cx nonzero (pos + 2 + blockSize zero + 2) 0 n (st2.add bdest).fresh = some stN) ∧
      (hasElse = false → stZ' = stZ ∧ n = [] ∧ stN = (st2.add bdest).fresh) ∧
      sameBufs X.cx (st2.add bdest) stZ' = true ∧
      (hasElse = true → sameBufs X.cx (st2.add bdest) stN = true) ∧ stZ'.res = stZ.res ∧
      st' = joinAll (st2.add bdest) [stZ', stN] ∧ rest = csk' := by
    cases hasElse with
    | true =>
      simp only [↓reduceIte] at hc
      obtain ⟨hoz, hc⟩ := ite_none hc
      split at hc
      · next stN hN =>
        obtain ⟨hsb, hc⟩ := ite_none hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        have hoz' : stZ.has one = true ∧ stZ.has sfp = true := by
          revert hoz; cases stZ.has one <;> cases stZ.has sfp <;> simp
        have hsb' : sameBufs X.cx (st2.add bdest) (stZ.add edest) = true ∧
            sameBufs X.cx (st2.add bdest) stN = true := by
          revert hsb
          cases sameBufs X.cx (st2.add bdest) (stZ.add edest) <;>
            cases sameBufs X.cx (st2.add bdest) stN <;> simp
        exact ⟨stZ.add edest, stN, fun _ => ⟨hoz'.1, hoz'.2, rfl, hN⟩, (fun h => nomatch h), hsb'.1,
          fun _ => hsb'.2, rfl, rfl, rfl⟩
      · cases hc
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      obtain ⟨hne, hc⟩ := ite_none hc
      obtain ⟨hsb, hc⟩ := ite_none hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      have hne' : n = [] := by revert hne; cases n <;> simp
      have hsb' : sameBufs X.cx (st2.add bdest) stZ = true := by
        revert hsb; cases sameBufs X.cx (st2.add bdest) stZ <;> simp
      exact ⟨stZ, (st2.add bdest).fresh, (fun h => nomatch h), fun _ => ⟨rfl, hne', rfl⟩, hsb',
        (fun h => nomatch h), rfl, rfl, rfl⟩
  have hop : (hintsAt X.cx pos).all opHint = true := by
    unfold fireH at h2; simpa using (ite_none h2).1
  obtain ⟨as', hcsk', hbd⟩ := drain_bq h1d
  have hpb0 : ∃ R, pbS X.cx X.σ (.ite h c bdest sfp zero hasElse edest one nonzero) csk pos =
      bufsAt X.cx pos ++ R := by
    rw [hcsk']; simp only [pbS, ctrlSplit_atoms, ctrlSplit]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨[], (List.append_nil _).symm⟩
  have hpairs : X.PairsAt pos nb := by
    obtain ⟨R, hR⟩ := hpb0
    rw [hR, List.append_assoc] at hpr
    exact hpr.take
  have hres2 : st.res = true → st2.res = true ∧ IW.bufsOf (hintsAt X.cx pos) = [] := fun r =>
    ⟨((fireH_bq h2).2 ((hbd.2 r).2)).2, ((fireH_bq h2).2 ((hbd.2 r).2)).1⟩
  have hnxt : IW.bufsOf (hintsAt X.cx pos) ≠ [] → X.nxtOf nb nc = X.I.cur + (X.bufs.take nb).sum := by
    intro hne
    exact nxtOf_nil (hA.take_nil fun r => hne (hres2 r).2) nb
  obtain ⟨as, a2, rfl, hhint, hg2, hI2⟩ := hH X hX pos hpos _ _ st st1 st2 h1d h2 hop en nb _ a hA.inv
    hp.lead hpairs hnxt
  obtain ⟨as0, rfl⟩ := hcur
  have hcs : ctrlSplit (as0.map Stmt.atom ++ (as.map Stmt.atom ++ Stmt.ite cv z n :: rest)) =
      some (.ite cv z n, rest) := by rw [ctrlSplit_atoms, ctrlSplit_atoms]; rfl
  have hcsk : ctrlSplit (as.map Stmt.atom ++ Stmt.ite cv z n :: rest) = some (.ite cv z n, rest) := by
    rw [ctrlSplit_atoms]; rfl
  simp only [cplS, hcs] at hcpl
  obtain ⟨hset, hjmp⟩ := hcpl
  -- the head: its hints, then `SET bdest`
  have T0 := instr_tracked X hX pos _ h0 rfl hset a a2 (a2.add (· = X.fp + bdest)) hhint
    (fun op hop => by cases hop; rfl)
  have hg3 : LeanVM.Compiler.Grows a (a2.add (· = X.fp + bdest)) := grows_trans hg2 (grows_add _ _)
  have hcur2 : st2.cur = none := by rw [(fireH_cur h2).1]; exact drain_cur h1d
  have hhq2 : st2.hq = [] := (fireH_cur h2).2
  have hI3 := hI2.cong (st' := st2.add bdest) (a' := a2.add (· = X.fp + bdest)) rfl rfl hhq2
    (grows_add _ _) rfl rfl
    (hI2.minv.add (grows_add _ _) (Or.inr rfl))
  obtain ⟨hpfx, Kb, hpb, hcont⟩ := hp.branch
  have hI4 := hEn X hX _ _ _ (st2.add bdest) _ (.inK cv) hI3 hcur2 hpfx rfl (fun x hx => by cases hx) (by
    intro v hv cc hcc
    simp only [Ev.names, Ev.uses, List.mem_singleton] at hv
    subst hv
    have := hcnd'.2.2
    simp only [cellsIn, namesIn, List.all_cons, List.all_nil, Bool.and_true] at this
    rw [show X.cx.locs = X.pf.locs from rfl, hcc] at this
    exact Or.inl (hI2.minv.S cc this))
  rw [nxtOf_add] at hI4
  have hA5 : X.At (en ++ as.map .atom ++ [.inK cv]) (nb + (IW.bufsOf (hintsAt X.cx pos)).length) nc
      (st2.add bdest).fresh (a2.add (· = X.fp + bdest)) :=
    ⟨hI4.cong rfl rfl hhq2 (grows_refl _) rfl rfl
      ⟨fun c h => hI4.minv.S c h, fun o k h => hI4.minv.H o k h, fun c h => hI4.minv.ones c h⟩,
      by rw [calls_inK, calls_atomsEv]; exact hA.calls, fun hh => (hres2 (hA.res hh)).1, hA.lastU⟩
  have hW3 : ∀ cc, st2.has cc = true → (a2.add (· = X.fp + bdest)).W (X.fp + cc) :=
    fun cc hcc => Or.inl (hI2.minv.S cc hcc)
  have hnoh1 := hX.noHint hpos1 (by simpa using noHints_at hnh1 (i := 0) (by omega))
    (a2.add (· = X.fp + bdest))
  have hbelse : elseAt pos zero hasElse ≤ pos + stmtSize (.ite h c bdest sfp zero hasElse edest one nonzero) := by
    cases hasElse <;> simp [elseAt, stmtSize] <;> omega
  have hjc : ∀ ws : List MSt, (joinAll (st2.add bdest) ws).cur = none := fun ws => by
    cases ws <;> exact hcur2
  have hjq : (joinAll (st2.add bdest) [stZ', stN]).bq = st2.bq ∧
      (joinAll (st2.add bdest) [stZ', stN]).cq = st2.cq := ⟨(joinAll_q _ _).1, (joinAll_q _ _).2.1⟩
  have hjres : ∀ w ∈ [stZ', stN], w.res = true → (joinAll (st2.add bdest) [stZ', stN]).res = true :=
    (joinAll_q _ _).2.2.2
  -- the walk's state at the join from that at the end of a way
  have hjoin : ∀ (w : MSt) (en' : List Ev) (nb' nc' : ℕ) (a' : Track), w ∈ [stZ', stN] →
      sameBufs X.cx (st2.add bdest) w = true → w.cur = none → (X.withTab t).At en' nb' nc' w a' →
      LeanVM.Compiler.Grows (a2.add (· = X.fp + bdest)) a' →
      (X.withTab t).At en' nb' nc' (joinAll (st2.add bdest) [stZ', stN]) a' := fun w en' nb' nc' a' hw hs hwc hAw hg =>
    hAw.join (hI3.minv.mono hg) hw hs (by rw [hwc]; exact hcur2.symm) hhq2
  have hoff : c < maxCells := by
    obtain ⟨op, -, hof, hsm⟩ := hX.op h1
    cases hof
    exact hsm.1
  rcases jump_tracked X hX (pos + 1) c bdest sfp h1 _ _ (jumpAt_cond hX hoff hjmp)
      (fun d fv ⟨_, _, hd, hf, _⟩ => ⟨X.pc0 + elseAt pos zero hasElse, X.fp,
        by rw [hd, tgt_limb]; rfl, by rw [hf, limb_ofK],
        hX.end_lt h0 (by omega), hX.fp_lt⟩)
      _ _ hnoh1 (hW3 _ hcnd'.1) (Or.inr rfl) (hW3 _ hcnd'.2.1) with
    ⟨⟨hM0, hcv, hcz⟩, T1⟩ | ⟨d, fv, pc', fp', ⟨hM0, hcv, hd, hf, hk⟩, e1, e2, T1⟩
  · -- the zero way
    rw [show X.pc0 + (pos + 1) + 1 = X.pc0 + (pos + 2) by omega,
      show X.pc0 + (pos + 1) = X.pc0 + pos + 1 by omega] at T1
    simp only [hcv, ↓reduceIte] at hpb hcont
    have hopsS : opsS X.σ (.ite h c bdest sfp zero hasElse edest one nonzero)
        (as.map Stmt.atom ++ Stmt.ite cv z n :: rest) = (setJump + (opsL X.σ zero z).1 +
          (if hasElse && (opsL X.σ zero z).2 then setJump else 0), rest, (opsL X.σ zero z).2) := by
      simp only [opsS, hcsk, hcv, ↓reduceIte]
    have hopsS' : (opsS X.σ (.ite h c bdest sfp zero hasElse edest one nonzero)
        (as0.map Stmt.atom ++ (as.map Stmt.atom ++ Stmt.ite cv z n :: rest))).2.1 = rest := by
      simp only [opsS, hcs, hcv, ↓reduceIte]
    have hpbS : pbS X.cx X.σ (.ite h c bdest sfp zero hasElse edest one nonzero)
        (as.map Stmt.atom ++ Stmt.ite cv z n :: rest) pos = bufsAt X.cx pos ++ pbL X.cx X.σ zero z (pos + 2) := by
      simp only [pbS, hcsk, hcv, ↓reduceIte]
    have TZ := hz hM0 (pos + 2) 0 z z ((st2.add bdest).fresh) stZ _ (fun _ _ _ => False)
      (en ++ as.map .atom ++ [.inK cv]) (nb + (IW.bufsOf (hintsAt X.cx pos)).length) nc
      (a2.add (· = X.fp + bdest)) Kb Fpost hzat hZ hcz (fun _ _ _ h => h.elim) ⟨[], rfl⟩ hA5 hpb
      (by rw [hpbS, List.append_assoc] at hpr; exact hpr.drop)
      (by rw [hpbS, List.length_append] at hlen; simp only [bufsAt] at hlen; omega)
      (fun ho hr => hF1 (by rw [hopsS]; exact ho) (hjres stZ' (by simp) (by rw [hZres]; exact hr)))
      (fun ho => hF2 (by rw [hopsS]; exact ho)) (fun _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _))
      (fun v hv => hsk v (by
        rw [pathSels_atoms]
        exact sels1_pathSels X.σ _ _ v (by simp only [sels1, hcv, ↓reduceIte]; exact hv)))
    refine TOut.pre T0 hg3 (TOut.pre T1 (grows_refl _) ?_)
    refine TZ.bindG (fun a1 hga1 hN1 => ?_) (fun d f a1 hk => ?_)
    swap
    · obtain ⟨_, _, _, _, _, hf⟩ := hk; exact hf.elim
    obtain ⟨hoz, enZ, ncZ, hAZ, hpZ, hnext⟩ := hN1
    have hpZ' := hpZ.nil_eq
    obtain ⟨Ez, hEz, -⟩ := ((look_block zero (pos + 2) 0 z _ stZ hZ hpb.ns).1 hoz)
    have hrest : X.PathK enZ rest K := hcont Ez hEz enZ hpZ'
    have hnbe : nb + (IW.bufsOf (hintsAt X.cx pos)).length + (pbL X.cx X.σ zero z (pos + 2)).length =
        nb + (pbS X.cx X.σ (.ite h c bdest sfp zero hasElse edest one nonzero)
          (as.map Stmt.atom ++ Stmt.ite cv z n :: rest) pos).length := by
      rw [hpbS, List.length_append]; simp only [bufsAt]; omega
    rw [hnbe] at hAZ
    have hZc : stZ.cur = none := chkL_cur _ _ _ _ _ _ hZ
    cases hasElse with
    | false =>
      obtain ⟨hzz, rfl, rfl⟩ := hZn rfl
      subst stZ'
      simp only [Bool.false_eq_true, ↓reduceIte] at hnext
      refine (TOut.refl (X := X) (e := pos + 2 + blockSize zero) ⟨by rw [hopsS]; exact hoz,
        ⟨[], by rw [hopsS']; rfl⟩, enZ, ncZ, hjoin stZ _ _ _ _ (by simp) hsZ hZc hAZ hga1, hrest,
        by rw [hopsS']; exact hnext⟩).cast_e (by simp [stmtSize]; omega)
    | true =>
      obtain ⟨hone, hsfp, rfl, -⟩ := hZe rfl
      simp only [↓reduceIte] at hnext hnat
      obtain ⟨hs2, hj2⟩ := hnext
      simp only [codeAt_cons] at hnat
      obtain ⟨hat2, hat3, -⟩ := hnat
      obtain ⟨hpos2, -⟩ := hX.code hat2
      obtain ⟨hpos3, -⟩ := hX.code hat3
      have hnoh2 := hX.noHint hpos2 (by simpa using noHints_at (hnh2 rfl) (i := 0) (by omega)) a1
      have T2 := instr_tracked X hX _ _ hat2 rfl hs2 a1 a1 (a1.add (· = X.fp + edest)) hnoh2
        (fun op hop => by cases hop; rfl)
      have hnoh3 := hX.noHint hpos3 (by simpa using noHints_at (hnh2 rfl) (i := 1) (by omega))
        (a1.add (· = X.fp + edest))
      have hWZ : ∀ cc, stZ.has cc = true → (a1.add (· = X.fp + edest)).W (X.fp + cc) :=
        fun cc hcc => Or.inl (hAZ.inv.minv.S cc hcc)
      have hq3 : elseAt pos zero true + blockSize nonzero ≤ (blockOps X.pf.fn.body 0).length := by
        have := hbelse; simp [elseAt, stmtSize] at hall ⊢; omega
      rcases jump_tracked X hX _ one edest sfp hat3 _ _ (jumpAt_reads hj2)
          (fun d fv ⟨⟨hd, hf, _⟩, _⟩ => ⟨X.pc0 + (elseAt pos zero true + blockSize nonzero), X.fp,
            by rw [hd, tgt_limb]; rfl, by rw [hf, limb_ofK], hX.end_lt h0 hq3, hX.fp_lt⟩)
          _ _ hnoh3 (hWZ _ hone) (Or.inr rfl) (hWZ _ hsfp) with
        ⟨hfalse, -⟩ | ⟨d, fv, pc3, fp3, ⟨⟨hd, hf, hnx⟩, -⟩, e1, e2, T3⟩
      · exact hfalse.elim
      obtain ⟨rfl, rfl⟩ := tgt_land hX (hX.end_lt h0 hq3) (by rw [e1, hd]) (by rw [e2, hf])
        (TSeg.bound T3 one_pos).1 (TSeg.bound T3 one_pos).2
      have hA6 := hAZ.add edest
      refine ⟨1 + 1, _, _, _, T2.trans (by
          rw [show X.pc0 + (pos + 2 + blockSize zero) + 1 = X.pc0 + (pos + 2 + blockSize zero + 1) by omega]
          exact T3), grows_add _ _, Or.inl ⟨by simp [elseAt, stmtSize]; omega, rfl, ?_⟩⟩
      refine ⟨by rw [hopsS]; exact hoz, ⟨[], by rw [hopsS']; rfl⟩, enZ, ncZ,
        hjoin _ _ _ _ _ (by simp) hsZ hZc hA6 (grows_trans hga1 (grows_add _ _)), hrest, ?_⟩
      rw [hopsS']; exact hnx
  · -- the nonzero way
    obtain ⟨rfl, rfl⟩ := tgt_land hX (q := elseAt pos zero hasElse) (hX.end_lt h0 (by omega)) (by rw [e1, hd])
      (by rw [e2, hf]) (TSeg.bound T1 one_pos).1 (TSeg.bound T1 one_pos).2
    rw [show X.pc0 + (pos + 1) = X.pc0 + pos + 1 by omega] at T1
    simp only [hcv, ↓reduceIte] at hpb hcont
    refine TOut.pre T0 hg3 (TOut.pre T1 (grows_refl _) ?_)
    cases hasElse with
    | false =>
      obtain ⟨-, rfl, rfl⟩ := hZn rfl
      simp only [Bool.false_eq_true, ↓reduceIte] at hk
      have hopsS : opsS X.σ (.ite h c bdest sfp zero false edest one nonzero)
          (as.map Stmt.atom ++ Stmt.ite cv z [] :: rest) = (setJump, rest, true) := by
        simp only [opsS, hcsk, hcv, ↓reduceIte, Bool.false_eq_true]
      have hopsS' : (opsS X.σ (.ite h c bdest sfp zero false edest one nonzero)
          (as0.map Stmt.atom ++ (as.map Stmt.atom ++ Stmt.ite cv z [] :: rest))).2.1 = rest := by
        simp only [opsS, hcs, hcv, ↓reduceIte, Bool.false_eq_true]
      have hpbS : pbS X.cx X.σ (.ite h c bdest sfp zero false edest one nonzero)
          (as.map Stmt.atom ++ Stmt.ite cv z [] :: rest) pos = bufsAt X.cx pos := by
        simp only [pbS, hcsk, hcv, ↓reduceIte, Bool.false_eq_true]
      have hpn := hpb.nil_eq
      have hrest : X.PathK (en ++ as.map .atom ++ [.inK cv]) rest K := hcont [] (by rw [walk]) _ hpn
      have hAj : (X.withTab t).At (en ++ as.map .atom ++ [.inK cv]) (nb + (IW.bufsOf (hintsAt X.cx pos)).length) nc
          (joinAll (st2.add bdest) [stZ', (st2.add bdest).fresh]) (a2.add (· = X.fp + bdest)) :=
        ⟨(hA5.inv.tabTo (t := t) (hne rfl)).cong (by rw [hjc]; exact hcur2.symm) (by rw [hjq.1, hjq.2]; rfl) hhq2
          (grows_refl _) rfl rfl (joinAll_sound hI3.minv (by simp) hA5.inv.minv), hA5.calls,
          fun hh => hjres _ (by simp) (hA5.res hh), hA5.lastU⟩
      refine TOut.cast_e (e := elseAt pos zero false) ?_
        (by simp only [elseAt, stmtSize, Bool.false_eq_true, ↓reduceIte]; omega)
      exact TOut.refl ⟨by rw [hopsS], ⟨[], by rw [hopsS']; rfl⟩,
        _, nc, by rw [hpbS]; exact hAj, hrest, by rw [hopsS']; exact hk⟩
    | true =>
      obtain ⟨-, -, -, hN⟩ := hZe rfl
      simp only [↓reduceIte] at hk hnat
      simp only [codeAt_cons] at hnat
      obtain ⟨-, -, hnzat⟩ := hnat
      have hel' : pos + 1 + 1 + blockSize zero + 1 + 1 = elseAt pos zero true := by simp [elseAt]
      rw [hel'] at hnzat
      have hopsS : opsS X.σ (.ite h c bdest sfp zero true edest one nonzero)
          (as.map Stmt.atom ++ Stmt.ite cv z n :: rest) = (setJump + (opsL X.σ nonzero n).1, rest,
            (opsL X.σ nonzero n).2) := by
        simp only [opsS, hcsk, hcv, ↓reduceIte]
      have hopsS' : (opsS X.σ (.ite h c bdest sfp zero true edest one nonzero)
          (as0.map Stmt.atom ++ (as.map Stmt.atom ++ Stmt.ite cv z n :: rest))).2.1 = rest := by
        simp only [opsS, hcs, hcv, ↓reduceIte]
      have hpbS : pbS X.cx X.σ (.ite h c bdest sfp zero true edest one nonzero)
          (as.map Stmt.atom ++ Stmt.ite cv z n :: rest) pos =
            bufsAt X.cx pos ++ pbL X.cx X.σ nonzero n (elseAt pos zero true) := by
        simp only [pbS, hcsk, hcv, ↓reduceIte]
      have hel : elseAt pos zero true = pos + 2 + blockSize zero + 2 := by simp [elseAt]
      have TN := hn hM0 (elseAt pos zero true) 0 n n ((st2.add bdest).fresh) stN _ (fun _ _ _ => False)
        (en ++ as.map .atom ++ [.inK cv]) (nb + (IW.bufsOf (hintsAt X.cx pos)).length) nc
        (a2.add (· = X.fp + bdest)) Kb Fpost hnzat (by rw [hel]; exact hN) hk
        (fun _ _ _ h => h.elim) ⟨[], rfl⟩ hA5 hpb
        (by rw [hpbS, List.append_assoc] at hpr; exact hpr.drop)
        (by rw [hpbS, List.length_append] at hlen; simp only [bufsAt] at hlen; omega)
        (fun ho hr => hF1 (by rw [hopsS]; exact ho) (hjres stN (by simp) hr))
        (fun ho => hF2 (by rw [hopsS]; exact ho)) (fun _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _))
        (fun v hv => hsk v (by
          rw [pathSels_atoms]
          exact sels1_pathSels X.σ _ _ v (by simp only [sels1, hcv, ↓reduceIte]; exact hv)))
      refine TN.bindG (e2 := pos + stmtSize (.ite h c bdest sfp zero true edest one nonzero))
        (fun a1 hga1 hN1 => ?_) (fun d f a1 hk => ?_)
      swap
      · obtain ⟨_, _, _, _, _, hf⟩ := hk; exact hf.elim
      obtain ⟨hon, enN, ncN, hAN, hpN, hnext⟩ := hN1
      obtain ⟨En, hEn', -⟩ := ((look_block nonzero _ 0 n _ stN hN hpb.ns).1 hon)
      have hrest : X.PathK enN rest K := hcont En hEn' enN hpN.nil_eq
      have hnbe : nb + (IW.bufsOf (hintsAt X.cx pos)).length +
          (pbL X.cx X.σ nonzero n (elseAt pos zero true)).length =
          nb + (pbS X.cx X.σ (.ite h c bdest sfp zero true edest one nonzero)
            (as.map Stmt.atom ++ Stmt.ite cv z n :: rest) pos).length := by
        rw [hpbS, List.length_append]; simp only [bufsAt]; omega
      rw [hnbe] at hAN
      refine (TOut.refl (X := X) (e := elseAt pos zero true + blockSize nonzero)
        ⟨by rw [hopsS]; exact hon, ⟨[], by rw [hopsS']; rfl⟩, enN, ncN,
          hjoin stN _ _ _ _ (by simp) (hsN rfl) (chkL_cur _ _ _ _ _ _ hN) hAN hga1, hrest,
          by rw [hopsS']; exact hnext⟩).cast_e (by simp [elseAt, stmtSize]; omega)

theorem ts_ite (hX : X.Ok) (hH : HeadTrackedStmt) (hEn : EnterStmt) {ck : List (Opcode → ℕ)}
    {kret khalt : Prop} {h : List LHint} {c bdest sfp : Cell} {zero : List PStmt} {hasElse : Bool}
    {edest one : Cell} {nonzero : List PStmt} (hz : X.TL ck X.Fin kret khalt zero)
    (hn : X.TL ck X.Fin kret khalt nonzero) :
    X.TS ck X.Fin kret khalt (.ite h c bdest sfp zero hasElse edest one nonzero) :=
  ts_iteTo hX hH hEn (t := X.tab) (fun _ => hz) (fun _ => hn) fun _ _ h => h

end IW

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.IW.ts_ite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.IW.ts_ite

/-- info: 'LeanVM.Compiler.Complete.IW.drain_stmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.IW.drain_stmt

/-- info: 'LeanVM.Compiler.Complete.IW.enter_stmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.IW.enter_stmt
