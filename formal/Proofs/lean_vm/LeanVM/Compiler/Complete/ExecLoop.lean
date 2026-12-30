/-
  LeanVM.Compiler.Complete.ExecLoop

  A loop helper's closing call runs tracked (`ts_loop`).
-/

module

public import LeanVM.Compiler.Complete.ExecCallTS

/-!
# A loop helper's closing call, tracked

The check's state through the closing call (`loop_parse`), its instructions before its jump (the
entry word, the arguments and the frame words written into the next frame, `Ok.nf_write`), and the
jump: entered, the next iteration runs at the next frame (the instance's last callee, its
`InstTracked` from the instance's environment) and returns for this frame, the instance's run done
(`fin_next_loop`); not entered, the phantom callee is passed and the path goes on to the return.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

/-- What the check's `.loopNext` case gives. -/
theorem loop_parse {cx : MCx} {h : List LHint} {callee : FnId} {nfp entry oc one : Cell} {args : List Cell}
    {consts : List (ℕ × ℕ × ℕ × ℕ)} {pos : ℕ} {exit : Bool} {cs cs' : List Stmt} {st st' : MSt}
    (hc : chkS cx (.loopNext h callee nfp entry oc one args consts) pos exit cs st = some (st', cs')) :
    ∃ st1 cv as st2, noHints cx (pos + 1) (args.length + 4) = true ∧
      drain cx st cs = some (st1, .callIf cv callee as :: cs') ∧ retNext cs' = true ∧
      fireH cx st1 (hintsAt cx pos) = some st2 ∧ cellsIn cx st2 (cv :: as) = true ∧
      as.length = args.length ∧ st' = st2.add entry ∧
      (∀ q ∈ args.zipIdx, (consts.lookup q.2).isSome = true ∨
        ((st2.add entry).has q.1 = true ∧ (st2.add entry).has one = true)) ∧
      (st2.add entry).has nfp = true ∧ (st2.add entry).has one = true ∧ (st2.add entry).has 0 = true ∧
      (st2.add entry).has 1 = true ∧ (st2.add entry).has oc = true ∧ bufsDone cx (st2.add entry) = true := by
  simp only [chkS] at hc
  obtain ⟨hnh, hc⟩ := ite_none hc
  split at hc
  · next st1 cv f as rest h1 =>
    obtain ⟨hrn, hc⟩ := ite_none hc
    split at hc
    · next st2 h2 =>
      obtain ⟨hok, hc⟩ := ite_none hc
      obtain ⟨hok2, hc⟩ := ite_none hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hok hok2
      obtain ⟨⟨rfl, hcin⟩, hal⟩ := hok
      obtain ⟨⟨⟨⟨⟨⟨hargs, hnfp⟩, hone⟩, h0⟩, h1'⟩, hoc⟩, hbd⟩ := hok2
      refine ⟨st1, cv, as, st2, by simpa using hnh, h1, by simpa using hrn, h2, hcin, hal, rfl, ?_, hnfp,
        hone, h0, h1', hoc, hbd⟩
      intro q hq
      have := List.all_eq_true.mp hargs q hq
      simpa [Bool.or_eq_true, Bool.and_eq_true] using this
    · cases hc
  · cases hc

theorem nextArgs_fold (cx : MCx) (one : Cell) (consts : List (ℕ × ℕ × ℕ × ℕ)) (st : MSt) :
    ∀ l : List (Cell × ℕ), (∀ q ∈ l, (consts.lookup q.2).isSome = true ∨ (st.has q.1 = true ∧ st.has one = true)) →
      (l.map (nextArg one consts)).foldlM (opIn cx none) st = some st
  | [], _ => rfl
  | q :: l, h => by
      have h1 : opIn cx none st (nextArg one consts q) = some st := by
        unfold nextArg
        cases hl : consts.lookup q.2 with
        | some p => simp [opIn]
        | none =>
          rcases h q List.mem_cons_self with hc | ⟨ha, ho⟩
          · rw [hl] at hc; cases hc
          · simp [opIn, need, ha, ho]
      rw [List.map_cons, List.foldlM_cons, h1]
      exact nextArgs_fold cx one consts st l (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem loopPre_eq (callee : FnId) (nfp entry one : Cell) (args : List Cell) (consts : List (ℕ × ℕ × ℕ × ℕ)) :
    loopPre callee nfp entry one args consts = LOp.set entry (.entry callee) ::
      (args.zipIdx.map (nextArg one consts) ++
        [LOp.mulNextFrame nfp one (argBase + args.length), LOp.mulNextFrame 1 one 1,
          LOp.mulNextFrame 0 one 0]) := by
  simp [loopPre]

theorem loopPre_fold (cx : MCx) {callee : FnId} {nfp entry one : Cell} {args : List Cell}
    {consts : List (ℕ × ℕ × ℕ × ℕ)} {st : MSt}
    (hargs : ∀ q ∈ args.zipIdx, (consts.lookup q.2).isSome = true ∨
      ((st.add entry).has q.1 = true ∧ (st.add entry).has one = true))
    (hn : (st.add entry).has nfp = true) (ho : (st.add entry).has one = true)
    (h0 : (st.add entry).has 0 = true) (h1 : (st.add entry).has 1 = true) :
    (loopPre callee nfp entry one args consts).foldlM (opIn cx none) st = some (st.add entry) := by
  rw [loopPre_eq, List.foldlM_cons, show opIn cx none st (.set entry (.entry callee)) = some (st.add entry) by
    simp [opIn]]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [List.foldlM_append, nextArgs_fold cx one consts _ _ hargs]
  simp [opIn, need, hn, ho, h0, h1]

theorem bufsDone_len {cx : MCx} {st : MSt} (h : bufsDone cx st = true) : st.bq.length = st.cq.length := by
  unfold bufsDone at h
  split at h
  · next st3 h3 =>
    have := (pairBufs_eq h3).2.2.2.2.2
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    rw [h.1, h.2] at this
    simpa using this
  · cases h

theorem kidPos_last {fs : FnId → ℕ} {lp : FnId → Bool} {p : ℕ × ℕ} {f : FnId} {bufs : List ℕ}
    {kids : List Tree} {k : Tree} (hl : lp f = true) (hk : kids.getLast? = some k) :
    (kidPos fs lp p f bufs (kids.map (Tree.sz fs lp)))[kids.length - 1]? =
      some (p.1 + fs f, p.2 + bufs.sum + ((kids.dropLast).map (Tree.total fs)).sum) := by
  have hfun : (Prod.fst ∘ Tree.sz fs lp) = Tree.total fs := rfl
  unfold kidPos
  simp only [hl, ↓reduceIte]
  have hlen : (basesC (p.2 + bufs.sum) (kids.map (Tree.sz fs lp)).dropLast).length = kids.length - 1 := by
    rw [length_basesC]; simp
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp [List.getLast?_map, hk, ← List.map_dropLast, List.map_map, hfun]

theorem loopPre_get (callee : FnId) (nfp entry one : Cell) (args : List Cell) (consts : List (ℕ × ℕ × ℕ × ℕ)) :
    (loopPre callee nfp entry one args consts)[args.length + 1]? =
      some (LOp.mulNextFrame nfp one (argBase + args.length)) ∧
    (loopPre callee nfp entry one args consts)[args.length + 2]? = some (LOp.mulNextFrame 1 one 1) ∧
    (loopPre callee nfp entry one args consts)[args.length + 3]? = some (LOp.mulNextFrame 0 one 0) := by
  rw [loopPre_eq]
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [List.getElem?_cons_succ, List.getElem?_append_right (by simp)]; simp)

theorem loopPre_get_arg (callee : FnId) (nfp entry one : Cell) (args : List Cell) (consts : List (ℕ × ℕ × ℕ × ℕ))
    {i : ℕ} (hi : i < args.length) :
    (loopPre callee nfp entry one args consts)[i + 1]? = some (nextArg one consts (args[i], i)) := by
  rw [loopPre_eq, List.getElem?_cons_succ, List.getElem?_append_left (by simpa using hi)]
  simp [hi]

namespace IW

variable {X : IW} {ck : List (Opcode → ℕ)}

/-- The resolved offsets of the function's instructions are below `2^28` (`checkCode`). -/
theorem Env.offs (hX : X.Ok) (hE : X.Env ck) {pos : ℕ} {o : LOp}
    (ho : (blockOps X.pf.fn.body 0)[pos]? = some o) : offsetsOkB (X.Γ.R o) = true := by
  obtain ⟨a, hp, -⟩ := hE.comp
  have hWc := hE.chk.compiled
  have hnd := hWc.nodup
  obtain ⟨htf, -, hpa, -⟩ := fnOf_spec hE.fnOf
  obtain ⟨-, hoff⟩ := code_table hp hWc hpa hE.hinted.ops
  obtain ⟨hp', he, -⟩ := hX.code ho
  have := hoff pos hp'
  rw [he] at this
  exact this

/-- **A write into the next frame** (a loop helper's closing call): its cell is on the track after it. -/
theorem Ok.nf_write (hX : X.Ok) (hE : X.Env ck) {pos : ℕ} {o : LOp}
    (ho : (blockOps X.pf.fn.body 0)[pos]? = some o) {op : LeanVM.Prover.Exec.Op}
    (hop : X.C.ops[X.pc0 + pos]? = some op) {b1 b2 : Track} (hOA : LeanVM.Prover.Exec.OpAt X.M X.fp b1 op b2) :
    (∀ x y z, o = .mulNextFrame x y z → b2.W (X.fp + (X.frame + z))) ∧
      (∀ z c0 c1 c2, o = .setNextFrame z c0 c1 c2 → b2.W (X.fp + (X.frame + z))) := by
  have hs := hX.opOf ho hop
  have hoff := hE.offs hX ho
  obtain ⟨op', hop', hof, hsm⟩ := hX.op ho
  rw [hop] at hop'
  obtain rfl := Option.some.inj hop'
  have hm : (2 : ℕ) ^ 28 ≤ 2 ^ 63 := by norm_num
  refine ⟨fun x y z e => ?_, fun z c0 c1 c2 e => ?_⟩
  · subst e
    cases hof with
    | mulNextFrame =>
      rename_i z'
      simp only [OpSmall, maxCells_eq] at hsm
      simp only [Site.R, resolveOp, offsetsOkB, decide_eq_true_eq] at hoff
      obtain ⟨-, -, e3⟩ := hs
      rw [show X.Γ.frame = X.frame from rfl] at hoff e3
      have : z' = X.frame + z := gpow_inj (by omega) (by omega) e3
      subst this
      rw [hOA.2]
      exact Or.inr (Or.inr (Or.inr rfl))
  · subst e
    cases hof with
    | setNextFrame =>
      rename_i z' k
      simp only [OpSmall, maxCells_eq] at hsm
      simp only [Site.R, resolveOp, offsetsOkB, decide_eq_true_eq] at hoff
      obtain ⟨e1, -⟩ := hs
      rw [show X.Γ.frame = X.frame from rfl] at hoff e1
      have : z' = X.frame + z := gpow_inj (by omega) (by omega) e1
      subst this
      rw [hOA]
      exact Or.inr rfl

theorem fin_next_loop (hX : X.Ok) (hlp : X.W.core.loop X.f = true) {k : Tree}
    (hk : X.kids.getLast? = some k) :
    X.I.cur + X.bufs.sum + ((X.kids.dropLast).map (Tree.total X.W.fsB)).sum +
      (k.total X.W.fsB - k.block X.W.fsB X.W.core.loop) =
      X.I.cur + (X.I.t.total X.W.fsB - X.I.t.block X.W.fsB X.W.core.loop) := by
  obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp hk
  have hkb := block_le_total (fs := X.W.fsB) (lp := X.W.core.loop) k
  rw [hX.node, total_node, block_node, totalKids_eq_sum]
  simp only [nodeBlock, hlp, ↓reduceIte, hl, List.dropLast_concat, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, lastBlock, List.getLast?_concat,
    Option.map_some, Option.getD_some, Tree.sz]
  omega

/-- **A loop helper's closing call, tracked**: entered, the next iteration's run returns for this
frame (the instance's run done); not entered, the path goes on to the return. -/
theorem ts_loop (hX : X.Ok) (hE : X.Env ck) (hH : HeadTrackedStmt) (hEn : EnterStmt) {h : List LHint}
    {callee : FnId} {nfp entry oc one : Cell} {args : List Cell} {consts : List (ℕ × ℕ × ℕ × ℕ)}
    (hmem : callee ∈ loopNexts X.pf.fn.body) :
    X.TS ck X.Fin (X.f ≠ 1) (X.f = 1) (.loopNext h callee nfp entry oc one args consts) := by
  intro pos exit cs csk csk' st st' next kj en nb nc a K Fpost hat hc hcpl hkb hcur hA hp hpr hlen hF1 hF2
    hex hsl _
  obtain ⟨st1, cv, as1, st2, hnh, h1, hrn, h2, hcin, hal, rfl, hargsOk, hnfpS, honeS, h0S, h1S, hocS, hbdS⟩ :=
    loop_parse hc
  obtain ⟨rfl, hlpX⟩ : callee = X.tf.core.id ∧ X.tf.core.loop = true := by
    have hl := hE.loopOk
    simp only [loopB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hl
    exact hl.2 callee hmem
  have hlp : X.W.core.loop X.f = true := by rw [Program.loop_of_find? hX.find]; exact hlpX
  obtain ⟨hop, -, -⟩ := fireH_spec h2
  -- the instructions
  have hat' : CodeAt (blockOps X.pf.fn.body 0) pos
      (loopPre X.f nfp entry one args consts ++ [LOp.jump oc entry nfp]) := by
    simpa [stmtOps] using hat
  obtain ⟨hatP, hatJ1⟩ := codeAt_append.mp hat'
  obtain ⟨hatJ, -⟩ := codeAt_cons.mp hatJ1
  have hlenP : (loopPre X.f nfp entry one args consts).length = args.length + 4 := by
    simp [loopPre]
  have h0 : (blockOps X.pf.fn.body 0)[pos]? = some (LOp.set entry (.entry X.f)) := by
    have := hatP 0 (by omega)
    simpa [loopPre] using this
  obtain ⟨hpos, -⟩ := hX.code h0
  obtain ⟨hposJ, -⟩ := hX.code hatJ
  obtain ⟨opJ, -, hofJ, hsmJ⟩ := hX.op hatJ
  cases hofJ
  simp only [OpSmall] at hsmJ
  -- the head
  have hpb : pbS X.cx X.σ (.loopNext h X.f nfp entry oc one args consts) csk pos =
      IW.bufsOf (hintsAt X.cx pos) := rfl
  have hpairs : X.PairsAt pos nb := by rw [hpb] at hpr; exact hpr.take
  obtain ⟨as', hcsk', hbd⟩ := drain_bq h1
  have hres2 : st.res = true → st2.res = true ∧ IW.bufsOf (hintsAt X.cx pos) = [] := fun r =>
    ⟨((fireH_bq h2).2 ((hbd.2 r).2)).2, ((fireH_bq h2).2 ((hbd.2 r).2)).1⟩
  have hnxt : IW.bufsOf (hintsAt X.cx pos) ≠ [] → X.nxtOf nb nc = X.I.cur + (X.bufs.take nb).sum := by
    intro hne
    exact nxtOf_nil (hA.take_nil fun r => hne (hres2 r).2) nb
  obtain ⟨as, a2, rfl, hhint, hg2, hI2⟩ := hH X hX pos hpos _ _ st st1 st2 h1 h2 hop en nb _ a hA.inv
    hp.lead hpairs hnxt
  rw [nxtOf_add] at hI2
  obtain ⟨as0, rfl⟩ := hcur
  have hcur2 : st2.cur = none := by rw [(fireH_cur h2).1]; exact drain_cur h1
  set nb1 := nb + (IW.bufsOf (hintsAt X.cx pos)).length with hnb1
  have hcsk : ctrlSplit (as.map Stmt.atom ++ Stmt.callIf cv X.f as1 :: csk') = some (.callIf cv X.f as1, csk') := by
    rw [ctrlSplit_atoms]; rfl
  have hcs' : ctrlSplit (as0.map Stmt.atom ++ (as.map Stmt.atom ++ Stmt.callIf cv X.f as1 :: csk')) =
      some (.callIf cv X.f as1, csk') := by
    rw [ctrlSplit_atoms]; exact hcsk
  rcases hks : X.ksOf ck nc with _ | ⟨⟨kfp, ckj⟩, ks'⟩
  · simp [cplS, hcs', hks] at hcpl
  simp only [cplS, hcs', hks] at hcpl
  obtain ⟨hkf, hseg, hjmp⟩ := hcpl
  obtain ⟨hkfp, hks1⟩ := ksOf_cons hks
  -- the closing call's straight-line instructions
  have hloop := loopPre_eq X.f nfp entry one args consts
  obtain ⟨a3, hs3, hg3, hn3, hc3, hm3, hops3⟩ := hX.seg_run_m _ _ pos (by rw [← hloop]; exact hatP)
    (fun o' ho' => by
      rw [← hloop] at ho'
      simp only [loopPre, List.mem_append, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at ho'
      rcases ho' with (rfl | ⟨q, -, rfl⟩) | rfl | rfl | rfl
      · rfl
      · unfold nextArg; split <;> rfl
      · rfl
      · rfl
      · rfl)
    (by rw [← hloop]; exact hseg)
    (fun i hi => by
      have := noHints_at hnh (i := i) (by simp at hi; omega)
      rwa [show pos + 1 + i = pos + 1 + i from rfl] at this)
    (fun o' ho' x first dst e => by
      rw [← hloop] at ho'
      subst e
      simp only [loopPre, List.mem_append, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at ho'
      rcases ho' with (h | ⟨q, -, hq⟩) | h | h | h
      · cases h
      · unfold nextArg at hq; split at hq <;> cases hq
      · cases h
      · cases h
      · cases h)
    (by rw [← hloop]; exact loopPre_fold X.cx hargsOk hnfpS honeS h0S h1S) hhint hg2 hI2.minv hI2.tables
  have hI3 : X.WInv (en ++ as.map .atom) nb1 (X.nxtOf nb1 nc) (st2.add entry) a3 :=
    hI2.bump rfl rfl rfl hI2.hq hg3 (hn3.trans hI2.next) hc3 hm3
  -- the events: the condition, then the call (entered or not), then the return of nothing
  have hcur3 : (st2.add entry).cur = none := hcur2
  set e : Ev := if X.σ cv = 0 then .skip X.f as1 else .call X.f as1 [] with he_def
  set cl : Call := ⟨X.f, as1, [], decide (X.σ cv ≠ 0)⟩ with hcl_def
  have he : e.call? = some cl := by
    by_cases hz : X.σ cv = 0 <;> simp [he_def, hcl_def, hz, Ev.call?]
  obtain ⟨hpf, hpk⟩ := PathK.stmt (E := [.inK cv, e]) hp (by rw [walk1])
  have hwr := walk_retNext_nil X.σ hrn
  have hes : en ++ as.map .atom ++ [.inK cv] ++ [e] = X.es ∧ ([] : List V) = X.vs := by
    have := hpk; unfold PathK at this; rw [hwr] at this; simpa using this
  set en1 := en ++ as.map .atom ++ [.inK cv] with hen1
  have hpfx1 : en1 ++ [e] <+: X.es := by rw [hes.1]
  have hI4 := hEn X hX _ _ _ (st2.add entry) a3 (.inK cv) hI3 hcur3 ((List.prefix_append _ _).trans hpfx1) rfl
    (fun x h => by cases h) (by
      intro v hv cc hcc
      simp only [Ev.names, Ev.uses, List.mem_singleton] at hv
      subst hv
      exact hm3.S cc (MSt.has_add.mpr (Or.inr (cellsIn_mem hcin List.mem_cons_self hcc))))
  have hcl1 : (calls en1).length = nc := by rw [hen1, calls_inK, calls_atomsEv]; exact hA.calls
  have hcj := calls_getElem_of_prefix he hpfx1
  rw [hcl1] at hcj
  have hcallsE : (calls X.es).length = nc + 1 := by
    rw [← hes.1, calls_snoc_call he]; simp [hcl1]
  obtain ⟨k, hkk, hkn, hkv⟩ := (kidsValid_getW hE.kidsValid).2 _ cl hcj
  have hlenK : X.kids.length = nc + 1 := by rw [(kidsValid_getW hE.kidsValid).1, hcallsE]
  have hlastK : X.kids.getLast? = some k := getLast?_of_getElem? hkk hlenK.symm
  have hnbE : (bufHints en1).length = nb1 := by
    have hb4 : (bufHints en1).length + (st2.add entry).bq.length = nb1 + (st2.add entry).cq.length :=
      hI4.bufs
    have := bufsDone_len hbdS; omega
  have hbe : bufHints [e] = [] := by rw [he_def]; split <;> rfl
  have hnb1 : nb1 = X.bufs.length := by
    rw [← hnbE, ← hX.nbufs, ← hes.1]
    simp only [bufHints, List.filterMap_append] at hbe ⊢
    rw [hbe, List.append_nil]
  obtain ⟨htfX, -, -, -⟩ := fnOf_spec hE.fnOf
  have hfs : X.W.fsB X.f = X.frame := World.fsB_of_find ⟨X.tf, htfX, rfl⟩
  have hkfpv : kfp = X.fp + X.frame := by
    have hne : X.I.t.kids ≠ [] := by rw [hX.node]; simp [Memory.Tree.kids]; intro h; simp [h] at hlenK
    have hgl := honest_kidFps_getLast? hE.inst (by rw [hX.node]; exact hlp) hne
    rw [show X.I.t.name = X.f by rw [hX.node]; rfl, hfs] at hgl
    have hlen' : X.I.kidFps.length = nc + 1 := by rw [hE.frame.len, hcallsE]
    rw [getLast?_of_getElem? hkfp hlen'.symm] at hgl
    exact Option.some.inj hgl
  have hkp := kidPos_last (fs := X.W.fsB) (lp := X.W.core.loop) (p := (X.I.fp, X.I.cur)) (f := X.f)
    (bufs := X.bufs) hlp hlastK
  rw [hlenK, Nat.add_sub_cancel] at hkp
  obtain ⟨J, hJ, hJt, hJfp, hJcur⟩ := insts_kid_cur (fs := X.W.fsB) (lp := X.W.core.loop) (H := X.W.hdrB) X.T _
    X.hdr X.I hE.inst _ k _ (by rw [hX.node]; exact hkk) (by rw [hX.node]; exact hkp)
  simp only at hJfp hJcur
  rw [hfs] at hJfp
  -- the jump
  have hnoJ := hX.noHint hposJ (by
    have := noHints_at hnh (i := args.length + 3) (by omega)
    rwa [show pos + 1 + (args.length + 3) = pos + (loopPre X.f nfp entry one args consts).length by omega]
      at this) a3
  have hW3 : ∀ c', (st2.add entry).has c' = true → a3.W (X.fp + c') := fun c' h => hm3.S c' h
  have hnc1 : X.kidsB.take (nc + 1) = X.kidsB.take nc := by
    have : X.kidsB.length = nc := by unfold kidsB; simp [hlp, hlenK]
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  rcases jump_tracked X hX _ oc entry nfp hatJ _ _ (jumpAt_reads hjmp)
      (fun d fv ⟨⟨_, hd, hf, _⟩, _⟩ => ⟨X.W.ent X.f, kfp, by rw [hd, limb_ofK]; rfl, by rw [hf, limb_ofK],
        Env.ent_lt hX hE htfX, by rw [hkfpv]; exact hX.nextFrame⟩)
      a3 a3 hnoJ (hW3 _ hocS) (hW3 _ (MSt.has_add.mpr (Or.inl rfl))) (hW3 _ hnfpS) with
    ⟨⟨hnt, hnext⟩, TJ⟩ | ⟨d, fv, pc', fp', ⟨⟨htk', hd, hf, r, hkr, hrr, hkret⟩, -, -⟩, e1, e2, TJ⟩
  · -- not entered: the path goes on to the return
    have hz : X.σ cv = 0 := by simpa [callTaken] using hnt
    have htF : cl.taken = false := by simp [hcl_def, hz]
    obtain ⟨⟨fph, σph, rfl⟩, -⟩ := kidsValid_getP hE.kidsValid _ cl _ hcj hkk htF
    have hWI : X.WInv (en1 ++ [e]) nb1 (X.nxtOf nb1 (nc + 1)) (st2.add entry) a3 := by
      refine WInv.call hX hI4 hcur3 he hpfx1 (fun _ h => h) hI4.minv hcur3 hI4.hq (by omega)
        (by rw [hI4.next]; simp only [nxtOf, hnc1]) (fun s' => ?_) (fun x b hx hxb hb => ?_)
        hnbE.le (fun v hv cc hcc => ?_)
      · rw [hcl1, kps_headD hkk]; simpa [Tree.pops] using hI4.cur s'
      · rw [hcl1, kss_headD hkk] at hx
        simp only [Tree.steps, List.append_nil] at hx
        apply hI4.written x b _ hxb hb
        rw [dsteps_all hX hcur3 hnbE.le]
        exact hx
      · have hv' : v ∈ as1 := by
          by_cases hz' : X.σ cv = 0 <;> simp [he_def, hz', Ev.names, Ev.uses] at hv <;> exact hv
        exact hW3 cc (MSt.has_add.mpr (Or.inr (cellsIn_mem hcin (List.mem_cons_of_mem _ hv') hcc)))
    have hopsT : (opsS X.σ (.loopNext h X.f nfp entry oc one args consts)
        (as.map Stmt.atom ++ Stmt.callIf cv X.f as1 :: csk')).2.2 = true := by
      simp [opsS, hcsk, callTaken, hz]
    have hopsC : (opsS X.σ (.loopNext h X.f nfp entry oc one args consts)
        (as0.map Stmt.atom ++ (as.map Stmt.atom ++ Stmt.callIf cv X.f as1 :: csk'))).2.1 = csk' := by
      simp [opsS, hcs']
    refine ⟨(loopPre X.f nfp entry one args consts).length + 1, _, _, a3,
      hs3.trans (by
        rw [show X.pc0 + (pos + 1 + (args.zipIdx.map (nextArg one consts) ++
            [LOp.mulNextFrame nfp one (argBase + args.length), LOp.mulNextFrame 1 one 1,
              LOp.mulNextFrame 0 one 0]).length) = X.pc0 + (pos + (loopPre X.f nfp entry one args consts).length)
            by rw [hlenP]; simp; omega]
        exact TJ), fun x hx => hg3 _ (hg2 _ hx), Or.inl ⟨?_, rfl, hopsT, ⟨[], by rw [hopsC]; rfl⟩, en1 ++ [e], nc + 1,
        ⟨by rw [hpb]; exact hWI, by rw [calls_snoc_call he, List.length_append, hcl1]; rfl,
          fun hh => by rw [hnc1] at hh; exact (hres2 (hA.res hh)).1,
          fun _ hn c' hc' => by
            rw [getLast?_of_getElem? hcj hn,
              Option.mem_def, Option.some.injEq] at hc'
            rw [← hc']; exact htF⟩,
        by rw [show en1 ++ [e] = en ++ as.map .atom ++ [.inK cv, e] by simp [hen1]]; exact hpk,
        by simp only [hopsC, hks1]; exact hnext⟩⟩
    simp only [stmtSize]; rw [hlenP]; omega
  · -- entered: the next iteration's run, which returns for this frame
    have hz : X.σ cv ≠ 0 := by simpa [callTaken] using htk'
    have htT : cl.taken = true := by simp [hcl_def, hz]
    have hops := hX.ops_le
    obtain ⟨hpc', hfp'⟩ := TSeg.bound TJ one_pos
    rw [hd, limb_ofK, show X.Γ.ent X.f = X.W.ent X.f from rfl] at e1
    rw [hf, limb_ofK] at e2
    have hent : X.W.ent X.f < X.C.ops.size := Env.ent_lt hX hE htfX
    have hmax : maxCells ≤ 2 ^ 63 := maxCells_le
    have hnf := hX.nextFrame
    obtain rfl : pc' = X.W.ent X.f := gpow_inj (by omega) (by omega) e1
    obtain rfl : kfp = fp' := (gpow_inj (by omega) (by omega) e2).symm
    have hJk : J.fp = kfp := by rw [hJfp, hkfpv]
    -- the callee is this function at the next frame
    obtain ⟨g', σ', bufs', kids', rfl⟩ : ∃ g' σ' bufs' kids', k = .node g' σ' bufs' kids' := by
      have hv := hkv htT
      cases k with
      | phantom => exact hv.elim
      | node g' σ' bufs' kids' => exact ⟨g', σ', bufs', kids', rfl⟩
    obtain ⟨fn, hfind, hpar, es', vs', hw', hvs', -, -⟩ := hkv htT
    have hg' : g' = X.f := by have := hkn; simp [Memory.Tree.name, hcl_def] at this; exact this
    subst hg'
    rw [hX.find] at hfind
    obtain rfl := Option.some.inj hfind
    have hJn : J.t.name = X.f := by rw [hJt]; rfl
    have hparl : X.tf.core.params.length = args.length := by
      have := congrArg List.length hpar; simp [hcl_def] at this; omega
    have hJfp' : X.I.kidFps[nc]? = some J.fp := by rw [hJk]; exact hkfp
    have hwr : ∀ (j : ℕ) (o : LOp), (loopPre X.f nfp entry one args consts)[j]? = some o →
        (∀ x y z, o = LOp.mulNextFrame x y z → a3.W (X.fp + (X.frame + z))) ∧
          (∀ z c0 c1 c2, o = LOp.setNextFrame z c0 c1 c2 → a3.W (X.fp + (X.frame + z))) := by
      intro j o hj
      obtain ⟨hjl, hjo⟩ := List.getElem?_eq_some_iff.mp hj
      have hc := hatP j hjl
      rw [hjo] at hc
      obtain ⟨b1, b2, op, hop, hOA, hg⟩ := hops3 j (by rw [hloop] at hjl; simpa using hjl)
      have := hX.nf_write hE hc hop hOA
      exact ⟨fun x y z e' => hg _ (this.1 x y z e'), fun z c0 c1 c2 e' => hg _ (this.2 z c0 c1 c2 e')⟩
    have hpreJ : InstPre X.W X.T X.L X.C J (X.pre ++ X.stepsOf en1) (X.pops ++ X.popsOf en1) a3 := {
      next := by
        rw [hI4.next, hJcur, hnb1, nxtOf_all]
        unfold kidsB
        simp only [hlp, ↓reduceIte]
        rw [List.take_of_length_le (by simp [hlenK])]
      cur := hI4.cur
      entry := by
        intro tf htf hname c' hc'
        obtain rfl : tf = X.tf := eq_of_name hE.chk.compiled.nodup
          htf htfX (by rw [hname, hJn])
        rw [hJk, show kfp + c' = X.fp + (X.frame + c') by rw [hkfpv]; omega]
        rcases entryS_cases hc' with hlt | ⟨-, h2', h3'⟩ | ⟨-, rfl⟩
        · have h01 : c' = 0 ∨ c' = 1 := by
            match c', hlt with
            | 0, _ => exact Or.inl rfl
            | 1, _ => exact Or.inr rfl
            | n + 2, h => exact absurd h (by simp)
          rcases h01 with rfl | rfl
          · exact (hwr _ _ (loopPre_get X.f nfp entry one args consts).2.2).1 0 one 0 rfl
          · exact (hwr _ _ (loopPre_get X.f nfp entry one args consts).2.1).1 1 one 1 rfl
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h2'
          have hi : i < args.length := by rw [← hparl]; exact Nat.lt_of_add_lt_add_left h3'
          have hj := hwr (i + 1) _ (loopPre_get_arg X.f nfp entry one args consts hi)
          unfold nextArg at hj
          split at hj
          · exact hj.2 _ _ _ _ rfl
          · exact hj.1 _ _ _ rfl
        · -- A loop helper returns nothing: its own frame pointer's cell follows its arguments'.
          have hr0 : X.tf.rets = 0 := by
            obtain ⟨-, -, hpaX, -⟩ := fnOf_spec hE.fnOf
            rw [← (hE.chk.compiled.fn X.tf htfX X.pf hpaX).retsLen X.vs (walk_retP _ hX.walk), ← hes.2]
            rfl
          rw [hparl, hr0]
          exact (hwr _ _ (loopPre_get X.f nfp entry one args consts).1).1 nfp one _ rfl
      tables := fun s hs h => hI4.tables s hs (hX.tabSees s (hJn ▸ h))
      written := fun x b hx hxb hb => hI4.written x b (by rw [dsteps_all hX hcur3 hnbE.le]; exact hx) hxb hb
      ret := fun _ => by
        obtain ⟨rpc, rfp, hr, hrpc, hrfp⟩ := hE.ret hkret
        exact ⟨rpc, rfp, by rw [hJk, show retRegs X.L (addressOfIndex kfp) = some r from hkr.1,
          ← show retRegs X.L (addressOfIndex X.fp) = some r from hrr, hr], hrpc, hrfp⟩ }
    have hkk' : X.kids[(calls en1).length]? = some (.node X.f σ' bufs' kids') := by rw [hcl1]; exact hkk
    obtain ⟨post1, hplace⟩ := hX.kid_place he hpfx1 hkk'
    obtain ⟨post2, hpplace⟩ := hX.kid_pplace he hpfx1 hkk'
    rw [hcl1] at hplace
    have hpid := Ok.kid_preId hX en1
    rw [hcl1] at hpid
    obtain ⟨nJ, pcJ, fpJ, aJ, TSJ, hretJ, hpost⟩ := hE.kids _ _ J hkk hJ hJt hJfp'
      ⟨X.f, σ', bufs', kids', rfl⟩ (X.pre ++ X.stepsOf en1) (X.pops ++ X.popsOf en1)
      hpid ⟨post1, by rw [hJt]; exact hplace⟩ ⟨post2, by rw [hJt]; exact hpplace⟩ a3 hpreJ
    have hkret' : X.f ≠ 1 := hkret
    simp only [hJn, hkret', ↓reduceIte] at hretJ
    rw [hJk, show retRegs X.L (addressOfIndex kfp) = some r from hkr.1] at hretJ
    rw [hJn, hJk] at TSJ
    have hbE : (bufHints (en1 ++ [e])).length ≤ nb1 := by
      simp only [bufHints, List.filterMap_append] at hbe ⊢
      rw [hbe, List.append_nil]
      exact hnbE.le
    -- the invariant across the call
    have hWJ : X.WInv (en1 ++ [e]) nb1 aJ.next (st2.add entry) aJ := by
      refine WInv.call hX hI4 hcur3 he hpfx1 hpost.grows (hI4.minv.mono hpost.grows) hcur3 hI4.hq (by omega)
        rfl (fun s' => ?_) (fun x b hx hxb hb => ?_) hnbE.le (fun v hv cc hcc => ?_)
      · rw [hcl1, kps_headD hkk, ← hJt]; exact hpost.cur s'
      · rw [hcl1, kss_headD hkk, ← hJt] at hx
        exact hpost.written x b hx hxb hb
      · have hv' : v ∈ as1 := by
          by_cases hz' : X.σ cv = 0 <;> simp [he_def, hz', Ev.names, Ev.uses] at hv <;> exact hv
        exact hpost.grows _ (hW3 cc (MSt.has_add.mpr (Or.inr (cellsIn_mem hcin (List.mem_cons_of_mem _ hv') hcc))))
    have hFin : X.Fin aJ := by
      refine ⟨?_, fun s' => ?_, fun x b hx hxb hb => ?_, fun k' hk' => ?_⟩
      · rw [hpost.next, hJcur, hJt]; exact fin_next_loop hX hlp hlastK
      · rw [← hes.1]; exact hWJ.cur s'
      · apply hWJ.written x b _ hxb hb
        rw [dsteps_all hX hcur3 hbE, hes.1]
        exact hx
      · rw [← hes.2] at hk'; exact absurd hk' (Nat.not_lt_zero _)
    refine ⟨_, pcJ, fpJ, aJ, hs3.trans (by
        rw [show X.pc0 + (pos + 1 + (args.zipIdx.map (nextArg one consts) ++
            [LOp.mulNextFrame nfp one (argBase + args.length), LOp.mulNextFrame 1 one 1,
              LOp.mulNextFrame 0 one 0]).length) = X.pc0 + (pos + (loopPre X.f nfp entry one args consts).length)
            by rw [hlenP]; simp; omega]
        exact TJ.trans TSJ), fun x hx => hpost.grows _ (hg3 _ (hg2 _ hx)),
      Or.inr (Or.inr (Or.inl ⟨(show retRegs X.L (addressOfIndex X.fp) = some r from hrr).trans hretJ, hkret',
        hFin⟩))⟩

/-- **A loop helper's bump pointer once its callees ran, its closing call untaken**: the last
callee is a phantom, whose block is what it takes, so the bump pointer is the instance's end. -/
theorem nxtOf_loop_end (hX : X.Ok) (hE : X.Env ck) (hlp : X.W.core.loop X.f = true)
    (hu : ∀ c ∈ (calls X.es).getLast?, c.taken = false) :
    X.nxtOf X.bufs.length (calls X.es).length =
      X.I.cur + (X.I.t.total X.W.fsB - X.I.t.block X.W.fsB X.W.core.loop) := by
  have hlen := (kidsValid_getW hE.kidsValid).1
  refine nxtOf_post_loop hX hlp hlen fun k hk => ?_
  rw [Option.mem_def, List.getLast?_eq_getElem?] at hk
  have hlt : X.kids.length - 1 < (calls X.es).length := by
    have : 0 < X.kids.length := by
      rcases hk0 : X.kids with _ | ⟨_, _⟩
      · rw [hk0] at hk; simp at hk
      · simp
    omega
  have hc : (calls X.es)[X.kids.length - 1]? = some (calls X.es)[X.kids.length - 1] :=
    List.getElem?_eq_getElem hlt
  have hct := hu _ (by rw [List.getLast?_eq_getElem?, ← hlen]; exact hc)
  obtain ⟨⟨f, σ', rfl⟩, -⟩ := kidsValid_getP hE.kidsValid _ _ k hc hk hct
  rw [Tree.block, Tree.total]

end IW

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.IW.ts_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.IW.ts_loop
