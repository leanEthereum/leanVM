/-
  LeanVM.Compiler.Complete.ExecFn

  Piece A (`FnTrackedStmt`): an instance's run is tracked if its callees' are, from the block
  induction on its placed body, given its calls tracked (`CtlStmt`) and the frame words of its
  heap pointers kept shifted (`FrameWordsStmt`).
-/

module

public import LeanVM.Compiler.Complete.ExecFnOk
public import LeanVM.Compiler.Complete.ExecEnv
public import LeanVM.Compiler.Complete.ExecCall

/-!
# An instance's run tracked

`ok_of_env`: an instance in its run (`IW.Env`) at its place in the run's steps and pops holds
`IW.Ok`: the hoisted code laid out (`code_table`), the executor's table and hints (B), the frame
words (the frame family of the honest memory, `famB_ok`, `frame_honestB`), C's reservations,
D/E, the instance's steps and pops woven with its callees'.

`fn_tracked_of`: from the track at the instance's entry (`InstPre`) the walk's state at the body's
start holds (`At` at `entryS`), its `HeapBuf` hints pair with its path's (`bufs_pair`), the body
runs tracked (`block_tracked`, `kret` its frame's return but in `main`, `khalt` `main`'s end) on
the instructions' meaning on the honest memory (`CplBody` of the frame family, its callees
counted by their runs, `inst_runsW`), and the run done (`IW.Fin`) is `InstPost`.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest LeanVM.Prover.Exec

@[expose] public section

/-! ## Lemmas -/

theorem sigTable_some : ∀ (p : List TracedFn) (m : SMap (ℕ × ℕ)) (g : String),
    ((m[g]?).isSome ∨ ∃ tf ∈ p, tf.core.name = g) →
    ((p.foldl (fun m tf => m.insert tf.core.name (sigOf tf)) m)[g]?).isSome
  | [], m, g, h => by simpa using h
  | tf :: p, m, g, h => by
      refine sigTable_some p _ g ?_
      rcases h with h | ⟨tf', htf', hn⟩
      · left
        rw [KMap.getElem?_insert]
        split
        · rfl
        · exact h
      · rcases List.mem_cons.mp htf' with rfl | htf'
        · left
          rw [KMap.getElem?_insert]
          split
          · rfl
          · next hne => exact absurd hn.symm hne
        · exact Or.inr ⟨tf', htf', hn⟩

/-- A function's signature in the program's table is its own. -/
theorem sigTable_self {p : List TracedFn} (hnd : (p.map (·.core.name)).Nodup) {tf : TracedFn}
    (htf : tf ∈ p) : (sigTable p)[tf.core.name]? = some (sigOf tf) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (sigTable_some p {} tf.core.name (Or.inr ⟨tf, htf, rfl⟩))
  have hs' : (sigTable p)[tf.core.name]? = some s := hs
  obtain ⟨tf', htf', hn, rfl⟩ := sigTable_get hs'
  rw [hs', eq_of_name hnd htf' htf hn]

mutual
/-- The steps of a tree at call path `id` are its subtree's. -/
theorem steps_id (P : Core.Program) : ∀ (t : Tree) (id : List ℕ) (s : Step), s ∈ t.steps P id →
    id <+: s.id
  | .node f σ bufs kids, id, s, h => by
      simp only [Tree.steps] at h
      split at h
      · rcases weave_mem _ _ _ _ _ _ s h with ⟨l, hl, hs⟩ | ⟨hid, -⟩
        · obtain ⟨j, hj⟩ := stepsKids_id P kids id 0 l hl s hs
          exact (List.prefix_append id [j]).trans hj
        · rw [hid]
      · simp at h
  | .phantom .., _, _, h => by simp [Tree.steps] at h

/-- The steps of callees from call index `c` are the callees' subtrees'. -/
theorem stepsKids_id (P : Core.Program) : ∀ (ks : List Tree) (id : List ℕ) (c : ℕ)
    (l : List Step), l ∈ Tree.stepsKids P id c ks → ∀ s ∈ l, ∃ j, id ++ [j] <+: s.id
  | [], _, _, _, h, _, _ => by simp [Tree.stepsKids] at h
  | k :: ks, id, c, l, h, s, hs => by
      simp only [Tree.stepsKids, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨c, steps_id P k (id ++ [c]) s hs⟩
      · exact stepsKids_id P ks id (c + 1) l h s hs
end

theorem exactKids_mem {P : Core.Program} {rd : Reader} :
    ∀ {ks : List Tree}, Tree.ExactKids P rd ks → ∀ k ∈ ks, k.Exact P rd
  | [], _, _, h => (List.not_mem_nil h).elim
  | k :: ks, h, k', hk' => by
      rw [Tree.ExactKids] at h
      rcases List.mem_cons.mp hk' with rfl | hk'
      · exact h.1
      · exact exactKids_mem h.2 k' hk'

/-- An event of the path that is no call is a step of the weave, at its valuation. -/
theorem weave_ev_mem (id : List ℕ) (σ : Val) (ps : List V) :
    ∀ (ed pre : List Ev) (kss : List (List Step)) (e : Ev), e ∈ ed →
      ∃ s ∈ weave id σ ps ed pre kss, s.σ = σ ∧ s.ev = e
  | [], _, _, _, h => absurd h List.not_mem_nil
  | e' :: ed, pre, kss, e, h => by
      unfold weave
      rcases List.mem_cons.mp h with rfl | h
      · split
        · exact ⟨_, List.mem_append_right _ List.mem_cons_self, rfl, rfl⟩
        · exact ⟨_, List.mem_cons_self, rfl, rfl⟩
      · split
        · obtain ⟨s, hs, h1, h2⟩ := weave_ev_mem id σ ps ed _ _ e h
          exact ⟨s, List.mem_append_right _ (List.mem_cons_of_mem _ hs), h1, h2⟩
        · obtain ⟨s, hs, h1, h2⟩ := weave_ev_mem id σ ps ed _ _ e h
          exact ⟨s, List.mem_cons_of_mem _ hs, h1, h2⟩

theorem ctx_streams {prog : LeanIsaProgram} {adv : LeanVM.Prover.Exec.Advice}
    {C : LeanVM.Prover.Exec.Ctx} (h : LeanVM.Prover.Exec.Ctx.of prog adv = .ok C) :
    C.streams = Std.HashMap.ofList (adv.streams.map fun q => (q.1, q.2.toArray)) := by
  simp only [LeanVM.Prover.Exec.Ctx.of, LeanVM.Prover.Exec.bind_ok, LeanVM.Prover.Exec.pure_ok] at h
  obtain ⟨ops, -, rfl⟩ := h
  rfl

/-! ## The walk's assumptions -/

/-- **The frame words of the heap pointers kept shifted, and of the `cellAddress` hints**, at an
instance in its run (temporary: MergeS6o's frame facts of the executed operations replace it). -/
def ShiftAddrStmt : Prop :=
  ∀ (X : IW) (ck : List (Opcode → ℕ)), X.Env ck →
    (∀ (a : Atom) (v : V), Ev.atom a ∈ X.es → ptrOf a = some v → ∀ n e,
      X.pf.locs[v]? = some (.shifted n e) →
      n < X.frame ∧ X.σ v = X.M (X.fp + n) * ofK (addressOfIndex e) ∧
        ∃ b', X.M (X.fp + n) = ofK (g ^ b') ∧ b' + e < maxCells) ∧
    (∀ pos (h : pos < X.l.code.size), ∀ q c, LHint.resolved (.cellAddress q c) ∈ X.l.code[pos].hints →
      X.fp + c < maxCells ∧ X.fp + q < X.U ∧ X.M (X.fp + q) = ofK (g ^ (X.fp + c)))

/-! ## The walk's assumptions at an instance -/

theorem addRun_rest (st : MSt) (b len : ℕ) : (st.addRun b len).H = st.H ∧
    (st.addRun b len).ones = st.ones ∧ (st.addRun b len).hq = st.hq ∧ (st.addRun b len).cur = st.cur := by
  unfold MSt.addRun
  generalize List.range len = l
  induction l generalizing st with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons k l ih => exact ih (st.add (b + k))

/-- A function's start state names no heap slot, no `1`, no hint, no atom. -/
theorem entryS_rest (tf : TracedFn) : (entryS tf).H = {} ∧ (entryS tf).ones = {} ∧
    (entryS tf).hq = [] ∧ (entryS tf).cur = none := by
  have h0 := addRun_rest ({} : MSt) 0 2
  unfold entryS
  split
  · exact h0
  · have h1 := addRun_rest (({} : MSt).addRun 0 2) 2 tf.core.params.length
    split
    · exact ⟨h1.1.trans h0.1, h1.2.1.trans h0.2.1, h1.2.2.1.trans h0.2.2.1, h1.2.2.2.trans h0.2.2.2⟩
    · exact ⟨h1.1.trans h0.1, h1.2.1.trans h0.2.1, h1.2.2.1.trans h0.2.2.1, h1.2.2.2.trans h0.2.2.2⟩

/-- **The walk's assumptions at an instance in its run**, at its place in the run's steps and
pops. -/
theorem IW.ok_of_env (hfw : ShiftAddrStmt) {X : IW} {ck : List (Opcode → ℕ)} (hE : X.Env ck)
    (hplace : ∃ post, X.T.steps X.W.core [] = X.pre ++ X.I.t.steps X.W.core X.id ++ post)
    (hpplace : ∃ post, X.T.pops X.W.core X.rd = X.pops ++ X.I.t.pops X.W.core X.rd ++ post)
    (hpreId : ∀ s ∈ X.pre, ¬ X.id <+: s.id) : X.Ok := by
  obtain ⟨p, a, hp, hWp, hW, hs, hCtx⟩ := hE.comp
  obtain ⟨rd0, hH⟩ := hE.honest
  have hl0 := (compileChecked_ok hW).1
  obtain ⟨hsz, hprog⟩ := compileTraced_program hp hWp hl0
  have hP' : a.program X.W.logSize X.W.hl = X.W.prog := hprog X.W.logSize X.W.hl
  have hWc : X.W.Compiled := compiled_of_checked hW (hsz.symm.trans hs)
  have hCond := (compileChecked_ok hW).2 X.W rfl
  have hnd := nodup_of_checked hW
  obtain ⟨htf, -, hpa, -⟩ := fnOf_spec hE.fnOf
  have hCtx' : Ctx.of X.W.prog (advOf a X.streams) = .ok X.C := by rw [← hP']; exact hCtx
  obtain ⟨hops, hspec⟩ := ctx_of_spec hCtx'
  have hl : hoistFn (((sigTable X.W.p)[X.tf.core.name]?).map (·.1) |>.getD 0) X.pf.fn = .ok X.l := by
    rw [sigTable_self hnd htf]; exact hE.hoist
  obtain ⟨hload, hoff⟩ := code_table hp hWp hW hs hpa hl
  have hL := hload X.L
  have hI := hE.inst
  -- the instance's evaluation on the honest memory
  obtain ⟨args, rets, hv⟩ : ∃ args rets, X.I.t.Valid X.W.core X.rd args rets := by
    rcases hH.toHonest.inst_good hI with hg | ⟨f', σ', hph⟩
    · exact hg
    · rw [hE.node] at hph; cases hph
  rw [hE.node] at hv
  obtain ⟨fn, hf, -, es', vs', hw', -, hholds, -⟩ := hv
  obtain ⟨tf', htf', rfl, hname'⟩ := core_find hf
  obtain rfl : tf' = X.tf := eq_of_name hnd htf' htf hname'
  rw [hE.walk] at hw'
  obtain ⟨rfl, rfl⟩ : X.es = es' ∧ X.vs = vs' := by simpa using hw'
  -- the frame
  have hfs : X.W.fsB X.f = X.frame := World.fsB_of_find ⟨X.tf, htf, rfl⟩
  have hend := honest_end hI
  have hblk : X.W.fsB X.f ≤ X.I.t.block X.W.fsB X.W.core.loop := by
    rw [hE.node]
    exact le_block (fs := X.W.fsB) (lp := X.W.core.loop) (Memory.Tree.node X.f X.σ X.bufs X.kids)
  have hTU : X.T.total X.W.fsB ≤ X.U := le_two_pow_logMem (X.T.total X.W.fsB)
  have hU28 : X.U ≤ maxCells := by
    unfold maxCells; exact Nat.pow_le_pow_right (by norm_num) hE.log28
  have hU28' : X.U ≤ 2 ^ 28 := hU28
  have hend1 : X.fp + X.I.t.block X.W.fsB X.W.core.loop ≤ X.T.total X.W.fsB := hend.1
  have hfrB : X.frame ≤ X.I.t.block X.W.fsB X.W.core.loop := by rw [← hfs]; exact hblk
  have hframe : X.fp + X.frame ≤ X.T.total X.W.fsB := by omega
  have hmain0 : X.f = "main" → X.fp = 0 := fun h =>
    ((insts_facts hWc X.T _ X.hdr hH.toHonest.valid X.I hI).2 (by rw [hE.node]; exact h)).1
  obtain ⟨tf2, pf2, es2, vs2, hfo2, hw2, -, hcl⟩ := clauses_at hWc hCond hH.toHonest.valid hH.placed hI
    hE.node
  rw [hE.fnOf] at hfo2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hfo2)
  rw [hE.walk] at hw2
  obtain ⟨rfl, rfl⟩ : X.es = es2 ∧ X.vs = vs2 := by simpa using hw2
  obtain ⟨tf3, pf3, hfo3, hfok, haddr⟩ := frame_honestB hWc hCond X.hdr rd0 X.T hE.main hH X.I hI X.f
    X.σ X.bufs X.kids hE.node hmain0 X.tf htf rfl X.es X.vs hE.walk
  rw [hE.fnOf] at hfo3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hfo3)
  have hfr : X.pf.fn.frameSize ≤ X.frame := by rw [← hfs]; exact frame_le_fsB hWc htf hpa
  have hread : ∀ c v, c < 2 ^ 62 → X.L.read (g ^ c) = some v → c < X.U ∧ X.M c = v := by
    intro c v hc h
    have hr := refRd_img hE.log28 X.L c v hc h
    exact ⟨img_lt hE.log28 hr.1 h, hr.2⟩
  have hsteps : X.I.t.steps X.W.core X.id = X.stepsOf X.es := by
    rw [hE.node, Tree.steps, hf]
    simp only [pathEvs, hE.walk]
    rfl
  have hev : X.I.t.events X.W.core = X.es := by
    rw [hE.node]; exact Memory.events_node hf hE.walk
  have hipops : X.I.t.pops X.W.core X.rd = X.popsOf X.es := by
    have : X.I.t.pops X.W.core X.rd = splice X.rd X.σ (X.I.t.events X.W.core)
        (Tree.popsKids X.W.core X.rd X.kids) := by rw [hE.node, Tree.pops]
    rw [this, hev]
    rfl
  have hbo := honest_bufsOk hH.bufsOk hI
  rw [hE.node, Tree.BufsOk, ← hE.node, hev, allocs_bufHints] at hbo
  exact {
    ops := by
      intro pos hpos
      have hf1 := hL.fetch pos (by simpa using hpos)
      have hfit := hL.fits
      simp only [List.length_map, Array.length_toList] at hfit
      have hlt : X.pc0 + pos < 2 ^ X.prog.logSize := by
        show X.W.ent X.f + pos < 2 ^ X.W.prog.logSize
        have : (World.cplSite (World.withL X.W X.L) X.tf.core.name).pc0 = X.W.ent X.f := rfl
        have hp : 2 ^ X.W.prog.logSize - 1 < 2 ^ X.W.prog.logSize := Nat.sub_lt (Nat.two_pow_pos _) one_pos
        omega
      have hc : X.pc0 + pos < X.C.ops.size := by rw [hops]; exact hlt
      refine ⟨X.C.ops[X.pc0 + pos], Array.getElem?_eq_getElem hc, ?_, ctx_small hCtx' _ hc⟩
      have hs1 := hspec _ hlt hc
      rw [Option.some.inj ((X.prog.fetch_gpow ⟨_, hlt⟩).symm.trans hf1)] at hs1
      simp only [List.getElem_map, Array.getElem_toList] at hs1
      exact lopOf_exec (hoff pos hpos) hs1 (ctx_small hCtx' _ hc)
    opsSize := hops
    spec := hspec
    tablesU := by
      intro s hs'
      have hv0 := hH.toHonest.valid
      rcases hTc : X.T with ⟨f0, σ0, bufs0, kids0⟩ | ⟨f0, σ0⟩
      · rw [hTc] at hv0
        obtain ⟨fn0, hf0, -⟩ := hv0
        obtain ⟨tfm, htfm, rfl, hnm⟩ := core_find hf0
        have hf0m : f0 = "main" := by have := hE.main; rw [hTc] at this; exact this
        obtain ⟨pfm, -, hpam⟩ := fnOf_of_mem hWc htfm
        obtain ⟨htb, hfsm⟩ := fsB_main hWc hpam (hnm.trans hf0m)
        have htot : X.W.fsB "main" ≤ X.T.total X.W.fsB := by
          rw [hTc, total_node, hf0m]; omega
        show _ < X.U
        omega
      · rw [hTc] at hv0; exact hv0.elim
    hints := by
      intro pos hpos
      obtain ⟨l', hl', hh⟩ := ((hE.hB p a hp X.W hWp hW hs).2 X.streams X.C hCtx).2 X.tf htf X.pf hpa
      rw [hl] at hl'
      obtain rfl := Except.ok.inj hl'
      exact hh pos hpos
    loaded := hL
    codeOps := by
      have hk := congrArg (fun q => q.2.1.toList) (hoistFn_ops hE.hoist)
      simp only [opsKey, Array.toList_map] at hk
      rw [hk]
      exact emitFn_ops _
    node := hE.node
    find := hf
    walk := hE.walk
    holds := hholds
    frameU := by omega
    U28 := hU28
    cell := by
      intro v hv n hn
      obtain ⟨h2, hlt, hΨ⟩ := hcl.cell v hv n hn
      have hr := hfok.own n h2 hlt
      have hlt0 : @LT.lt ℕ _ n X.pf.fn.frameSize := hlt
      have hlt' : @LT.lt ℕ _ n X.frame := by omega
      obtain ⟨-, hm⟩ := hread (X.fp + n) _ (by omega) hr
      exact ⟨hlt', hm.trans hΨ⟩
    shifted := (hfw X ck hE).1
    faddr := by
      intro p run hfa k hk
      obtain ⟨r, rs, rfl⟩ : ∃ r rs, run = r :: rs := by
        cases run with
        | nil => simp at hk
        | cons r rs => exact ⟨r, rs, rfl⟩
      have hatom : Atom.frameAddr p (r :: rs) ∈ atomsOfL X.tf.core.body :=
        walk_atomsK (σ := X.σ) _ (by rw [hE.walk]; exact hfa)
      obtain ⟨ti, ti', hpl⟩ := placed_of hWc htf hpa
      obtain ⟨b, hb⟩ := placeFn_runs hpl hatom
      have hq : (p, r) ∈ addrs X.es := List.mem_filterMap.mpr ⟨_, hfa, rfl⟩
      have hσp := haddr _ hq
      have hr0 : cellP X.pf.locs r = some b := by
        have := hb 0 (by simp)
        simp only [List.getElem_cons_zero, Nat.add_zero] at this
        simp [cellP, this]
      refine ⟨b + k, by simp [vcell, hb k hk], ?_⟩
      simp only at hσp
      rw [Memory.cellAt, hσp, hr0]
      simp [addressOfIndex, ← pow_add, Nat.add_assoc]
    cellAddr := (hfw X ck hE).2
    nextFrame := by
      have := hE.total28
      unfold maxCells; omega
    steps := hsteps
    ipops := hipops
    place := by
      obtain ⟨post, h⟩ := hplace
      exact ⟨post, by rw [h, hsteps]⟩
    pplace := by
      obtain ⟨post, h⟩ := hpplace
      exact ⟨post, by rw [h, hipops]⟩
    preId := hpreId
    kidIds := by
      intro l hl s hs he
      obtain ⟨j, hj⟩ := stepsKids_id X.W.core X.kids X.id 0 l hl s hs
      have := hj.length_le
      rw [he] at this
      simp at this
    moded := hE.moded
    exactI := by
      have hxI : X.I.t.Exact X.W.core X.rd :=
        insts_closed (fs := X.W.fsB) (lp := X.W.core.loop) (H := X.W.hdrB)
          (fun t => t.Exact X.W.core X.rd)
          (fun f σ bufs kids h => by rw [Tree.Exact] at h; exact exactKids_mem h.2) X.T _ X.hdr hE.exact
          X.I hI
      have hx2 := hxI
      rw [hE.node, Tree.Exact, ← hE.node, hev] at hx2
      exact hx2.1
    streamsOf := hE.streamsOf
    cstreams := ctx_streams hCtx
    heapRuns := hE.heapRuns
    words := hE.hD
    bufRes := (hE.hC X.W hW X.hdr rd0 X.T hE.main hH hE.log28 X.I hI X.f X.σ X.bufs X.kids hE.node
      X.tf htf rfl X.pf hpa X.es X.vs hE.walk).1
    dyn := by
      intro k ch sz hk hsz d s hch
      subst hch
      rw [hbo.1, List.getElem?_map, hk] at hsz
      simp only [Option.map_some, Option.some.injEq, bufSize] at hsz
      have hmem : Ev.atom (.hint (.allocDyn d s)) ∈ X.es := by
        obtain ⟨e, he, he'⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hk)
        split at he'
        · next h =>
          split_ifs at he'
          cases he'
          exact he
        · cases he'
      obtain ⟨st, hst, hσ, hevs⟩ := weave_ev_mem X.id X.σ X.tf.core.params X.es [] X.kss _ hmem
      obtain ⟨post, hpost⟩ := hplace
      have hT : st ∈ X.T.steps X.W.core [] := by
        rw [hpost, hsteps]
        exact List.mem_append_left _ (List.mem_append_right _ hst)
      obtain ⟨e', he', hσe⟩ := hE.dynBufs st hT d s hevs
      rw [hσ] at hσe
      have hlg := logG_spec he'
      simp only [addressOfIndex] at hlg
      rw [← hsz, hσe, hlg]
    nbufs := by rw [hbo.1, List.length_map] }

end
end LeanVM.Compiler.Complete
