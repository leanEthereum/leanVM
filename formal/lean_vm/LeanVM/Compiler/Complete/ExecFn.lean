/-
  LeanVM.Compiler.Complete.ExecFn

  Piece A (`FnTrackedStmt`): an instance's run is tracked if its callees' are, from the block
  induction on its placed body, given its calls tracked (`CtlStmt`).
-/

module

public import LeanVM.Compiler.Complete.ExecFnOk
public import LeanVM.Compiler.Complete.ExecEnv
public import LeanVM.Compiler.Complete.ExecCall
public import LeanVM.Compiler.Complete.ExecCtl
public import LeanVM.Compiler.Complete.ExecOpStep

/-!
# An instance's run tracked

`ok_of_env`: an instance in its run (`IW.Env`) at its place in the run's steps and pops holds
`IW.Ok`: the hoisted code laid out (`code_table`), the executor's table and hints (B), the frame
words (the frame family of the honest memory, `famB_ok`, `frame_honestB`; a heap pointer kept
shifted has its `frameAddr` on the path before it, `ptrsB_path`, so its cell holds the frame's
address, `famB_addrShift`), C's reservations, D/E, the instance's steps and pops woven with its
callees'.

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

/-! ## A shifted heap pointer's frame address on the path -/

theorem isFaOf_eq {p : V} {s : Stmt} (h : isFaOf p s = true) : ∃ run, s = .atom (.frameAddr p run) := by
  unfold isFaOf at h
  split at h
  · next q run => simp only [beq_iff_eq] at h; exact ⟨run, by rw [h]⟩
  · cases h

theorem evs_pre_left {o : Out} {es : List Ev} {e e' : Ev} (h : e ∈ (o.pre es).evs) (h' : e' ∈ es) :
    e' ∈ (o.pre es).evs := by
  rcases o with es' | ⟨es', vs⟩ | _ <;> simp_all [Out.pre, Out.evs]

theorem evs_pre_right {o : Out} {es : List Ev} {e : Ev} (h : e ∈ o.evs) : e ∈ (o.pre es).evs := by
  rcases o with es' | ⟨es', vs⟩ | _ <;> simp_all [Out.pre, Out.evs]

section Fa

variable {σ : Val}

mutual
/-- **A statement's path uses `p` as a heap pointer only after a `frameAddr p`** (`faS`), but
for one before it (`seen`). -/
theorem walk1_fa (p : V) : ∀ (s : Stmt) (seen : Bool), faS p seen s = true → ∀ {a : Atom},
    Ev.atom a ∈ (walk1 σ s).evs → ptrOf a = some p →
    seen = true ∨ ∃ run, Ev.atom (.frameAddr p run) ∈ (walk1 σ s).evs
  | .atom b, seen, hf, a, h, hp => by
    simp only [walk1, Out.evs, List.mem_singleton, Ev.atom.injEq] at h
    subst h
    simp only [faS, Bool.or_eq_true, bne_iff_ne, ne_eq] at hf
    rcases hf with hf | hf
    · exact Or.inl hf
    · exact absurd hp hf
  | .ite c z m, seen, hf, a, h, hp => by
    simp only [faS, Bool.and_eq_true] at hf
    rw [walk1] at h ⊢
    rcases evs_pre_memK h with h' | h'
    · simp at h'
    · split_ifs at h' ⊢
      · rcases walk_fa p z seen hf.1 h' hp with hs | ⟨run, hr⟩
        · exact Or.inl hs
        · exact Or.inr ⟨run, evs_pre_right hr⟩
      · rcases walk_fa p m seen hf.2 h' hp with hs | ⟨run, hr⟩
        · exact Or.inl hs
        · exact Or.inr ⟨run, evs_pre_right hr⟩
  | .match_ x arms, seen, hf, a, h, hp => by
    rw [walk1] at h ⊢
    exact walkArms_fa p x arms 0 seen hf h hp
  | .call .., _, _, a, h, _ => by simp [walk1, Out.evs] at h
  | .callIf c f args, _, _, a, h, _ => by
    rw [walk1] at h
    split_ifs at h <;> simp [Out.evs] at h
  | .dispatch x gs args rets, _, _, a, h, _ => by
    rw [walk1] at h
    exact absurd h (pick_noAtomK gs 0)
  | .ret _, _, _, a, h, _ => by simp [walk1, Out.evs] at h

/-- **A block's path uses `p` as a heap pointer only after a `frameAddr p`** (`faL`). -/
theorem walk_fa (p : V) : ∀ (ss : List Stmt) (seen : Bool), faL p seen ss = true → ∀ {a : Atom},
    Ev.atom a ∈ (walk σ ss).evs → ptrOf a = some p →
    seen = true ∨ ∃ run, Ev.atom (.frameAddr p run) ∈ (walk σ ss).evs
  | [], _, _, a, h, _ => by simp [walk, Out.evs] at h
  | s :: ss, seen, hf, a, h, hp => by
    simp only [faL, Bool.and_eq_true] at hf
    rw [walk] at h ⊢
    rcases h1 : walk1 σ s with E | ⟨E, vs⟩ | _
    · rw [h1] at h
      simp only [Out.seq] at h ⊢
      rcases evs_pre_memK h with h' | h'
      · rcases walk1_fa p s seen hf.1 (by rw [h1]; exact h') hp with hs | ⟨run, hr⟩
        · exact Or.inl hs
        · rw [h1] at hr
          exact Or.inr ⟨run, evs_pre_left h hr⟩
      · rcases walk_fa p ss _ hf.2 h' hp with hs | ⟨run, hr⟩
        · simp only [Bool.or_eq_true] at hs
          rcases hs with hs | hs
          · exact Or.inl hs
          · obtain ⟨run, rfl⟩ := isFaOf_eq hs
            simp only [walk1, Out.fall.injEq] at h1
            subst h1
            exact Or.inr ⟨run, evs_pre_left h List.mem_cons_self⟩
        · exact Or.inr ⟨run, evs_pre_right hr⟩
    · rw [h1] at h
      simp only [Out.seq] at h ⊢
      rcases walk1_fa p s seen hf.1 (by rw [h1]; exact h) hp with hs | ⟨run, hr⟩
      · exact Or.inl hs
      · rw [h1] at hr
        exact Or.inr ⟨run, hr⟩
    · rw [h1] at h
      simp [Out.seq, Out.evs] at h

/-- `walk_fa` of a `match`'s arms. -/
theorem walkArms_fa (p : V) (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ) (seen : Bool),
    faA p seen arms = true → ∀ {a : Atom}, Ev.atom a ∈ (walkArms σ x j arms).evs → ptrOf a = some p →
    seen = true ∨ ∃ run, Ev.atom (.frameAddr p run) ∈ (walkArms σ x j arms).evs
  | [], _, _, _, a, h, _ => by simp [walkArms, Out.evs] at h
  | b :: bs, j, seen, hf, a, h, hp => by
    simp only [faA, Bool.and_eq_true] at hf
    unfold walkArms at h ⊢
    split_ifs at h ⊢
    · exact walk_fa p b seen hf.1 h hp
    · exact walkArms_fa p x bs (j + 1) seen hf.2 h hp
end

end Fa

/-- **A heap pointer kept shifted has its `frameAddr` on the path** (`ptrsB`). -/
theorem ptrsB_path {tf : TracedFn} {pf : Placed} (h : ptrsB tf pf = true) {σ : Val} {es : List Ev}
    {vs : List V} (hw : walk σ tf.core.body = .ret es vs) {a : Atom} {v : V} (ha : Ev.atom a ∈ es)
    (hp : ptrOf a = some v) {n e : ℕ} (hl : pf.locs[v]? = some (.shifted n e)) :
    ∃ run, Ev.atom (.frameAddr v run) ∈ es := by
  have hes : es = (walk σ tf.core.body).evs := by rw [hw]; rfl
  have hat := walk_atomsK (σ := σ) tf.core.body (a := a) (by rw [← hes]; exact ha)
  have h1 := List.all_eq_true.mp h a hat
  simp only [hp, hl] at h1
  rcases walk_fa v tf.core.body false h1 (by rw [← hes]; exact ha) hp with h0 | ⟨run, hr⟩
  · cases h0
  · exact ⟨run, by rw [hes]; exact hr⟩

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
theorem IW.ok_of_env {X : IW} {ck : List (Opcode → ℕ)} (hE : X.Env ck)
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
    shifted := by
      intro a' v hav hpv n e hl
      have hptrs : ptrsB X.tf X.pf = true := by
        have := hE.checked
        simp only [modedB, Bool.and_eq_true] at this
        exact this.1
      obtain ⟨run, hfa⟩ := ptrsB_path hptrs hE.walk hav hpv hl
      obtain ⟨h2, hn, he, hΨ⟩ := famB_addrShift hWc htf (hCond X.tf htf) hpa hmain0 X.I.kidFps X.I.hdr
        hE.walk haddr ⟨X.rd, hholds⟩ hfa hl
      obtain ⟨ti, ti', hpl⟩ := placed_of hWc htf hpa
      obtain ⟨r0, rs, rfl, hr0⟩ := placeFn_addrBase hpl (walk_atomsK (σ := X.σ) _ (by rw [hE.walk]; exact hfa)) hl
      have hq : (v, r0) ∈ addrs X.es := List.mem_filterMap.mpr ⟨_, hfa, rfl⟩
      have hσv := haddr _ hq
      simp only at hσv
      have hc0 : cellP X.pf.locs r0 = some e := by simp [cellP, hr0]
      have hr := hfok.own n h2 hn
      have hn0 : @LT.lt ℕ _ n X.pf.fn.frameSize := hn
      have he0 : @LT.lt ℕ _ e X.pf.fn.frameSize := he
      obtain ⟨-, hm⟩ := hread (X.fp + n) _ (by omega) hr
      refine ⟨lt_of_lt_of_le hn0 hfr, ?_, X.fp, ?_, by unfold maxCells; omega⟩
      · rw [hσv, hc0, Option.getD_some, hm, hΨ, addr_add, ofK_mul]
      · rw [hm, hΨ]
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

/-! ## The instance's run -/

/-- `main`'s instance of a run is its root. -/
theorem main_root {κ₀ : ℕ} {W : World κ₀} (hW : W.Compiled) {fs : String → ℕ} {lp : String → Bool}
    {H : Memory.Inst → ℕ → E × E} {rd : Reader} :
    ∀ (t : Tree) (p : ℕ × ℕ) (hdr : E × E) {args rets : List E},
    t.Valid W.core rd args rets → ∀ I ∈ t.insts fs lp H p hdr, I.t.name = "main" → I.t = t
  | .node f σ bufs kids, p, hdr, args, rets, hv, I, hI, hm => by
      obtain ⟨fn, hf, _, es, vs, hw, _, _, hk⟩ := hv
      rw [insts_node, List.mem_cons] at hI
      rcases hI with rfl | hI
      · rfl
      · obtain ⟨tf, htf, rfl, -⟩ := core_find hf
        exact absurd hm (instsKids_facts hW kids σ (calls es) _ 0 _ hk (no_main_call hW htf hw) I hI).2
  | .phantom .., _, _, _, _, hv, _, _, _ => hv.elim

/-- A function's start state has its arguments' cells, but in `main`. -/
theorem entryS_param (tf : TracedFn) (hm : tf.core.name ≠ "main") {k : ℕ} (hk : k < tf.core.params.length) :
    (entryS tf).has (2 + k) = true := by
  have h1 : ((({} : MSt).addRun 0 2).addRun 2 tf.core.params.length).has (2 + k) = true :=
    MSt.has_addRun.mpr (Or.inl ⟨by omega, by omega⟩)
  have hb : (tf.core.name == "main") = false := by simpa using hm
  unfold entryS
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  split
  · exact MSt.has_add.mpr (Or.inr h1)
  · exact h1

/-- **A. An instance's run is tracked if its callees' are**, given its calls tracked
(`CtlStmt`). -/
theorem fn_tracked_of (hctl : CtlStmt) : FnTrackedStmt := by
  intro hB hC hD p a hp κ₀ W hWp hW hs hdr rd T streams C hT hH h28 ht28 hm hx hst hhr hdy hCtx I hI f σ
    bufs kids hIt id pre pops hkids hpreId hplace hpplace a0 hpre
  have hl0 := (compileChecked_ok hW).1
  obtain ⟨hsz, -⟩ := compileTraced_program hp hWp hl0
  have hWc : W.Compiled := compiled_of_checked hW (hsz.symm.trans hs)
  have hCond := (compileChecked_ok hW).2 W rfl
  have hnd := nodup_of_checked hW
  -- the instance's function and path
  obtain ⟨args, rets, hv⟩ : ∃ args rets, I.t.Valid W.core (W.honestB hdr T).read args rets := by
    rcases hH.toHonest.inst_good hI with hg | ⟨f', σ', hph⟩
    · exact hg
    · rw [hIt] at hph; cases hph
  rw [hIt] at hv
  obtain ⟨fn, hf, -, es, vs, hw, -, hholds, hkv⟩ := hv
  obtain ⟨tf, htf, rfl, hnm⟩ := core_find hf
  subst hnm
  obtain ⟨pf, hfo, hpa⟩ := fnOf_of_mem hWc htf
  obtain ⟨l, hl', -⟩ := ((hB p a hp W hWp hW hs).2 streams C hCtx).2 tf htf pf hpa
  have hl : hoistFn (sigOf tf).1 pf.fn = .ok l := by
    have := hl'
    rw [sigTable_self hnd htf] at this
    exact this
  have hfm : tf.core.name = "main" → I.fp = 0 := fun h =>
    ((insts_facts hWc T _ hdr hH.toHonest.valid I hI).2 (by rw [hIt]; exact h)).1
  have hmain_params : tf.core.name = "main" → tf.core.params = [] := by
    intro hmn
    have hroot := main_root hWc T _ hdr hH.toHonest.valid I hI (by rw [hIt]; exact hmn)
    have hv0 := hH.toHonest.valid
    rw [← hroot, hIt] at hv0
    obtain ⟨fn0, hf0, hpar0, -⟩ := hv0
    rw [hf] at hf0
    obtain rfl := Option.some.inj hf0
    exact List.map_eq_nil_iff.mp hpar0
  -- the frame of the honest memory
  obtain ⟨tf3, pf3, hfo3, hfok, haddr⟩ := frame_honestB hWc hCond hdr rd T hT hH I hI tf.core.name σ bufs kids
    hIt hfm tf htf rfl es vs hw
  rw [hfo] at hfo3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hfo3)
  -- the callees' runs, counted
  have hComp : ComposeHyps W (FHB W) (fun f σ op => W.fnCost (fun _ => false) f σ op) W.fsB W.hdrB W.cellsB
      W.cellB :=
    ⟨cplRun_B hWc hCond (fun _ => false), frame_honestB hWc hCond, fun _ _ _ hT' hH' => jt_honestB hWc hT' hH',
      fun _ htf' _ _ _ hw' => no_main_call hWc htf' hw'⟩
  have hkv2 := kidsValid_getW hkv
  have hex : ∀ i' : ℕ, ∃ ci : Opcode → ℕ, ∀ (c : Call) (kfp : ℕ), (calls es)[i']? = some c →
      I.kidFps[i']? = some kfp → c.taken = true →
        (∃ r, KidRuns W.prog (W.honestB hdr T) (W.ent c.f) kfp ci r) ∧
        ∀ k (hk : k < c.rets.length),
          (W.honestB hdr T).read (addressOfIndex (kfp + (2 + c.args.length + k))) = some (σ c.rets[k]) := by
    intro i'
    cases hc : (calls es)[i']? with
    | none => exact ⟨0, fun c _ h' => absurd h' (by simp)⟩
    | some c =>
      obtain ⟨k, hk', hkn, hkval⟩ := hkv2.2 i' c hc
      by_cases htk : c.taken = true
      · obtain ⟨J, hJ, hJt, hJfp, -⟩ := honest_kid hI (k := k) (by rw [hIt]; exact hk')
        have hne : c.f ≠ "main" := no_main_call hWc htf hw c (List.mem_of_getElem? hc)
        have hJn : J.t.name = c.f := by rw [hJt, hkn]
        obtain ⟨r, ci, hr, hrun, -, hrets'⟩ := inst_runsW hComp hT hH _ J hJ (Nat.lt_succ_self _)
          (fun hm' => absurd (hJn ▸ hm') hne) _ _ (hJt ▸ hkval htk)
        refine ⟨ci, fun c' kfp hc' hkfp _ => ?_⟩
        obtain rfl : c' = c := (Option.some.inj hc').symm
        obtain rfl : kfp = J.fp := Option.some.inj (hkfp.symm.trans hJfp)
        rw [hJn] at hr hrun
        simp only [hne, ↓reduceIte] at hr
        refine ⟨⟨r, hr, hrun⟩, fun k' hk'' => ?_⟩
        have := hrets' k' (by simpa using hk'')
        simpa using this
      · refine ⟨0, fun c' kfp hc' _ ht' => ?_⟩
        obtain rfl : c' = c := (Option.some.inj hc').symm
        exact absurd ht' htk
  choose cf hcf using hex
  set ck := (List.range (calls es).length).map cf with hck
  have hK : World.KidsRunP (World.withL W (W.honestB hdr T)) σ es I.kidFps ck := by
    refine ⟨by simp [hck], fun i' c kfp hc hkfp ht => ?_⟩
    have hi' : i' < (calls es).length := (List.getElem?_eq_some_iff.mp hc).1
    have hget : ck.getD i' 0 = cf i' := by simp [hck, hi']
    rw [hget]
    exact hcf i' c kfp hc hkfp ht
  -- the instance's walk
  let X : IW := ⟨κ₀, W, hdr, T, C, streams, I, σ, bufs, kids, tf, pf, l, es, vs, id, pre, pops⟩
  have hlp := compileChecked_loop hW W rfl tf htf
  have hE : X.Env ck := {
    hB := hB, hC := hC, hD := hD
    comp := ⟨p, a, hp, hWp, hW, hs, hCtx⟩
    main := hT
    honest := ⟨rd, hH⟩
    log28 := h28
    total28 := ht28
    moded := hm
    exact := hx
    streamsOf := hst
    heapRuns := hhr
    dynBufs := hdy
    inst := hI
    fnOf := hfo
    hoist := hl
    checked := compileChecked_moded hW W rfl tf htf pf hpa
    node := hIt
    walk := hw
    frame := hfok
    loopFn := hlp.1
    loopOk := hlp.2 pf hpa
    kidsValid := hkv
    ckLen := (by simp [hck] : ck.length = (calls es).length)
    kidsRun := hK
    kids := hkids
    ret := fun h => hpre.ret (by rw [hIt]; exact h) }
  have hX : X.Ok := IW.ok_of_env hE hplace hpplace hpreId
  -- the instructions' meaning on the honest memory
  have hcb : World.CplBody (World.withL W (W.honestB hdr T)) tf pf I.fp σ (I.kidFps.zip ck) :=
    ((famB_ok hWc htf (hCond tf htf) hpa hfm I.kidFps I.hdr).2 σ es vs hw haddr).2 (W.honestB hdr T) ck hfok
      hholds (jt_honestB hWc hT hH) hK
  -- the check of the body from the entry state
  have hmod := compileChecked_moded hW W rfl tf htf pf hpa
  simp only [modedB, hl, Bool.and_eq_true, beq_iff_eq] at hmod
  obtain ⟨-, -, hchk0⟩ := hmod
  obtain ⟨st', hst'⟩ := Option.isSome_iff_exists.mp hchk0
  have hchk : chkL X.cx X.pf.fn.body 0 0 X.tf.core.body (entryS X.tf) = some st' := hst'
  have hrest := entryS_rest tf
  have hq := IW.entryS_queues tf
  have hpb := bufs_pair hchk hX.walk hq.1 hq.2
  -- the body's tracked run
  have hfin : X.f = "main" → ∀ d, d = OffsetInstruction.immediateWord (X.Γ.l.pow X.Γ.l.sentinel) 0 →
      ∃ pcF, g ^ pcF = d.limb 0 ∧ pcF < X.C.ops.size ∧
        (⟨g ^ pcF, g ^ X.fp⟩ : Registers K) = Registers.final X.prog := by
    intro hmn d hd
    have h1 := halt_final hWc hd
    refine ⟨2 ^ W.prog.logSize - 1, ?_, ?_, ?_⟩
    · rw [h1]; rfl
    · rw [hX.opsSize]; exact Nat.sub_lt (Nat.two_pow_pos _) one_pos
    · show (⟨g ^ (2 ^ W.prog.logSize - 1), g ^ I.fp⟩ : Registers K) = Registers.final W.prog
      rw [hfm hmn]
      simp [Registers.final, LeanIsaProgram.pcFinal]
  have hfnx : (X.W.core.loop X.f = true → ∀ c ∈ (calls X.es).getLast?, c.taken = false) →
      X.nxtOf X.bufs.length (calls X.es).length =
        X.I.cur + (X.I.t.total X.W.fsB - X.I.t.block X.W.fsB X.W.core.loop) := by
    intro hu
    cases hlf : W.core.loop tf.core.name
    · exact IW.nxtOf_post hX hlf hkv2.1
    · exact (hctl X ck hX hE).2.2.2.2 hlf (hu hlf)
  have hBH : X.BodyHyps ck (X.f ≠ "main") (X.f = "main") := {
    ok := hX
    drain := IW.drain_stmt
    op := op_tracked
    head := head_tracked
    jump := IW.jump_tracked
    ret := hE.ret
    fnx := hfnx
    frets := placed_rets hWc htf hpa hw
    ite := fun _ _ _ _ _ _ _ _ _ hz hn => IW.ts_ite (X := X) hX head_tracked IW.enter_stmt hz hn
    chain := (hctl X ck hX hE).1
    call := (hctl X ck hX hE).2.1
    loop := (hctl X ck hX hE).2.2.1
    disp := (hctl X ck hX hE).2.2.2.1
    halt := IW.ts_halt (X := X) hX head_tracked IW.jump_tracked ck _ _ hfin hfnx (placed_rets hWc htf hpa hw) }
  have hA : X.At [] 0 0 (entryS tf) a0 := {
    inv := {
      minv := {
        S := fun c hc => hpre.entry tf htf (by rw [hIt]; rfl) c hc
        H := fun o k hk => by simp [MSt.hasH, hrest.1, PMap.contains] at hk
        ones := fun c hc => by simp [hrest.2.1, NMap.contains] at hc }
      names := by
        intro v c hN hc
        rcases hN with hv | ⟨e, he, -⟩ | ⟨k, hk, -⟩
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
          have hc2 : cellP pf.locs tf.core.params[k] = some (2 + k) := placed_params hWc htf hpa k hk
          rw [IW.vcell_eq] at hc
          rw [hc2] at hc
          obtain rfl := Option.some.inj hc
          refine hpre.entry tf htf (by rw [hIt]; rfl) (2 + k) ?_
          by_cases hmn : tf.core.name = "main"
          · exact absurd hk (by rw [hmain_params hmn]; simp)
          · exact entryS_param tf hmn hk
        · simp [IW.doneEv, hrest.2.2.2] at he
        · exact absurd hk (Nat.not_lt_zero _)
      written := by
        intro x b hx hxb hb
        have hd : X.dsteps [] (entryS tf) 0 = [] := by
          unfold IW.dsteps IW.doneEv
          rw [hrest.2.2.2]
          rfl
        rw [hd, List.append_nil] at hx
        exact hpre.written x b hx hxb hb
      next := by rw [hpre.next]; simp [IW.nxtOf]; rfl
      cur := fun s => by rw [hpre.cur s]; simp [IW.popsOf, splice]; rfl
      bufs := by rw [hq.1, hq.2]; rfl
      hq := hrest.2.2.1
      tables := hpre.tables
      pfx := List.nil_prefix
      last := fun c hc => by rw [hrest.2.2.2] at hc; cases hc }
    calls := rfl
    res := fun h => absurd h (Nat.lt_irrefl 0)
    lastU := fun _ h c hc => by
      have h0 : calls X.es = [] := List.eq_nil_of_length_eq_zero h.symm
      rw [h0] at hc
      simp at hc }
  have hpath : X.PathK [] X.tf.core.body [] := by
    unfold IW.PathK
    rw [hX.walk]
    exact ⟨rfl, rfl⟩
  have hpairs : X.PairsL 0 (pbL X.cx X.σ X.pf.fn.body X.tf.core.body 0 ++ []) := by
    rw [List.append_nil]
    exact IW.pairsL_body hX hchk
  have hlenb : 0 + (pbL X.cx X.σ X.pf.fn.body X.tf.core.body 0).length + ([] : List RHint).length =
      X.bufs.length := by
    rw [List.length_nil, Nat.zero_add, Nat.add_zero, hpb.2.length_eq]
    exact hX.nbufs
  have hTO := IW.body_tracked hBH 0 0 X.tf.core.body X.tf.core.body (entryS X.tf) st' (fun _ => False)
    (fun _ _ _ => False) [] 0 0 a0 [] [] (codeAt_self _) hchk hcb (fun _ _ _ h => h.elim) ⟨[], rfl⟩ hA hpath
    hpairs hlenb (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _))
    (fun v hv => by simp only [IW.reads, readsP, List.mem_append]; exact Or.inr hv)
  -- the run done
  have hname : I.t.name = tf.core.name := by rw [hIt]; rfl
  have hpost : ∀ a', LeanVM.Compiler.Grows a0 a' → X.Fin a' → InstPost W hdr T I id pre pops a0 a' := by
    intro a' hg hF
    have hip : I.t.pops W.core (W.honestB hdr T).read = X.popsOf X.es := hX.ipops
    have histeps : I.t.steps W.core id = X.stepsOf X.es := hX.steps
    refine ⟨fun c h => hg c h, hF.1, fun s => by rw [hF.2.1 s, hip], fun x b hx hxb hb => ?_, ?_⟩
    · rw [histeps] at hx
      exact hF.2.2.1 x b hx hxb hb
    · intro fn' hf' es' vs' hw' k hk
      rw [hname, hf] at hf'
      obtain rfl := Option.some.inj hf'
      rw [show I.t.val = σ by rw [hIt]; rfl, hw] at hw'
      obtain ⟨rfl, rfl⟩ : es = es' ∧ vs = vs' := by simpa using hw'
      exact hF.2.2.2 k hk
  obtain ⟨n, pc', fp', a', hseg, hg, hxo⟩ := hTO
  have hent : X.pc0 + 0 = W.ent I.t.name := by rw [hname]; rfl
  rw [hent] at hseg
  rcases hxo with ⟨-, -, -, en', nc', -, -, hQ⟩ | ⟨d, fv, -, -, -, en', nc', -, -, hQ⟩ | ⟨hr, hk, hF⟩ |
    ⟨hfr, hk, hF⟩
  · exact hQ.elim
  · exact hQ.elim
  · refine ⟨n, pc', fp', a', hseg, ?_, hpost a' hg hF⟩
    rw [hname]
    split
    · next h => exact absurd h hk
    · exact hr
  · refine ⟨n, pc', fp', a', hseg, ?_, hpost a' hg hF⟩
    rw [hname]
    split
    · exact hfr
    · next h => exact absurd hk h

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.fn_tracked_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.fn_tracked_of
