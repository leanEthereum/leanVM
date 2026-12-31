/-
  LeanVM.Compiler.Complete.ExecDisp

  The jump tables at an instance in its run (`Env.tables`, by the checked back end's `tablesB`),
  a chain of matches there tracked (`ts_chain_env`), and a fused dispatch tracked (`ts_disp`).
-/

module

public import LeanVM.Compiler.Complete.ExecCallTS

/-!
# The jump tables at an instance in its run

`Env.tables`: every jump table the function reads is within the slots, a fused dispatch's slots
its callees' entries. `ts_chain_env`: CtlStmt's chain clause, `ts_chain` with its stages' tables
so bounded. `ts_disp`: CtlStmt's dispatch clause: the check's state through the dispatch
(`disp_parse`), its return address's `SET`, the shared frame stored (`Ok.stores_run`, its reservation C's
dispatch part), the table read, the jump to the picked callee's entry (its slot's word on the honest memory), the
callee's run (its `InstTracked` from the instance's environment) and the returned words read back (`Ok.call_post`).
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

namespace IW

variable {X : IW} {ck : List (Opcode → ℕ)}

/-- **A jump table a function reads is written**, a dispatch's slots its callees'
entries (`World.Checked.tables`). -/
theorem Env.tables (hX : X.Ok) (hE : X.Env ck) {t : ℕ × List (Option FnId)} (ht : t ∈ tablesOf X.pf.fn.body) :
    X.TabIn t.1 t.2.length ∧
      ∀ i f, t.2[i]? = some (some f) → X.W.slots.vals[t.1 + i]? = some (.entry f) := by
  obtain ⟨htf, -, hpa, -⟩ := fnOf_spec hE.fnOf
  have hb := List.all_eq_true.mp (hE.chk.tables X.tf htf X.pf hpa) t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
  refine ⟨⟨hb.1.1, fun i hi => hX.tabSees _ (Slots.sees_of_run hb.1.2 hi)⟩, fun i f hi => ?_⟩
  have hm : (some f, i) ∈ t.2.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hi
  simpa using hb.2 _ hm

/-- **A chain of `match`es at an instance in its run runs tracked**, given its arms' blocks: its
stages' tables are written. -/
theorem ts_chain_env (hX : X.Ok) (hE : X.Env ck) (hH : HeadTrackedStmt) {kret khalt : Prop}
    {h : List LHint} {join x entry one : Cell} {firsts : List ℕ} {stages : List (List (List PStmt))}
    (hm : ∀ t ∈ tablesOf [.chain h join x entry one firsts stages], t ∈ tablesOf X.pf.fn.body)
    (hT : ∀ st ∈ stages, ∀ pa ∈ st, X.TL ck X.Fin kret khalt pa) :
    X.TS ck X.Fin kret khalt (.chain h join x entry one firsts stages) :=
  ts_chain hX hH hT fun i hi => by
    have := (Env.tables hX hE (hm _ (by simpa [tablesOf] using tablesStages_get firsts stages i hi))).1
    simpa using this

end IW

namespace IW

variable {X : IW} {ck : List (Opcode → ℕ)}

/-- **A fused dispatch, tracked.** -/
theorem ts_disp (hX : X.Ok) (hE : X.Env ck) (hH : HeadTrackedStmt) {kret khalt : Prop} {h : List LHint}
    {callees : List FnId} {nfp back x entry one : Cell} {first : ℕ} {args rets : List Cell}
    (hds : (callees, nfp, x) ∈ dispatchSites X.pf.fn.body)
    (htb : (first, callees.map some) ∈ tablesOf X.pf.fn.body) (hct : ∀ g ∈ callees, X.CallTab none g) :
    X.TS ck X.Fin kret khalt (.dispatch h callees nfp back x entry one first args rets) := by
  intro pos exit cs csk csk' st st' next kj en nb nc a K Fpost hat hc hcpl hkb hcur hA hp hpr hlen hF1 hF2
    hex hsl hsk
  obtain ⟨st1, xv, as1, rs, st2, st3, hnh, h1, h2, hcx, hcin, hal, hrl, hz, h3, hxS, honeS, rfl⟩ := disp_parse hc
  have hr3 : opHint (.allocFrameSel nfp x callees) = false := rfl
  obtain ⟨hK3, hnfp3, hres3, hcur3, -⟩ := storesSt_gives hr3 h3
  obtain ⟨hop, -, -⟩ := fireH_spec h2
  -- the instructions
  have hat' : CodeAt (blockOps X.pf.fn.body 0) pos
      (dispatchPre pos nfp back x entry first args ++
        (LOp.jump one entry nfp :: callRets nfp args.length rets)) := by
    simpa [stmtOps] using hat
  obtain ⟨hatP, hatJR⟩ := codeAt_append.mp hat'
  obtain ⟨hatJ, hatR⟩ := codeAt_cons.mp hatJR
  rw [dispatchPre_length] at hatJ hatR
  obtain ⟨hatBT, hatS⟩ := codeAt_append.mp hatP
  obtain ⟨hatB, hatT⟩ : CodeAt (blockOps X.pf.fn.body 0) pos [LOp.set back (.local (pos + args.length + 6))] ∧
      CodeAt (blockOps X.pf.fn.body 0) (pos + 1) (callStores nfp back args) := codeAt_append.mp hatBT
  replace hatS : (blockOps X.pf.fn.body 0)[pos + (args.length + 4)]? = some (LOp.slot x first entry) := by
    have := (codeAt_cons.mp hatS).1
    rwa [List.length_append, callStores_length, List.length_singleton,
      show pos + (1 + (args.length + 3)) = pos + (args.length + 4) by omega] at this
  obtain ⟨hpos, -⟩ := hX.code (codeAt_cons.mp hatB).1
  obtain ⟨hposS, -⟩ := hX.code hatS
  obtain ⟨hposJ, -⟩ := hX.code hatJ
  obtain ⟨opJ, -, hofJ, hsmJ⟩ := hX.op hatJ
  cases hofJ
  simp only [OpSmall] at hsmJ
  -- the head
  have hpb : pbS X.cx X.σ (.dispatch h callees nfp back x entry one first args rets) csk pos =
      IW.bufsOf (hintsAt X.cx pos) ++ IW.bufsOf (hintsAt X.cx (pos + 1)) := rfl
  have hpairs : X.PairsAt pos nb := by rw [hpb, List.append_assoc] at hpr; exact hpr.take
  have hpairs1 : X.PairsAt (pos + 1) (nb + (IW.bufsOf (hintsAt X.cx pos)).length) := by
    rw [hpb, List.append_assoc] at hpr; exact hpr.drop.take
  obtain ⟨as', hcsk', hbd⟩ := drain_bq h1
  have hres2 : st.res = true → st2.res = true ∧ IW.bufsOf (hintsAt X.cx pos) = [] := fun r =>
    ⟨((fireH_bq h2).2 ((hbd.2 r).2)).2, ((fireH_bq h2).2 ((hbd.2 r).2)).1⟩
  have hnxt : IW.bufsOf (hintsAt X.cx pos) ≠ [] → X.nxtOf nb nc = X.I.cur + (X.bufs.take nb).sum :=
    fun hne => nxtOf_nil (hA.take_nil fun r => hne (hres2 r).2) nb
  obtain ⟨as, a2, rfl, hhint, hg2, hI2⟩ := hH X hX pos hpos _ _ st st1 st2 h1 h2 hop en nb _ a hA.inv
    hp.lead hpairs hnxt
  rw [nxtOf_add] at hI2
  obtain ⟨as0, rfl⟩ := hcur
  set nb1 := nb + (IW.bufsOf (hintsAt X.cx pos)).length with hnb1
  -- the state after the dispatch, every `HeapBuf` hint fired
  have hcsk : ctrlSplit (as.map Stmt.atom ++ Stmt.dispatch xv callees as1 rs :: csk') =
      some (.dispatch xv callees as1 rs, csk') := by
    rw [ctrlSplit_atoms]; rfl
  have hcs' : ctrlSplit (as0.map Stmt.atom ++ (as.map Stmt.atom ++ Stmt.dispatch xv callees as1 rs :: csk')) =
      some (.dispatch xv callees as1 rs, csk') := by
    rw [ctrlSplit_atoms]; exact hcsk
  have hopsT : (opsS X.σ (.dispatch h callees nfp back x entry one first args rets)
      (as.map Stmt.atom ++ Stmt.dispatch xv callees as1 rs :: csk')).2.2 = true := by
    simp [opsS, hcsk]
  have hopsC : (opsS X.σ (.dispatch h callees nfp back x entry one first args rets)
      (as0.map Stmt.atom ++ (as.map Stmt.atom ++ Stmt.dispatch xv callees as1 rs :: csk'))).2.1 = csk' := by
    simp [opsS, hcs']
  have hres' : (readRets (st3.add entry) nfp args.length rets).res = true := by
    unfold readRets
    rw [readRets_res]
    exact hres3
  have hFp : Fpost = [] := hF1 hopsT hres'
  have hnbF : nb1 + (IW.bufsOf (hintsAt X.cx (pos + 1))).length = X.bufs.length := by
    rw [hFp, hpb, List.length_append] at hlen
    simp only [List.length_nil] at hlen
    omega
  -- the call event
  have hns : pick X.σ xv as1 rs 0 callees ≠ .stuck := by
    intro hst
    have h' := hp.atoms
    unfold PathK at h'
    rw [walk_cons, walk1, hst] at h'
    simp [Out.seq] at h'
  obtain ⟨j, hj, hσx, hE1⟩ := pick_out 0 callees _ rfl hns
  rw [Nat.zero_add] at hσx
  obtain ⟨hpf, hpk⟩ := PathK.stmt (E := [.call callees[j] as1 rs]) hp (by rw [walk1]; exact hE1)
  set en1 := en ++ as.map Ev.atom with hen1
  set e : Ev := .call callees[j] as1 rs with he_def
  set cl : Call := ⟨callees[j], as1, rs, true⟩ with hcl_def
  have he : e.call? = some cl := rfl
  have hpfx1 : en1 ++ [e] <+: X.es := hpf
  have hcl1 : (calls en1).length = nc := by rw [hen1, calls_atomsEv]; exact hA.calls
  have hcj := calls_getElem_of_prefix he hpfx1
  rw [hcl1] at hcj
  -- the kid
  rcases hks : X.ksOf ck nc with _ | ⟨⟨kfp, ckj⟩, ks'⟩
  · simp [cplS, hcs', hks] at hcpl
  simp only [cplS, hcs', hks] at hcpl
  obtain ⟨hseg, hjmp⟩ := hcpl
  obtain ⟨hsegBT, hsegS⟩ := List.forall_mem_append.mp hseg
  obtain ⟨hsegB, hsegT⟩ : SegHolds X.Γ (addressOfIndex X.fp) [LOp.set back (.local (pos + args.length + 6))] ∧
      SegHolds X.Γ (addressOfIndex X.fp) (callStores nfp back args) := List.forall_mem_append.mp hsegBT
  obtain ⟨hkfp, hks1⟩ := ksOf_cons hks
  obtain ⟨k, hkk, hkn, hkv⟩ := (kidsValid_getW hE.kidsValid).2 _ cl hcj
  obtain ⟨htfX, hname, hpa, -⟩ := fnOf_spec hE.fnOf
  have hW0 := hE.chk
  have hWc := hW0.compiled
  have hstat := dispatch_static hW0 htfX hpa hds
  have hncont : callees.contains X.tf.core.id = false := by
    have hl := hE.loopOk
    simp only [loopB, Bool.and_eq_true, List.all_eq_true] at hl
    simpa using (hl.1.2 _ hds).2
  have hneq : cl.f ≠ X.f := by
    intro he'
    have : callees.contains X.tf.core.id = true := by
      rw [List.contains_iff_mem]
      rw [show X.tf.core.id = X.f from hname, ← he']
      exact List.getElem_mem hj
    rw [hncont] at this; cases this
  have hnl : X.W.core.loop X.f = true → nc + 1 < X.kids.length := fun hl => by
    have := Env.not_last hX hE he hpfx1 hneq hl
    rwa [hcl1] at this
  have hkB : X.kidsB[nc]? = some k := kidsB_get hkk hnl
  have hkp := kidPos_get (fs := X.W.fsB) (lp := X.W.core.loop) (p := (X.I.fp, X.I.cur)) (f := X.f)
    (bufs := X.bufs) (kids := X.kids) (by unfold kidsB at hkB; exact hkB)
  obtain ⟨J, hJ, hJt, hJfp, hJcur⟩ := insts_kid_cur (fs := X.W.fsB) (lp := X.W.core.loop) (H := X.W.hdrB) X.T _
    X.hdr X.I hE.inst _ k _ (by rw [hX.node]; exact hkk) (by rw [hX.node]; exact hkp)
  have hkfps := honest_kidFps hE.inst
  have en1' : X.I.t.name = X.f := by rw [hX.node]; rfl
  have en2' : X.I.t.bufs = X.bufs := by rw [hX.node]; rfl
  have en3' : X.I.t.kids = X.kids := by rw [hX.node]; rfl
  rw [en1', en2', en3'] at hkfps
  have hJfp' : X.I.kidFps[nc]? = some J.fp := by
    rw [hkfps, List.getElem?_map, hkp, hJfp]
    rfl
  obtain rfl : kfp = J.fp := Option.some.inj (hkfp.symm.trans hJfp')
  have hkfpE : J.fp = X.nxtOf X.bufs.length nc := by
    rw [hJfp, nxtOf_all]; unfold kidsB; rfl
  have hend := honest_end hJ
  have hTU : X.T.total X.W.fsB ≤ X.U := le_two_pow_logMem _
  have hU28 := hX.U28
  have hkle : J.fp ≤ maxCells := by omega
  -- the jump's words, read on the honest memory: the shared frame
  have hjmp0 := hjmp
  obtain ⟨cJ, dJ, fJ, hcR, hdR, hfR, -, -, -, hc0, htk0⟩ := hjmp0
  obtain ⟨hfJ, -⟩ := htk0 (fun h0 => hc0 h0)
  subst hfJ
  have hkf : X.L.read (addressOfIndex X.fp * addressOfIndex nfp) = some (ofK (addressOfIndex J.fp)) := hfR
  have hnfpM : X.M (X.fp + nfp) = ofK (g ^ J.fp) := (hX.readF hsmJ.2.2 hkf).2
  -- the selector: read on the path, the picked callee's slot in the table
  have hr : xv ∈ X.reads := hsk xv (by
    rw [pathSels_atoms]
    exact sels1_pathSels _ _ _ xv (by simp [sels1]))
  have hcell : cellP X.pf.locs xv = some x := by
    have : vcell X.cx.locs xv = some x := by simpa [isCell] using hcx
    exact this
  have hMx : X.M (X.fp + x) = ofK (g ^ j) := by rw [(hX.cell xv hr x hcell).2, hσx]
  have htab := Env.tables hX hE htb
  simp only [List.length_map] at htab
  have hslot : X.W.slots.vals[first + j]? = some (.entry callees[j]) :=
    htab.2 j callees[j] (by simp [hj])
  have hsel : X.SelIn x first := ⟨j, hMx, by have := htab.1.1; omega, htab.1.2 j (by omega)⟩
  -- the reservation (C)
  obtain ⟨rd0, hH0⟩ := hE.honest
  have hresv := ((hE.hC X.W hW0 X.hdr rd0 X.T hE.main hH0 X.L hE.covers hE.log28 X.I hE.inst X.f X.σ X.bufs X.kids
    hX.node X.tf
    htfX hname X.pf hpa X.es X.vs hX.walk).2 nc cl k _ hcj hkk hkp).2 rfl (callees, nfp, x) hds j
    (List.getElem?_eq_getElem hj) (hstat.1 _ (List.getElem_mem hj)) (by have := hstat.2; simp only at this; omega)
    (by rw [← hJfp]; exact hnfpM) hMx
  rw [← hJfp, hkfpE] at hresv
  -- the return address's `SET`
  obtain ⟨b2, hsb, hgb, hnb, hcb, hmb, -⟩ := hX.seg_run_m _ [] pos hatB
    (fun o' h' => by obtain rfl := List.mem_singleton.mp h'; rfl) hsegB
    (fun i hi => absurd hi (Nat.not_lt_zero _)) (fun o' h' x' first' dst' e' => by subst e'; simp at h')
    (show [LOp.set back (.local (pos + args.length + 6))].foldlM (opIn X.cx none) st2 = some (st2.add back) by
      simp [opIn]) hhint hg2 hI2.minv hI2.tables
  have hIS : X.WInv en1 nb1 (X.nxtOf nb1 nc) (st2.add back) b2 :=
    hI2.bump rfl rfl rfl hI2.hq hgb (hnb.trans hI2.next) hcb hmb
  -- the shared frame stored
  have hnxP : IW.bufsOf (hintsAt X.cx (pos + 1)) ≠ [] → X.nxtOf nb1 nc = X.I.cur + (X.bufs.take nb1).sum := by
    intro hne
    have hr2 : st2.res = false := by
      by_contra hr'
      exact hne ((storesSt_bq hr3 h3).2 (by simpa [MSt.add] using hr')).1
    exact nxtOf_nil (hA.take_nil fun r => by rw [(hres2 r).1] at hr2; cases hr2) nb1
  obtain ⟨a4, hs4, hgb4, hI4⟩ := hX.stores_run hr3 hatT
    (fun i hi => by
      have := noHints_at hnh (i := i) (by omega)
      rwa [show pos + 2 + i = pos + 1 + 1 + i by omega] at this)
    hsegT hIS h3 hpairs1 hnxP (by rw [nxtOf_add, hnbF]; exact hresv)
  rw [nxtOf_add, hnbF] at hI4
  -- the table read
  obtain ⟨a5, hs5, hg5, hn5, hc5, hm5, -⟩ := hX.op_run_m hatS rfl (hsegS _ (List.mem_singleton_self _))
    (fun x' f' d' e' => by cases e'; exact hsel)
    (hX.noHint hposS (by
      have := noHints_at hnh (i := args.length + 2) (by omega)
      rwa [show pos + 2 + (args.length + 2) = pos + (args.length + 4) by omega] at this) a4)
    hI4.minv hI4.tables (show opIn X.cx none st3 (.slot x first entry) = some (st3.add entry) by
      simp [opIn, need, hxS])
  have hI5 : X.WInv en1 X.bufs.length (X.nxtOf X.bufs.length nc + k.block X.W.fsB X.W.core.loop)
      (st3.add entry) a5 :=
    hI4.bump rfl rfl rfl hI4.hq hg5 (hn5.trans hI4.next) hc5 hm5
  have hsP : TSeg X.prog X.L X.C (args.length + 5) (X.pc0 + pos) X.fp a (X.pc0 + (pos + (args.length + 5)))
      X.fp a5 := by
    rw [show X.pc0 + (pos + 1 + (args.length + 3)) = X.pc0 + (pos + (args.length + 4)) by omega] at hs4
    rw [show X.pc0 + (pos + (args.length + 4)) + 1 = X.pc0 + (pos + (args.length + 5)) by omega] at hs5
    have := (TSeg.trans (n := 1) (pc1 := X.pc0 + (pos + 1)) hsb hs4).trans hs5
    rwa [show 1 + (args.length + 3) + 1 = args.length + 5 by omega] at this
  have hg5a : LeanVM.Compiler.Grows a a5 := fun c' hc' => hg5 _ (hgb4 _ (hgb _ (hg2 _ hc')))
  -- the slot read: the entry cell holds the picked callee's entry
  obtain ⟨tfg, fn, htfg, hfn, hgn, hfind⟩ : ∃ tfg fn, tfg ∈ X.W.p ∧ tfg.core = fn ∧ fn.id = callees[j] ∧
      X.W.core.find? callees[j] = some fn := by
    have hv := hkv rfl
    cases k with
    | phantom => exact hv.elim
    | node g' σ' bufs' kids' =>
      obtain ⟨fn, hf, -⟩ := hv
      have hg' : g' = callees[j] := by simpa [Memory.Tree.name, hcl_def] using hkn
      subst hg'
      obtain ⟨tfg, htfg, hfn, hnm⟩ := core_find hf
      exact ⟨tfg, fn, htfg, hfn, hnm, hf⟩
  have hentg : X.W.ent callees[j] < X.C.ops.size := by
    have := Env.ent_lt hX hE htfg
    rwa [hfn, hgn] at this
  have hops := hX.ops_le
  have hentry : X.L.read (addressOfIndex X.fp * addressOfIndex entry) =
      some (ofK (addressOfIndex (X.W.ent callees[j]))) := by
    obtain ⟨opS, -, hofS, hsmS⟩ := hX.op hatS
    cases hofS
    simp only [OpSmall] at hsmS
    obtain ⟨p, v3, hpR, -, hv3, hrd⟩ := hsegS _ (List.mem_singleton_self _)
    have hp' := (hX.readF hsmS.1 hpR).2
    rw [hMx] at hp'
    subst hp'
    have hjt := jt_covers hWc hE.main hH0 hE.covers (first + j) _ _ hslot rfl
    have e : (ofK (g ^ j)).limb 0 * addressOfIndex (X.Γ.l.tablesBase + first) =
        addressOfIndex (X.W.layout.tablesBase + (first + j)) := by
      simp only [limb_ofK, addressOfIndex, ← pow_add]
      rw [show X.Γ.l.tablesBase = X.W.layout.tablesBase from rfl]
      congr 1
      omega
    rw [e] at hrd
    have hw := Option.some.inj (hjt.symm.trans hrd)
    refine hv3.trans (congrArg some ?_)
    rw [← hw]
    have hb : X.W.ent callees[j] < u128Bound := by unfold u128Bound; omega
    exact Layout.immediateWord_pow (l := X.W.layout) (layout_gpow _ _) hb
  -- the jump
  have hW5 : ∀ c', (st3.add entry).has c' = true → a5.W (X.fp + c') := fun c' h => hm5.S c' h
  have hnoJ := hX.noHint hposJ (by
    have := noHints_at hnh (i := args.length + 3) (by omega)
    rwa [show pos + 2 + (args.length + 3) = pos + (args.length + 5) by omega] at this) a5
  have hmax : maxCells ≤ 2 ^ 63 := maxCells_le
  have hJU : J.fp < X.U := by
    have := (hX.deref_kid hatT hsegT hkf hkle (off := 0) (src := back) (by simp [callStores])).2.1
    omega
  rcases jump_tracked X hX _ one entry nfp hatJ _ _ (jumpAt_reads hjmp)
      (fun d fv ⟨⟨hfv, _⟩, hd, _⟩ => ⟨X.W.ent callees[j], J.fp,
        by rw [Option.some.inj (hd.symm.trans hentry), limb_ofK], by rw [hfv, limb_ofK], hentg,
        by omega⟩)
      a5 a5 hnoJ (hW5 _ (MSt.has_add.mpr (Or.inr honeS))) (hW5 _ (MSt.has_add.mpr (Or.inl rfl)))
      (hW5 _ (MSt.has_add.mpr (Or.inr hnfp3))) with
    ⟨⟨⟨⟩, -⟩, -⟩ | ⟨d, fv, pc', fp', ⟨⟨hfv, gq, hgq, hdq, r, hkr, hrr, hsegR, hnext⟩, hdR', -⟩, e1, e2, TJ⟩
  have hd := Option.some.inj (hdR'.symm.trans hentry)
  obtain ⟨hpc', hfp'⟩ := TSeg.bound TJ one_pos
  rw [hd, limb_ofK] at e1
  rw [hfv, limb_ofK] at e2
  obtain rfl : pc' = X.W.ent callees[j] := gpow_inj (by omega) (by omega) e1
  obtain rfl : fp' = J.fp := gpow_inj (by omega) (by omega) e2
  -- the callee's run
  obtain ⟨σ', bufs', kids', rfl, hpl, es', vs', hw', hvl⟩ : ∃ σ' bufs' kids',
      k = .node callees[j] σ' bufs' kids' ∧ fn.params.length = args.length ∧
      ∃ es' vs', walk σ' fn.body = .ret es' vs' ∧ vs'.length = rets.length := by
    have hv := hkv rfl
    cases k with
    | phantom => exact hv.elim
    | node g' σ' bufs' kids' =>
      obtain ⟨fn', hf', hpar, es', vs', hw', hvs, -, -⟩ := hv
      have hg' : g' = callees[j] := by simpa [Memory.Tree.name, hcl_def] using hkn
      subst hg'
      rw [hfind] at hf'
      obtain rfl := Option.some.inj hf'
      refine ⟨σ', bufs', kids', rfl, ?_, es', vs', hw', ?_⟩
      · have := congrArg List.length hpar; simp [hcl_def] at this; omega
      · have := congrArg List.length hvs; simp [hcl_def] at this; omega
  have hJn : J.t.name = callees[j] := by rw [hJt]; rfl
  have hJm : J.t.name ≠ 1 := by
    rw [hJn]; exact no_main_call hWc htfX hX.walk cl (List.mem_of_getElem? hcj)
  have hnd := hWc.nodup
  have hcur5 : (st3.add entry).cur = none := by
    show st3.cur = none
    rw [hcur3]
    exact (fireH_cur h2).1.trans (drain_cur h1)
  have hnb6 : (bufHints en1).length ≤ X.bufs.length := by
    rw [← hX.nbufs]
    obtain ⟨r', hr'⟩ := hpfx1
    rw [← hr']; simp [bufHints, List.filterMap_append]
  have hpre' : ∀ x' b, Written (X.pre ++ X.stepsOf en1) x' → x' = addressOfIndex b → b < X.U → a5.W b := by
    intro x' b hx hxb hb
    apply hI5.written x' b _ hxb hb
    rw [dsteps_all hX hcur5 (by omega)]
    exact hx
  have hpreJ : InstPre X.W X.T X.L X.C J (X.pre ++ X.stepsOf en1) (X.pops ++ X.popsOf en1) a5 := {
    next := by rw [hI5.next, hJcur, nxtOf_all]; rfl
    cur := hI5.cur
    entry := by
      intro tf htf hname'
      obtain rfl : tf = tfg := eq_of_name hnd htf htfg (by rw [hname', hJn, ← hgn, ← hfn])
      exact hX.stored_entry hr3 h3 hatT hsegT hkf hkle hnfpM (hI4.minv.mono hg5) (by rw [hfn]; exact hpl)
    tables := fun s hs h => hI5.tables s hs
      (hct callees[j] (List.getElem_mem hj) (fun _ h => nomatch h) s (hJn ▸ h))
    written := hpre'
    ret := fun _ => ⟨X.pc0 + (pos + args.length + 6), X.fp, by
        rw [show retRegs X.L (addressOfIndex J.fp) = some r from hkr.1, hrr]; rfl,
      by have := hX.next_lt hatJ; omega, hX.fp_lt⟩ }
  obtain ⟨post1, hplace⟩ := hX.kid_place he hpfx1 (by rw [hcl1]; exact hkk)
  obtain ⟨post2, hpplace⟩ := hX.kid_pplace he hpfx1 (by rw [hcl1]; exact hkk)
  rw [hcl1] at hplace
  have hpid := Ok.kid_preId hX en1
  rw [hcl1] at hpid
  obtain ⟨nJ, pcJ, fpJ, aJ, TSJ, hretJ, hpost⟩ := hE.kids _ _ J hkk hJ hJt hJfp'
    ⟨callees[j], σ', bufs', kids', rfl⟩ (X.pre ++ X.stepsOf en1) (X.pops ++ X.popsOf en1)
    hpid ⟨post1, by rw [hJt]; exact hplace⟩ ⟨post2, by rw [hJt]; exact hpplace⟩ a5 hpreJ
  simp only [hJm, ↓reduceIte] at hretJ
  rw [show retRegs X.L (addressOfIndex J.fp) = some r from hkr.1] at hretJ
  rw [hJn] at TSJ
  obtain ⟨hpcJ, hfpJ⟩ := TSeg.bound' TSJ hentg (by omega)
  rw [hrr] at hretJ
  simp only [Option.some.injEq, Registers.mk.injEq] at hretJ
  obtain rfl : pcJ = X.pc0 + (pos + args.length + 6) :=
    gpow_inj (by omega) (by have := hX.next_lt hatJ; omega) hretJ.1.symm
  obtain rfl : fpJ = X.fp := gpow_inj (by omega) (by have := hX.fp_lt; omega) hretJ.2.symm
  -- the returned words read back
  have hatR' : CodeAt (blockOps X.pf.fn.body 0) (pos + args.length + 6) (callRets nfp args.length rets) := by
    rw [show pos + args.length + 6 = pos + (args.length + 5) + 1 by omega]; exact hatR
  have hnxJ : aJ.next = X.nxtOf X.bufs.length (nc + 1) := by
    rw [hpost.next, hJcur, nxtOf_succ hkB, nxtOf_all, hJt]
    have := block_le_total (fs := X.W.fsB) (lp := X.W.core.loop) (Memory.Tree.node callees[j] σ' bufs' kids')
    unfold kidsB
    omega
  obtain ⟨aR, hsR, hgR, hIR⟩ := hX.call_post hI5 hcur5 he hpfx1 hatR'
    (fun i hi => by
      have := noHints_at hnh (i := args.length + 4 + i) (by omega)
      rwa [show pos + 2 + (args.length + 4 + i) = pos + args.length + 6 + i by omega] at this)
    hsegR hpost.grows (MSt.has_add.mpr (Or.inr hnfp3)) hnfpM
    (fun i hi => ⟨by have := Ok.rets_read hX hatR' hsegR hkf hkle hi; omega, by
        have := hpost.rets fn (by rw [hJn]; exact hfind) es' vs' (by rw [hJt]; exact hw') i (by omega)
        rwa [hpl] at this⟩)
    (fun s' => by rw [hcl1, kps_headD hkk, ← hJt]; exact hpost.cur s')
    (fun x' b hx hxb hb => by rw [hcl1, kss_headD hkk, ← hJt] at hx; exact hpost.written x' b hx hxb hb)
    hnxJ hnb6 (by
      intro v hv cc hcc
      rcases List.mem_append.mp hv with hv | hv
      · exact Or.inl (hW5 cc (MSt.has_add.mpr (Or.inr (hK3 cc (MSt.has_add.mpr (Or.inr
          (cellsIn_mem hcin hv hcc)))))))
      · right
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hv
        have hi1 : i < rs.length := (List.getElem?_eq_some_iff.mp hi).1
        have hi' : i < rets.length := by rw [← hrl]; exact hi1
        have hmz : (v, rets[i]) ∈ rs.zip rets :=
          List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨hi, List.getElem?_eq_getElem hi'⟩⟩
        have := List.all_eq_true.mp hz _ hmz
        simp only [isCell] at this
        rw [show X.cx.locs = X.pf.locs from rfl, hcc] at this
        simp only [beq_iff_eq, Option.some.injEq] at this
        rw [this]
        exact List.getElem_mem _)
  have hnbX : nb + (pbS X.cx X.σ (.dispatch h callees nfp back x entry one first args rets)
      (as.map Stmt.atom ++ Stmt.dispatch xv callees as1 rs :: csk') pos).length = X.bufs.length := by
    rw [hpb, List.length_append]; omega
  refine ⟨args.length + 5 + (1 + (nJ + rets.length)),
    X.pc0 + (pos + stmtSize (.dispatch h callees nfp back x entry one first args rets)), X.fp, aR,
    ?_, fun x' hx => hgR _ (hpost.grows _ (hg5a _ hx)),
    Or.inl ⟨rfl, rfl, hopsT, ⟨[], by rw [hopsC]; rfl⟩, en1 ++ [e], nc + 1,
      ⟨?_, by rw [calls_snoc_call he, List.length_append, hcl1]; rfl, fun _ => hres', ?_⟩, hpk,
      by simp only [hopsC, hks1]; exact hnext⟩⟩
  · have := hsP.trans (TJ.trans (TSJ.trans hsR))
    rwa [show pos + args.length + 6 + rets.length =
      pos + stmtSize (.dispatch h callees nfp back x entry one first args rets) by
        simp only [stmtSize]; omega] at this
  · rw [hnbX]; exact hIR
  · intro hl hn
    exfalso
    have := hnl hl
    rw [(kidsValid_getW hE.kidsValid).1] at this
    omega

end IW

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.IW.ts_chain_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.IW.ts_chain_env

/-- info: 'LeanVM.Compiler.Complete.IW.ts_disp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.IW.ts_disp
