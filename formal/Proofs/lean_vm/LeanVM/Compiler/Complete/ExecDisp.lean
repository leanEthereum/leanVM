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
(`disp_parse`), its head's hints then the shared frame's reservation (`Ok.resSel_hintAt`, C's
dispatch part), its stores, header and table read (`dispatchPre_fold`), the jump to the picked
callee's entry (its slot's word on the honest memory), the callee's run (its
`InstTracked` from the instance's environment) and the returned words read back (`Ok.call_post`).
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
    {h : List LHint} {join x entry one sfp : Cell} {firsts : List ℕ} {stages : List (List (List PStmt))}
    (hm : ∀ t ∈ tablesOf [.chain h join x entry one sfp firsts stages], t ∈ tablesOf X.pf.fn.body)
    (hT : ∀ st ∈ stages, ∀ pa ∈ st, X.TL ck X.Fin kret khalt pa) :
    X.TS ck X.Fin kret khalt (.chain h join x entry one sfp firsts stages) :=
  ts_chain hX hH hT fun i hi => by
    have := (Env.tables hX hE (hm _ (by simpa [tablesOf] using tablesStages_get firsts stages i hi))).1
    simpa using this

end IW

/-- **What the check gives of a fused dispatch.** -/
theorem disp_parse {cx : MCx} {h : List LHint} {callees : List FnId} {nfp joinCell x entry one sfp : Cell}
    {first : ℕ} {args rets : List Cell} {pos : ℕ} {exit : Bool} {cs cs' : List Stmt} {st st' : MSt}
    (hc : chkS cx (.dispatch h callees nfp joinCell x entry one sfp first args rets) pos exit cs st =
      some (st', cs')) :
    ∃ st1 xv as rs s2 st3, noHints cx (pos + 1) (args.length + 5 + rets.length) = true ∧
      (hintsAt cx pos).getLast? = some (.allocFrameSel nfp x callees) ∧
      drain cx st cs = some (st1, .dispatch xv callees as rs :: cs') ∧
      fireH cx st1 (hintsAt cx pos).dropLast = some s2 ∧ s2.has x = true ∧
      isCell cx xv x = true ∧ cellsIn cx ({ s2 with res := true }.add nfp) as = true ∧
      as.length = args.length ∧ rs.length = rets.length ∧
      (rs.zip rets).all (fun q => isCell cx q.1 q.2) = true ∧
      storeArgs ({ s2 with res := true }.add nfp) nfp args = some st3 ∧ st3.has sfp = true ∧
      ((((st3.addH nfp (2 + args.length + rets.length)).addH nfp 1).add joinCell).addH nfp 0).has x = true ∧
      ((((st3.addH nfp (2 + args.length + rets.length)).addH nfp 1).add joinCell).addH nfp 0).has one = true ∧
      st' = readRets
        (((((st3.addH nfp (2 + args.length + rets.length)).addH nfp 1).add joinCell).addH nfp 0).add entry) nfp
        args.length rets := by
  simp only [chkS] at hc
  split at hc
  · cases hc
  next hne =>
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hne
  split at hc
  · next st1 xv fs as rs rest h1 =>
    split at hc
    · next st2 h2 =>
      split at hc
      · cases hc
      next hcnd =>
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hcnd
      obtain ⟨⟨⟨⟨⟨rfl, hcx⟩, hcin⟩, hal⟩, hrl⟩, hz⟩ := hcnd
      split at hc
      · next st3 h3 =>
        split at hc
        · cases hc
        next hsf =>
        split at hc
        · cases hc
        next hxo =>
        simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hxo
        simp only [Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        unfold fireHD at h2
        split at h2
        · next s2 hs2 =>
          obtain ⟨hsx, rfl⟩ := need_some h2
          exact ⟨st1, xv, as, rs, s2, st3, hne.1, hne.2, h1, hs2, hsx, hcx, hcin, hal, hrl, hz, h3,
            by simpa using hsf, hxo.1, hxo.2, rfl⟩
        · cases h2
      · cases hc
    · cases hc
  · cases hc

/-- **A dispatch's instructions before its jump, on the check's state**: the stores, the join's
`SET`, the return address's store, the table read. -/
theorem dispatchPre_fold (cx : MCx) {pos nfp joinCell x entry sfp first : ℕ} {args rets : List Cell}
    {st0 st3 : MSt} (hn : st0.has nfp = true) (h3 : storeArgs st0 nfp args = some st3)
    (hsf : st3.has sfp = true)
    (hx : ((((st3.addH nfp (2 + args.length + rets.length)).addH nfp 1).add joinCell).addH nfp 0).has x = true) :
    (dispatchPre pos nfp joinCell x entry sfp first args rets).foldlM (opIn cx none) st0 =
      some (((((st3.addH nfp (2 + args.length + rets.length)).addH nfp 1).add joinCell).addH nfp 0).add
        entry) := by
  unfold storeArgs at h3
  obtain ⟨ha, rfl⟩ := need_some h3
  have hn' : ((List.range args.length).foldl (fun st k => st.addH nfp (2 + k)) st0).has nfp = true := by
    unfold MSt.has; rw [foldl_addH_S nfp (2 + ·)]; exact hn
  generalize hS : (List.range args.length).foldl (fun st k => st.addH nfp (2 + k)) st0 = S at hn' hx hsf
  unfold dispatchPre
  rw [List.foldlM_append, List.foldlM_append,
    stores_fold cx nfp args 0 st0 hn (fun a h => List.all_eq_true.mp ha a h), ← List.range_eq_range', hS]
  have e0 : opIn cx none S (.deref nfp (argBase + args.length + rets.length) nfp) =
      some (S.addH nfp (2 + args.length + rets.length)) := by simp [opIn, hn', argBase]
  have e1 : opIn cx none (S.addH nfp (2 + args.length + rets.length)) (.deref nfp 1 sfp) =
      some ((S.addH nfp (2 + args.length + rets.length)).addH nfp 1) := by simp [opIn, has_addH, hn', hsf]
  have e2 : opIn cx none ((S.addH nfp (2 + args.length + rets.length)).addH nfp 1)
      (.set joinCell (.local (pos + args.length + 6))) =
      some (((S.addH nfp (2 + args.length + rets.length)).addH nfp 1).add joinCell) := by simp [opIn]
  have e3 : opIn cx none (((S.addH nfp (2 + args.length + rets.length)).addH nfp 1).add joinCell)
      (.deref nfp 0 joinCell) =
      some ((((S.addH nfp (2 + args.length + rets.length)).addH nfp 1).add joinCell).addH nfp 0) := by
    simp [opIn, has_addH, MSt.has_add, hn']
  have e4 : opIn cx none ((((S.addH nfp (2 + args.length + rets.length)).addH nfp 1).add joinCell).addH nfp 0)
      (.slot x first entry) =
      some (((((S.addH nfp (2 + args.length + rets.length)).addH nfp 1).add joinCell).addH nfp 0).add
        entry) := by
    simp [opIn, need, hx]
  simp only [List.foldlM_cons, List.foldlM_nil, e0, e1, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some, e2, e3, e4]

namespace IW

variable {X : IW} {ck : List (Opcode → ℕ)}

/-- **A fused dispatch's shared frame reserved on the track**, from C's reservation at the bump
pointer: its base written to the frame pointer's cell. -/
theorem Ok.resSel_hintAt (_hX : X.Ok) {a : Track} {nfp x : Cell} {callees : List FnId} {n sz : ℕ}
    (hres : ResVal X.M X.U X.fp n sz (X.xh (.allocFrameSel nfp x callees))) (hn : a.next = n)
    (hin : a.W (X.fp + x)) :
    ∃ a', HintAt X.C X.M X.U X.fp a (X.xh (.allocFrameSel nfp x callees)) a' ∧ a'.next = n + sz ∧
      a'.W (X.fp + nfp) ∧ LeanVM.Compiler.Grows a a' ∧ a'.cur = a.cur := by
  subst hn
  obtain ⟨a', hat, hn', hc'⟩ := hintAt_of_res (C := X.C) (h := X.xh (.allocFrameSel nfp x callees))
    (by simpa [IW.xh, resolveHint, execHint, HintIn] using hin) hres
  refine ⟨a', hat, hn', ?_, hintAt_grows hat, hc'⟩
  simp only [IW.xh, resolveHint, execHint, HintAt] at hat
  obtain ⟨_, _, _, _, _, rfl⟩ := hat
  exact Or.inr rfl

/-- **A fused dispatch, tracked.** -/
theorem ts_disp (hX : X.Ok) (hE : X.Env ck) {kret khalt : Prop} {h : List LHint} {callees : List FnId}
    {nfp joinCell x entry one sfp : Cell} {first : ℕ} {args rets : List Cell}
    (hds : (callees, nfp, x) ∈ dispatchSites X.pf.fn.body)
    (htb : (first, callees.map some) ∈ tablesOf X.pf.fn.body) (hct : ∀ g ∈ callees, X.CallTab none g) :
    X.TS ck X.Fin kret khalt (.dispatch h callees nfp joinCell x entry one sfp first args rets) := by
  intro pos exit cs csk csk' st st' next kj en nb nc a K Fpost hat hc hcpl hkb hcur hA hp hpr hlen hF1 hF2
    hex hsl hsk
  obtain ⟨st1, xv, as1, rs, s2, st3, hnh, hlast, h1, h2, hs2x, hcx, hcin, hal, hrl, hz, h3, hsf3, hxS, honeS,
      rfl⟩ :=
    disp_parse hc
  obtain ⟨hop, hf2, hq2⟩ := fireH_spec h2
  -- the instructions
  have hlenP := dispatchPre_length pos nfp joinCell x entry sfp first args rets
  have hat' : CodeAt (blockOps X.pf.fn.body 0) pos
      (dispatchPre pos nfp joinCell x entry sfp first args rets ++
        (LOp.jump one entry nfp :: callRets nfp args.length rets)) := by
    simpa [stmtOps] using hat
  obtain ⟨hatP, hatJR⟩ := codeAt_append.mp hat'
  obtain ⟨hatJ, hatR⟩ := codeAt_cons.mp hatJR
  rw [hlenP] at hatJ hatR
  obtain ⟨hposJ, -⟩ := hX.code hatJ
  have hpos : pos < X.l.code.size := by omega
  obtain ⟨opJ, -, hofJ, hsmJ⟩ := hX.op hatJ
  cases hofJ
  simp only [OpSmall] at hsmJ
  -- the head: the hints but the last fire, then the shared frame's reservation
  have hpb : pbS X.cx X.σ (.dispatch h callees nfp joinCell x entry one sfp first args rets) csk pos =
      IW.bufsOf (hintsAt X.cx pos) := rfl
  have hpairs : X.PairsAt pos nb := by rw [hpb] at hpr; exact hpr.take
  have hbl : IW.bufsOf (hintsAt X.cx pos) = IW.bufsOf (hintsAt X.cx pos).dropLast := bufsOf_of_last hlast rfl
  obtain ⟨as', hcsk', hbd⟩ := drain_bq h1
  have hres2 : st.res = true → s2.res = true ∧ IW.bufsOf (hintsAt X.cx pos).dropLast = [] := fun r =>
    ⟨((fireH_bq h2).2 ((hbd.2 r).2)).2, ((fireH_bq h2).2 ((hbd.2 r).2)).1⟩
  have hnxt : IW.bufsOf (hintsAt X.cx pos).dropLast ≠ [] → X.nxtOf nb nc = X.I.cur + (X.bufs.take nb).sum :=
    fun hne => nxtOf_nil (hA.take_nil fun r => hne (hres2 r).2) nb
  obtain ⟨as, rfl, hpass⟩ := drain_pass h1
  have hpfx0 : en ++ as.map Ev.atom <+: X.es :=
    List.IsPrefix.trans ⟨(IW.leadAtoms (Stmt.dispatch xv callees as1 rs :: csk')).map Ev.atom, by
      simp [IW.leadAtoms_append, List.append_assoc]⟩ hp.lead
  obtain ⟨a2, hH2, hg2, hI2⟩ := hX.fire_tracked_of hA.inv hpass hpfx0 hpos
    (fun _ hm => List.mem_of_mem_dropLast hm) hf2 hq2 hop
    (fun k rh hk => hpairs k rh (by rw [hbl]; exact hk)) hnxt
  rw [nxtOf_add] at hI2
  obtain ⟨as0, rfl⟩ := hcur
  set nb1 := nb + (IW.bufsOf (hintsAt X.cx pos).dropLast).length with hnb1
  -- the state after the dispatch, every `HeapBuf` hint fired
  have hcsk : ctrlSplit (as.map Stmt.atom ++ Stmt.dispatch xv callees as1 rs :: csk') =
      some (.dispatch xv callees as1 rs, csk') := by
    rw [ctrlSplit_atoms]; rfl
  have hcs' : ctrlSplit (as0.map Stmt.atom ++ (as.map Stmt.atom ++ Stmt.dispatch xv callees as1 rs :: csk')) =
      some (.dispatch xv callees as1 rs, csk') := by
    rw [ctrlSplit_atoms]; exact hcsk
  have hopsT : (opsS X.σ (.dispatch h callees nfp joinCell x entry one sfp first args rets)
      (as.map Stmt.atom ++ Stmt.dispatch xv callees as1 rs :: csk')).2.2 = true := by
    simp [opsS, hcsk]
  have hopsC : (opsS X.σ (.dispatch h callees nfp joinCell x entry one sfp first args rets)
      (as0.map Stmt.atom ++ (as.map Stmt.atom ++ Stmt.dispatch xv callees as1 rs :: csk'))).2.1 = csk' := by
    simp [opsS, hcs']
  obtain ⟨hS3, hR3, hC3, hH3⟩ := storeArgs_spec h3
  set st5 := ((((st3.addH nfp (2 + args.length + rets.length)).addH nfp 1).add joinCell).addH nfp 0).add entry with hst5
  have hres' : (readRets st5 nfp args.length rets).res = true := by
    unfold readRets
    rw [readRets_res]
    exact hR3
  have hFp : Fpost = [] := hF1 hopsT hres'
  have hnbF : nb1 = X.bufs.length := by
    rw [hFp, hpb, hbl] at hlen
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
  obtain ⟨hkfp, hks1⟩ := ksOf_cons hks
  obtain ⟨k, hkk, hkn, hkv⟩ := (kidsValid_getW hE.kidsValid).2 _ cl hcj
  obtain ⟨htfX, hname, hpa, -⟩ := fnOf_spec hE.fnOf
  have hW0 := hE.chk
  have hWc := hW0.compiled
  have hstat := dispatch_static hW0 htfX hpa hds
  obtain ⟨-, hncont⟩ : dispatchOk (loopTable X.W.p) (callees, nfp, x) = true ∧
      callees.contains X.tf.core.id = false := by
    have hl := hE.loopOk
    simp only [loopB, Bool.and_eq_true, List.all_eq_true] at hl
    simpa using hl.1.2 _ hds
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
  obtain ⟨a3, hat3, hn3, hW3, hg3, hc3⟩ := hX.resSel_hintAt hresv (by rw [hI2.next, ← hnbF])
    (hI2.minv.S x hs2x)
  have hHd : LeanVM.Prover.Exec.HintsAt X.C X.M X.U X.fp a ((X.C.hints[X.pc0 + pos]?).getD []) a3 := by
    rw [hX.hints pos hpos, Option.getD_some, ← IW.hintsAt_eq X hpos,
      ← List.dropLast_append_getLast? _ hlast, List.map_append]
    exact hintsAt_append _ _ a a2 a3 hH2 ⟨a3, hat3, rfl⟩
  have hm3 : MInv X.M X.fp ({ s2 with res := true }.add nfp) a3 :=
    MInv.add (MInv.res (hI2.minv.mono hg3) true) (fun _ h => h) hW3
  have hI3 : X.WInv en1 nb1 (X.nxtOf X.bufs.length nc + k.block X.W.fsB X.W.core.loop)
      ({ s2 with res := true }.add nfp) a3 :=
    hI2.bump rfl rfl rfl hq2 hg3 hn3 hc3 hm3
  -- the instructions before the jump
  have hfold := dispatchPre_fold X.cx (pos := pos) (entry := entry) (first := first)
    (MSt.has_add.mpr (Or.inl rfl)) h3 hsf3 hxS
  have hseg0 := hseg
  have hatP0 := hatP
  cases hdp : dispatchPre pos nfp joinCell x entry sfp first args rets with
  | nil => simp [dispatchPre] at hdp
  | cons o os =>
  have hlos : os.length = args.length + 4 := by
    have := congrArg List.length hdp; rw [hlenP] at this; simp at this; omega
  rw [hdp] at hatP hseg hfold
  obtain ⟨a4, hs4, hg4, hn4, hc4, hm4, -⟩ := hX.seg_run_m o os pos hatP
    (fun o' h' => by
      rw [← hdp] at h'
      simp only [dispatchPre, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at h'
      rcases h' with ((⟨_, -, rfl⟩ | rfl | rfl) | rfl | rfl | rfl) <;> rfl)
    hseg (fun i hi => noHints_at hnh (by omega))
    (fun o' h' x' first' dst' e' => by
      rw [← hdp] at h'
      subst e'
      simp only [dispatchPre, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at h'
      rcases h' with ((⟨_, -, h'⟩ | h' | h') | h' | h' | h')
      · cases h'
      · cases h'
      · cases h'
      · cases h'
      · cases h'
      · cases h'; exact hsel)
    hfold hHd (fun x h => hg3 _ (hg2 _ h)) hm3 (fun s h ht => hg3 _ (hI2.tables s h ht))
  have hq5 := foldlM_sameQ _ hfold
  have hI4 : X.WInv en1 nb1 (X.nxtOf X.bufs.length nc + k.block X.W.fsB X.W.core.loop) st5 a4 :=
    hI3.bump hq5.2.1 hq5.2.2.1 hq5.2.2.2 (by rw [hq5.1]; exact hq2) hg4 (by rw [hn4, hn3]) (by rw [hc4, hc3]) hm4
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
    obtain ⟨iS, hiS, hsl⟩ := List.mem_iff_getElem.mp
      (show LOp.slot x first entry ∈ dispatchPre pos nfp joinCell x entry sfp first args rets by
        simp [dispatchPre])
    have hh := hseg0 iS hiS
    rw [hsl] at hh
    have hatS := hatP0 iS hiS
    rw [hsl] at hatS
    obtain ⟨opS, -, hofS, hsmS⟩ := hX.op hatS
    cases hofS
    simp only [OpSmall] at hsmS
    obtain ⟨p, v3, hpR, -, hv3, hrd⟩ := hh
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
  have hnfp5 : st5.has nfp = true :=
    MSt.has_add.mpr (Or.inr (by
      rw [has_addH]
      exact MSt.has_add.mpr (Or.inr (by rw [has_addH, has_addH, hS3]; exact MSt.has_add.mpr (Or.inl rfl)))))
  have hW5 : ∀ c', st5.has c' = true → a4.W (X.fp + c') := fun c' h => hm4.S c' h
  have hnoJ := hX.noHint hposJ (by
    have := noHints_at hnh (i := args.length + 4) (by omega)
    rwa [show pos + 1 + (args.length + 4) = pos + (args.length + 5) by omega] at this) a4
  have hmax : maxCells ≤ 2 ^ 63 := maxCells_le
  have hWst : ∀ off src, LOp.deref nfp off src ∈ dispatchPre pos nfp joinCell x entry sfp first args rets →
      st5.hasH nfp off = true → J.fp + off < X.U ∧ a4.W (J.fp + off) := by
    intro off src hmem hH
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
    have hh := hseg0 i hi
    rw [heq] at hh
    have hat1 := hatP0 i hi
    rw [heq] at hat1
    obtain ⟨op, -, hof, hsm⟩ := hX.op hat1
    cases hof
    simp only [OpSmall] at hsm
    have hlt := (hX.deref_kid hh hkf hsm.2.1 hkle).1
    exact ⟨hlt, hm4.H nfp off hH (J.fp + off) (by rw [hnfpM]; simp [pow_add]) (by omega)⟩
  have hfpI : LOp.deref nfp 1 sfp ∈ dispatchPre pos nfp joinCell x entry sfp first args rets := by
    simp [dispatchPre]
  have hH51 : st5.hasH nfp 1 = true :=
    MSt.hasH_addH.mpr (Or.inr (MSt.hasH_addH.mpr (Or.inl ⟨rfl, rfl⟩)))
  have hJU := (hWst _ _ hfpI hH51).1
  rcases jump_tracked X hX _ one entry nfp hatJ _ _ (jumpAt_reads hjmp)
      (fun d fv ⟨⟨hfv, _⟩, hd, _⟩ => ⟨X.W.ent callees[j], J.fp,
        by rw [Option.some.inj (hd.symm.trans hentry), limb_ofK], by rw [hfv, limb_ofK], hentg,
        by omega⟩)
      a4 a4 hnoJ (hW5 _ (MSt.has_add.mpr (Or.inr honeS))) (hW5 _ (MSt.has_add.mpr (Or.inl rfl)))
      (hW5 _ hnfp5) with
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
  have hcur5 : st5.cur = none := by
    have := (show SameQ s2 ({ s2 with res := true }.add nfp) from ⟨rfl, rfl, rfl, rfl⟩).trans hq5
    rw [this.2.1, (fireH_cur h2).1]; exact drain_cur h1
  have hnb6 : (bufHints en1).length ≤ X.bufs.length := by
    rw [← hX.nbufs]
    obtain ⟨r', hr'⟩ := hpfx1
    rw [← hr']; simp [bufHints, List.filterMap_append]
  have hpre' : ∀ x' b, Written (X.pre ++ X.stepsOf en1) x' → x' = addressOfIndex b → b < X.U → a4.W b := by
    intro x' b hx hxb hb
    apply hI4.written x' b _ hxb hb
    rw [dsteps_all hX hcur5 (by omega)]
    exact hx
  have hpreJ : InstPre X.W X.T X.L X.C J (X.pre ++ X.stepsOf en1) (X.pops ++ X.popsOf en1) a4 := {
    next := by rw [hn4, hn3, hJcur, nxtOf_all]; rfl
    cur := hI4.cur
    entry := by
      intro tf htf hname' c' hc'
      obtain rfl : tf = tfg := eq_of_name hnd htf htfg (by rw [hname', hJn, ← hgn, ← hfn])
      rcases entryS_cases hc' with hlt | ⟨-, h2', h3'⟩ | ⟨-, rfl⟩
      · have h01 : c' = 0 ∨ c' = 1 := by
          match c', hlt with
          | 0, _ => exact Or.inl rfl
          | 1, _ => exact Or.inr rfl
          | n + 2, h => exact absurd h (by simp)
        rcases h01 with rfl | rfl
        · exact (hWst 0 joinCell (by simp [dispatchPre]) (MSt.hasH_addH.mpr (Or.inl ⟨rfl, rfl⟩))).2
        · exact (hWst _ _ hfpI hH51).2
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h2'
        rw [hfn, hpl] at h3'
        have hi : i < args.length := by omega
        exact (hWst (argBase + i) args[i] (by
            simp only [dispatchPre, List.mem_append, List.mem_map]
            exact Or.inl (Or.inl ⟨(args[i], i),
              List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi), rfl⟩))
          (MSt.hasH_addH.mpr (Or.inr (MSt.hasH_addH.mpr (Or.inr (MSt.hasH_addH.mpr (Or.inr (hH3 i hi)))))))).2
      · -- The callee's own frame pointer: the dispatch stores it after as many return cells as the callee has.
        have hrl' : rets.length = tf.rets := by
          obtain ⟨pfg, -, hpag⟩ := fnOf_of_mem hWc htf
          rw [← (hWc.fn tf htf pfg hpag).retsLen vs' (walk_retP _ (by rw [hfn]; exact hw')), hvl]
        rw [hfn, hpl, ← hrl']
        exact (hWst (argBase + args.length + rets.length) nfp (by simp [dispatchPre])
          (MSt.hasH_addH.mpr (Or.inr (MSt.hasH_addH.mpr (Or.inr (MSt.hasH_addH.mpr (Or.inl ⟨rfl, rfl⟩))))))).2
    tables := fun s hs h => hI4.tables s hs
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
    hpid ⟨post1, by rw [hJt]; exact hplace⟩ ⟨post2, by rw [hJt]; exact hpplace⟩ a4 hpreJ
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
  set cS : CallSite := ⟨callees[j], nfp, entry, one, sfp, joinCell, args, rets, none, false⟩ with hcS
  have hatR' : CodeAt (blockOps X.pf.fn.body 0) (pos + args.length + 6)
      (callRets cS.nfp cS.args.length cS.rets) := by
    rw [show pos + args.length + 6 = pos + (args.length + 5) + 1 by omega]; exact hatR
  have hnxJ : aJ.next = X.nxtOf X.bufs.length (nc + 1) := by
    rw [hpost.next, hJcur, nxtOf_succ hkB, nxtOf_all, hJt]
    have := block_le_total (fs := X.W.fsB) (lp := X.W.core.loop) (Memory.Tree.node callees[j] σ' bufs' kids')
    unfold kidsB
    omega
  obtain ⟨aR, hsR, hgR, hIR⟩ := hX.call_post (c := cS) hI4 hcur5 he hpfx1 hatR'
    (fun i hi => by
      have := noHints_at hnh (i := args.length + 5 + i) (by simp only [hcS] at hi; omega)
      rwa [show pos + 1 + (args.length + 5 + i) = pos + args.length + 6 + i by omega] at this)
    hsegR hpost.grows hnfp5 hnfpM
    (fun i hi => ⟨by have := Ok.rets_read hX hatR' hsegR hkf hkle hi; omega, by
        have := hpost.rets fn (by rw [hJn]; exact hfind) es' vs' (by rw [hJt]; exact hw') i
          (by simp only [hcS] at hi; omega)
        rwa [hpl] at this⟩)
    (fun s' => by rw [hcl1, kps_headD hkk, ← hJt]; exact hpost.cur s')
    (fun x' b hx hxb hb => by rw [hcl1, kss_headD hkk, ← hJt] at hx; exact hpost.written x' b hx hxb hb)
    hnxJ (by omega) (by
      intro v hv cc hcc
      rcases List.mem_append.mp hv with hv | hv
      · exact Or.inl (hg4 _ (hm3.S cc (cellsIn_mem hcin hv hcc)))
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
  have hnbX : nb + (pbS X.cx X.σ (.dispatch h callees nfp joinCell x entry one sfp first args rets)
      (as.map Stmt.atom ++ Stmt.dispatch xv callees as1 rs :: csk') pos).length = X.bufs.length := by
    rw [hpb, hbl]; exact hnbF
  refine ⟨os.length + 1 + (1 + (nJ + cS.rets.length)),
    X.pc0 + (pos + stmtSize (.dispatch h callees nfp joinCell x entry one sfp first args rets)), X.fp, aR,
    ?_, fun x' hx => hgR _ (hpost.grows _ (hg4 _ (hg3 _ (hg2 _ hx)))),
    Or.inl ⟨rfl, rfl, hopsT, ⟨[], by rw [hopsC]; rfl⟩, en1 ++ [e], nc + 1,
      ⟨?_, by rw [calls_snoc_call he, List.length_append, hcl1]; rfl, fun _ => hres', ?_⟩, hpk,
      by simp only [hopsC, hks1]; exact hnext⟩⟩
  · rw [show X.pc0 + (pos + 1 + os.length) = X.pc0 + (pos + (args.length + 5)) by omega] at hs4
    have := hs4.trans (TJ.trans (TSJ.trans hsR))
    rwa [show pos + args.length + 6 + cS.rets.length =
      pos + stmtSize (.dispatch h callees nfp joinCell x entry one sfp first args rets) by
        simp [stmtSize, hcS]; omega] at this
  · rw [hnbX]; rw [hnbF] at hIR; exact hIR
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
