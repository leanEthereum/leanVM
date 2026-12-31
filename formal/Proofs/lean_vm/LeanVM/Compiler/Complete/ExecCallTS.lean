/-
  LeanVM.Compiler.Complete.ExecCallTS

  A call runs tracked (`ts_call`).
-/

module

public import LeanVM.Compiler.Complete.ExecCallRun
public import LeanVM.Compiler.Complete.LoopRes
public import LeanVM.Compiler.Complete.ExecFn

/-!
# A call, tracked

The call event's place among the path's calls (`Env.not_last`: a loop helper's callees but its closing call are no
last callee), the check's state after a callee's stored frame (`storesSt_gives`) and the callee's entry cells written
by the stores (`Ok.stored_entry`), which a fused `match` shares, and the call: its two `SET`s, its callee's frame
stored (`Ok.stores_run`), the jump, the callee's run (its `InstTracked` from the instance's environment) and the
returned words read back (`Ok.call_post`); an untaken loop-counted call reserves its phantom and falls through.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

theorem calls_snoc_call {l : List Ev} {e : Ev} {cl : Call} (he : e.call? = some cl) :
    calls (l ++ [e]) = calls l ++ [cl] := by
  simp [calls, List.filterMap_append, he]

namespace IW

variable {X : IW} {ck : List (Opcode → ℕ)}

/-- **A loop helper's callee but its closing call is no last callee.** -/
theorem Env.not_last (hX : X.Ok) (hE : X.Env ck) {en1 : List Ev} {e : Ev} {cl : Call}
    (he : e.call? = some cl) (hpfx : en1 ++ [e] <+: X.es) (hf : cl.f ≠ X.f)
    (hl : X.W.core.loop X.f = true) : (calls en1).length + 1 < X.kids.length := by
  have hc := hE.chk
  obtain ⟨htf, -, -, -⟩ := fnOf_spec hE.fnOf
  obtain ⟨en0, e0, cl0, hes, he0, hf0⟩ := loop_last_self hc htf hl hX.walk
  rw [(kidsValid_getW hE.kidsValid).1]
  obtain ⟨r, hr⟩ := hpfx
  rcases List.eq_nil_or_concat r with rfl | ⟨r', x, rfl⟩
  · rw [List.append_nil, hes] at hr
    obtain ⟨-, hx⟩ := List.append_inj' hr rfl
    simp only [List.cons.injEq, and_true] at hx
    subst hx
    rw [he] at he0; cases he0; exact absurd hf0 hf
  · have hr2 := hr.trans hes
    rw [List.concat_eq_append, ← List.append_assoc] at hr2
    obtain ⟨-, hx⟩ := List.append_inj' hr2 rfl
    simp only [List.cons.injEq, and_true] at hx
    subst hx
    rw [← hr, List.concat_eq_append]
    simp only [calls, List.filterMap_append, List.length_append]
    have h1 : [e].filterMap Ev.call? = [cl] := by simp [he]
    have h2 : [x].filterMap Ev.call? = [cl0] := by simp [he0]
    rw [h1, h2]
    simp

end IW


theorem weave_mem_take (id : List ℕ) (σ : Val) (ps : List V) :
    ∀ (l pre : List Ev) (kss : List (List Step)) (s : Step), s ∈ weave id σ ps l pre kss →
      s.id = id ∨ ∃ i < (calls l).length, ∃ ks, kss[i]? = some ks ∧ s ∈ ks
  | [], _, _, s, h => by simp [weave] at h
  | e :: l, pre, kss, s, h => by
      simp only [weave] at h
      split at h
      · next c hc =>
        have hcl : (calls (e :: l)).length = (calls l).length + 1 := by simp [calls, hc]
        rw [List.mem_append, List.mem_cons] at h
        rcases h with h | rfl | h
        · cases kss with
          | nil => simp at h
          | cons k ks => exact Or.inr ⟨0, by omega, k, rfl, h⟩
        · exact Or.inl rfl
        · rcases weave_mem_take id σ ps l (pre ++ [e]) kss.tail s h with h | ⟨i, hi, ks, hks, hs⟩
          · exact Or.inl h
          · cases kss with
            | nil => simp at hks
            | cons k kt => exact Or.inr ⟨i + 1, by omega, ks, by simpa using hks, hs⟩
      · next hc =>
        have hcl : (calls (e :: l)).length = (calls l).length := by simp [calls, hc]
        rw [List.mem_cons] at h
        rcases h with rfl | h
        · exact Or.inl rfl
        · rcases weave_mem_take id σ ps l (pre ++ [e]) kss s h with h | ⟨i, hi, ks, hks, hs⟩
          · exact Or.inl h
          · exact Or.inr ⟨i, by omega, ks, hks, hs⟩

theorem stepsKids_getElem_id (P : Core.Program) (id : List ℕ) :
    ∀ (c : ℕ) (ks : List Tree) (i : ℕ) (l : List Step), (Tree.stepsKids P id c ks)[i]? = some l →
      ∀ s ∈ l, id ++ [c + i] <+: s.id
  | _, [], i, l, h, _, _ => by simp [Tree.stepsKids] at h
  | c, k :: ks, 0, l, h, s, hs => by
      simp only [Tree.stepsKids, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simpa using steps_id P k (id ++ [c]) s hs
  | c, k :: ks, i + 1, l, h, s, hs => by
      simp only [Tree.stepsKids, List.getElem?_cons_succ] at h
      have := stepsKids_getElem_id P id (c + 1) ks i l h s hs
      rwa [show c + 1 + i = c + (i + 1) by omega] at this

namespace IW

variable {X : IW} {ck : List (Opcode → ℕ)}

theorem ksOf_cons {nc kfp : ℕ} {ckj : Opcode → ℕ} {ks' : List Kid}
    (h : X.ksOf ck nc = (kfp, ckj) :: ks') : X.I.kidFps[nc]? = some kfp ∧ X.ksOf ck (nc + 1) = ks' := by
  unfold ksOf at h ⊢
  refine ⟨?_, by simpa using congrArg List.tail h⟩
  have h1 : (X.I.kidFps.zip ck)[nc]? = some (kfp, ckj) := by
    have := congrArg (·[0]?) h
    simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at this
    exact this
  rw [List.getElem?_zip_eq_some] at h1
  exact h1.1

/-- No step before a callee's place is its subtree's. -/
theorem Ok.kid_preId (hX : X.Ok) (en : List Ev) :
    ∀ s ∈ X.pre ++ X.stepsOf en, ¬ X.id ++ [(calls en).length] <+: s.id := by
  intro s hs hpre
  rcases List.mem_append.mp hs with hs | hs
  · exact hX.preId s hs ((List.prefix_append _ _).trans hpre)
  · rcases weave_mem_take _ _ _ en [] _ s hs with hid | ⟨i, hi, l, hl, hsl⟩
    · have := hpre.length_le
      rw [hid] at this; simp at this
    · have h2 := stepsKids_getElem_id X.W.core X.id 0 X.kids i l hl s hsl
      rw [Nat.zero_add] at h2
      have h3 := List.prefix_of_prefix_length_le h2 hpre (by simp)
      have h4 := (List.prefix_append_right_inj X.id).mp h3
      have h5 : [i] = [(calls en).length] := h4.eq_of_length (by simp)
      simp only [List.cons.injEq, and_true] at h5
      omega

/-- **A function's entry is within the program.** -/
theorem Env.ent_lt (hX : X.Ok) (hE : X.Env ck) {tf : TracedFn} (htf : tf ∈ X.W.p) :
    X.W.ent tf.core.id < X.C.ops.size := by
  obtain ⟨a, hp, hCtx⟩ := hE.comp
  have hW := hE.chk
  have hWc := hW.compiled
  obtain ⟨pf, -, hpa⟩ := fnOf_of_mem hWc htf
  obtain ⟨l, hl, -⟩ := ((hE.hB a X.W hp hW).2 X.streams X.C hCtx).2 tf htf pf hpa
  obtain ⟨hload, -⟩ := code_table hp hWc hpa hl.ops
  have hf := (hload X.L).fits
  have e : (World.cplSite (World.withL X.W X.L) tf.core.id).pc0 = X.W.ent tf.core.id := rfl
  rw [e] at hf
  rw [hX.opsSize]
  show X.W.ent tf.core.id < 2 ^ X.W.prog.logSize
  have hp1 : 2 ^ X.W.prog.logSize - 1 < 2 ^ X.W.prog.logSize := Nat.sub_lt (Nat.two_pow_pos _) one_pos
  omega

theorem calls_getElem_of_prefix {en : List Ev} {e : Ev} {cl : Call} (he : e.call? = some cl)
    (hpfx : en ++ [e] <+: X.es) : (calls X.es)[(calls en).length]? = some cl := by
  obtain ⟨r, hr⟩ := hpfx
  rw [← hr]
  simp [calls, List.filterMap_append, he]

theorem kidsB_kids {i : ℕ} {k : Tree} (hk : X.kidsB[i]? = some k) : X.kids[i]? = some k := by
  unfold kidsB at hk
  split at hk
  · rw [List.getElem?_dropLast] at hk
    split at hk
    · exact hk
    · cases hk
  · exact hk

theorem nxtOf_all (nc : ℕ) : X.nxtOf X.bufs.length nc =
    X.I.cur + X.bufs.sum + ((X.kidsB.take nc).map (Tree.total X.W.fsB)).sum := by
  simp [nxtOf]

/-- **The reservation of a call's callee frame** (C), at the instance's next call. -/
theorem Ok.call_res (hX : X.Ok) (hE : X.Env ck) {en : List Ev} {e : Ev} {cl : Call}
    (he : e.call? = some cl) (hpfx : en ++ [e] <+: X.es) {c : CallSite}
    (hcs : c ∈ callSites X.pf.fn.body) (hcf : c.callee = cl.f) (hcl : c.args.length = cl.args.length)
    (htk : cl.taken = true ∨ c.loop.isSome = true) {k : Tree}
    (hk : X.kidsB[(calls en).length]? = some k)
    (hnfp : X.M (X.fp + c.nfp) = ofK (g ^ X.nxtOf X.bufs.length (calls en).length))
    (hargs : ∀ i (hi : i < cl.args.length) (hi' : i < c.args.length),
      X.M (X.fp + c.args[i]) = X.σ cl.args[i]) :
    ResVal X.M X.U X.fp (X.nxtOf X.bufs.length (calls en).length) (k.block X.W.fsB X.W.core.loop)
      (X.xh (callRes c)) := by
  have hW := hE.chk
  obtain ⟨rd0, hH⟩ := hE.honest
  obtain ⟨htf, hname, hpa, -⟩ := fnOf_spec hE.fnOf
  have hcj := calls_getElem_of_prefix he hpfx
  have hkk := kidsB_kids hk
  have hkp := kidPos_get (fs := X.W.fsB) (lp := X.W.core.loop) (p := (X.I.fp, X.I.cur)) (f := X.f)
    (bufs := X.bufs) (by unfold kidsB at hk; exact hk)
  have hlr := loopRes_of_checked hW hH hE.covers hE.log28 hE.inst hX.node htf hname hpa hX.walk hcj hkk hkp hcs hcf
    hcl hargs
  rw [nxtOf_all] at hnfp ⊢
  exact (hE.hC X.W hW X.hdr rd0 X.T hE.main hH X.L hE.covers hE.log28 X.I hE.inst X.f X.σ X.bufs X.kids hX.node X.tf htf
    hname X.pf hpa X.es X.vs hX.walk).2 (calls en).length cl k _ hcj hkk hkp |>.1 c hcs hcf hcl htk
    (by unfold kidsB at hnfp; exact hnfp) hargs hlr

end IW

theorem cellsIn_mem {cx : MCx} {st : MSt} {vs : List V} (h : cellsIn cx st vs = true) {v : V} (hv : v ∈ vs)
    {cc : Cell} (hc : vcell cx.locs v = some cc) : st.has cc = true := by
  have := List.all_eq_true.mp h v hv
  simpa [hc] using this

theorem storeArgs_spec {st0 st4 : MSt} {nfp : Cell} {args : List Cell}
    (h : storeArgs st0 nfp args = some st4) :
    (∀ x, st4.has x = st0.has x) ∧ st4.res = st0.res ∧ st4.cur = st0.cur ∧
      ∀ i < args.length, st4.hasH nfp (argBase + i) = true := by
  obtain ⟨-, rfl⟩ := need_some h
  exact ⟨fun x => by unfold MSt.has; rw [MSt.addHRun_S], (qeq_addHRun _ _ _ _).2.2, (sameQ_addHRun _ _ _ _).2.1,
    fun i hi => MSt.hasH_addHRun.mpr (Or.inl ⟨rfl, by omega, by omega⟩)⟩

/-- **The check's state after a callee's stored frame** (`storesSt`): it keeps the cells written and the atom, the
frame is reserved, the frame pointer's cell is written, and so are, through it, the slots of the header, of the
callee's own frame pointer and of the arguments. -/
theorem storesSt_gives {cx : MCx} {st st' : MSt} {hs : List LHint} {res : LHint} {nfp back : Cell}
    {args : List Cell} (hr : opHint res = false) (h : storesSt cx st hs res nfp back args = some st') :
    SKeeps st st' ∧ st'.has nfp = true ∧ st'.res = true ∧ st'.cur = st.cur ∧ st'.hasH nfp 0 = true ∧
      st'.hasH nfp 1 = true ∧ st'.hasH nfp selfFp = true ∧
      ∀ i < args.length, st'.hasH nfp (argBase + i) = true := by
  obtain ⟨moved, st1, st2, st3, -, h1, h2, h3, hn3, -, -, rfl⟩ := storesSt_spec h
  obtain ⟨hS3, hR3, hC3, hH3⟩ := storeArgs_spec h3
  have hres2 : st2.res = true := by
    cases res with
    | allocLoopFrames ptr f count tail =>
        cases count <;> simp only [lhintIn] at h2
        · cases h2; rfl
        · obtain ⟨-, rfl⟩ := need_some h2; rfl
    | allocFrame => cases h2; rfl
    | allocFrameSel => obtain ⟨-, rfl⟩ := need_some h2; rfl
    | _ => cases hr
  refine ⟨fun c hc => ?_, hn3, hR3.trans hres2, ?_, MSt.hasH_addH.mpr (Or.inl ⟨rfl, rfl⟩),
    MSt.hasH_addH.mpr (Or.inr (MSt.hasH_addH.mpr (Or.inl ⟨rfl, rfl⟩))),
    MSt.hasH_addH.mpr (Or.inr (MSt.hasH_addH.mpr (Or.inr (MSt.hasH_addH.mpr (Or.inl ⟨rfl, rfl⟩))))),
    fun i hi => MSt.hasH_addH.mpr (Or.inr (MSt.hasH_addH.mpr (Or.inr (MSt.hasH_addH.mpr (Or.inr (hH3 i hi))))))⟩
  · show st3.has c = true
    rw [hS3]
    exact sKeeps_lhintIn h2 c (sKeeps_fire (IW.fireH_spec h1).2.1 c hc)
  · show st3.cur = st.cur
    rw [hC3, IW.cur_lhintIn h2]
    exact (IW.fireH_cur h1).1

theorem readRets_res (nfp n : ℕ) : ∀ (l : List (Cell × ℕ)) (st : MSt),
    (l.foldl (fun st q => (st.add q.1).addH nfp (argBase + n + q.2)) st).res = st.res
  | [], _ => rfl
  | q :: l, st => by rw [List.foldl_cons, readRets_res nfp n l]; rfl

namespace IW

variable {X : IW} {ck : List (Opcode → ℕ)}

theorem PathK.stmt {en : List Ev} {as : List Atom} {s : Stmt} {rest : List Stmt} {K : List Ev} {E : List Ev}
    (h : X.PathK en (as.map Stmt.atom ++ s :: rest) K) (hs : walk1 X.σ s = .fall E) :
    en ++ as.map .atom ++ E <+: X.es ∧ X.PathK (en ++ as.map .atom ++ E) rest K := by
  have h' := h.atoms
  unfold PathK at h' ⊢
  rw [walk_cons, hs] at h'
  cases hw : walk X.σ rest with
  | fall E' =>
      rw [hw] at h'
      simp only [Out.seq, Out.pre] at h'
      exact ⟨⟨E' ++ K, by rw [← h']; simp⟩, by rw [← h']; simp⟩
  | ret E' vs =>
      rw [hw] at h'
      simp only [Out.seq, Out.pre] at h'
      exact ⟨⟨E', by rw [← h'.1]; simp⟩, by rw [← h'.1]; simp, h'.2⟩
  | stuck => rw [hw] at h'; simp [Out.seq, Out.pre] at h'

/-- **A `DEREF` through a callee frame's pointer cell**, among instructions of the code that hold: its
source cell's word is the callee frame's cell's, within the memory. -/
theorem Ok.deref_kid (hX : X.Ok) {pos : ℕ} {ops : List LOp} (hat : CodeAt (blockOps X.pf.fn.body 0) pos ops)
    (hseg : SegHolds X.Γ (addressOfIndex X.fp) ops) {nfp kfp : ℕ}
    (hkf : X.L.read (addressOfIndex X.fp * addressOfIndex nfp) = some (ofK (addressOfIndex kfp)))
    (hk : kfp ≤ maxCells) {off src : ℕ} (ho : LOp.deref nfp off src ∈ ops) :
    src < maxCells ∧ kfp + off < X.U ∧ ∃ v3, X.L.read (addressOfIndex X.fp * addressOfIndex src) = some v3 ∧
      X.L.read (g ^ (kfp + off)) = some v3 := by
  obtain ⟨j, hat1⟩ := codeAt_mem hat ho
  obtain ⟨op, -, hof, hsm⟩ := hX.op hat1
  cases hof
  simp only [OpSmall] at hsm
  obtain ⟨p, v3, hp, -, hv3, hr⟩ : Holds X.L (addressOfIndex X.fp) (.deref nfp off src) := hseg _ ho
  rw [hkf] at hp
  obtain rfl := (Option.some.inj hp).symm
  simp only [limb_ofK] at hr
  rw [show addressOfIndex kfp * addressOfIndex off = g ^ (kfp + off) by
    simp only [addressOfIndex, pow_add]] at hr
  have hm : maxCells ≤ 2 ^ 30 := maxCells_eq.le
  exact ⟨hsm.2.2, (hX.read (by omega) hr).1, v3, hv3, hr⟩

theorem kss_headD {nc : ℕ} {k : Tree} (hk : X.kids[nc]? = some k) :
    (X.kss.drop nc).headD [] = k.steps X.W.core (X.id ++ [nc]) := by
  unfold kss
  rw [stepsKids_get _ _ 0 _ _ k hk]
  simp

theorem kps_headD {nc : ℕ} {k : Tree} (hk : X.kids[nc]? = some k) :
    (X.kps.drop nc).headD [] = k.pops X.W.core X.rd := by
  unfold kps
  rw [popsKids_get _ _ _ _ k hk]
  rfl

theorem kidsB_get {i : ℕ} {k : Tree} (hk : X.kids[i]? = some k)
    (hl : X.W.core.loop X.f = true → i + 1 < X.kids.length) : X.kidsB[i]? = some k := by
  unfold kidsB
  split
  · next h =>
    rw [List.getElem?_dropLast]
    have := hl h
    simp only [show i < X.kids.length - 1 by omega, ↓reduceIte]
    exact hk
  · exact hk

end IW

namespace IW

variable {X : IW} {ck : List (Opcode → ℕ)}

/-- **A callee's frame is written once stored**: a track that holds the check's state after `storesSt` has, at the
frame whose pointer is in `nfp`, the cells a function of `args.length` parameters finds written at its entry
(`entryS`): its header, its own frame pointer and its arguments. -/
theorem Ok.stored_entry (hX : X.Ok) {p kfp : ℕ} {hs : List LHint} {res : LHint} {nfp back : Cell}
    {args : List Cell} {st st' : MSt} {a : Track} (hr : opHint res = false)
    (hst : storesSt X.cx st hs res nfp back args = some st')
    (hat : CodeAt (blockOps X.pf.fn.body 0) p (callStores nfp back args))
    (hseg : SegHolds X.Γ (addressOfIndex X.fp) (callStores nfp back args))
    (hkf : X.L.read (addressOfIndex X.fp * addressOfIndex nfp) = some (ofK (addressOfIndex kfp)))
    (hk : kfp ≤ maxCells) (hM : X.M (X.fp + nfp) = ofK (g ^ kfp)) (hm : MInv X.M X.fp st' a) {tf : TracedFn}
    (hpl : tf.core.params.length = args.length) : ∀ c, (entryS tf).has c = true → a.W (kfp + c) := by
  obtain ⟨-, -, -, -, hH0, hH1, hHs, hHa⟩ := storesSt_gives hr hst
  have hW : ∀ off src, LOp.deref nfp off src ∈ callStores nfp back args → st'.hasH nfp off = true →
      a.W (kfp + off) := fun off src hmem hH =>
    hm.H nfp off hH (kfp + off) (by rw [hM]; simp [pow_add])
      (lt_of_lt_of_le (hX.deref_kid hat hseg hkf hk hmem).2.1 hX.U28)
  intro c hc
  refine entryS_of (P := fun c => a.W (kfp + c)) ?_ ?_ ?_ (fun i hi => ?_) hc
  · exact hW 0 back (by simp [callStores]) hH0
  · exact hW 1 selfFp (by simp [callStores]) hH1
  · exact hW selfFp nfp (by simp [callStores]) hHs
  · have hi' : i < args.length := hpl ▸ hi
    exact hW (argBase + i) args[i] (List.mem_append_left _ (List.mem_map.mpr
      ⟨(args[i], i), List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi'), rfl⟩)) (hHa i hi')

/-- A callee's returned words, read back through its frame pointer's cell, within the memory. -/
theorem Ok.rets_read (hX : X.Ok) {pos' : ℕ} {nfp : Cell} {n : ℕ} {rets : List Cell}
    (hat : CodeAt (blockOps X.pf.fn.body 0) pos' (callRets nfp n rets))
    (hseg : SegHolds X.Γ (addressOfIndex X.fp) (callRets nfp n rets)) {kfp : ℕ}
    (hkf : X.L.read (addressOfIndex X.fp * addressOfIndex nfp) = some (ofK (addressOfIndex kfp)))
    (hk : kfp ≤ maxCells) {i : ℕ} (hi : i < rets.length) : kfp + (argBase + n + i) < X.U :=
  (hX.deref_kid hat hseg hkf hk (off := argBase + n + i) (src := rets[i])
    (List.mem_map.mpr ⟨(rets[i], i), List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi), rfl⟩)).2.1

theorem nxtOf_succ {nb nc : ℕ} {k : Tree} (hk : X.kidsB[nc]? = some k) :
    X.nxtOf nb (nc + 1) = X.nxtOf nb nc + k.total X.W.fsB := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  simp only [nxtOf, List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
  omega

theorem getLast?_of_getElem? {α : Type} {l : List α} {n : ℕ} {x : α} (h : l[n]? = some x)
    (hn : n + 1 = l.length) : l.getLast? = some x := by
  rw [List.getLast?_eq_getElem?, show l.length - 1 = n by omega, h]

/-- **A call, tracked.** -/
theorem ts_call (hX : X.Ok) (hE : X.Env ck) (hH : HeadTrackedStmt) (hEn : EnterStmt) {kret khalt : Prop}
    {h : List LHint} {c : CallSite} (hcs : c ∈ callSites X.pf.fn.body)
    (hct : X.CallTab (some c.oc) c.callee) : X.TS ck X.Fin kret khalt (.call h c) := by
  intro pos exit cs csk csk' st st' next kj en nb nc a K Fpost hat hc hcpl hkb hcur hA hp hpr hlen hF1 hF2
    hex hsl _
  obtain ⟨st1, s, st2, st3, hnh1, hnh, h1, h2, hsS, h3, hoc, rfl⟩ := call_parse hc
  have hr := callRes_opHint c
  obtain ⟨hK3, hnfp3, hres3, hcur3, -⟩ := storesSt_gives hr h3
  obtain ⟨hop, -, -⟩ := fireH_spec h2
  -- the instructions
  have hat' : CodeAt (blockOps X.pf.fn.body 0) pos
      (callPre pos c ++ (LOp.jump c.oc c.entry c.nfp :: callRets c.nfp c.args.length c.rets)) := by
    simpa [stmtOps] using hat
  obtain ⟨hatP, hatJR⟩ := codeAt_append.mp hat'
  obtain ⟨hatJ, hatR⟩ := codeAt_cons.mp hatJR
  rw [callPre_length] at hatJ hatR
  obtain ⟨hatS, hatT⟩ : CodeAt (blockOps X.pf.fn.body 0) pos
      [LOp.set c.entry (.entry c.callee), LOp.set c.back (.local (pos + c.args.length + 6))] ∧
      CodeAt (blockOps X.pf.fn.body 0) (pos + 2) (callStores c.nfp c.back c.args) := codeAt_append.mp hatP
  obtain ⟨hpos, -⟩ := hX.code (codeAt_cons.mp hatS).1
  obtain ⟨hposJ, -⟩ := hX.code hatJ
  obtain ⟨opJ, -, hofJ, hsmJ⟩ := hX.op hatJ
  cases hofJ
  simp only [OpSmall] at hsmJ
  -- the head
  have hpb : pbS X.cx X.σ (.call h c) csk pos =
      IW.bufsOf (hintsAt X.cx pos) ++ IW.bufsOf (hintsAt X.cx (pos + 2)) := rfl
  have hpairs : X.PairsAt pos nb := by rw [hpb, List.append_assoc] at hpr; exact hpr.take
  have hpairs1 : X.PairsAt (pos + 2) (nb + (IW.bufsOf (hintsAt X.cx pos)).length) := by
    rw [hpb, List.append_assoc] at hpr; exact hpr.drop.take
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
  have hsplit0 : ∀ s' : Stmt, (∀ a, s' ≠ .atom a) → ctrlSplit (s' :: csk') = some (s', csk') := by
    intro s' hs'
    cases s' with
    | atom a => exact absurd rfl (hs' a)
    | _ => rfl
  have hsna : ∀ a, s ≠ .atom a := by
    rintro a rfl
    rcases hsS with ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> cases h
  have hcsk : ctrlSplit (as.map Stmt.atom ++ s :: csk') = some (s, csk') := by
    rw [ctrlSplit_atoms]; exact hsplit0 s hsna
  have hcs' : ctrlSplit (as0.map Stmt.atom ++ (as.map Stmt.atom ++ s :: csk')) = some (s, csk') := by
    rw [ctrlSplit_atoms]; exact hcsk
  have hopsT : (opsS X.σ (.call h c) (as.map Stmt.atom ++ s :: csk')).2.2 = true := by
    simp [opsS, hcsk]
  have hopsC : (opsS X.σ (.call h c) (as0.map Stmt.atom ++ (as.map Stmt.atom ++ s :: csk'))).2.1 = csk' := by
    simp [opsS, hcs']
  -- the state after the call: every `HeapBuf` hint fired
  have hres' : (readRets st3 c.nfp c.args.length c.rets).res = true := by
    unfold readRets
    rw [readRets_res]
    exact hres3
  have hFp : Fpost = [] := hF1 hopsT hres'
  have hnbF : nb1 + (IW.bufsOf (hintsAt X.cx (pos + 2))).length = X.bufs.length := by
    rw [hFp, hpb, List.length_append] at hlen
    simp only [List.length_nil] at hlen
    omega
  -- the call event
  obtain ⟨en1, e, cl, he, hpfx1, hpk1, hI3, hcl1, hcf, hclen, htk, hargC, hnames, hretC, hrlen, hun, hunr⟩ :
      ∃ en1 e cl, e.call? = some cl ∧ en1 ++ [e] <+: X.es ∧ X.PathK (en1 ++ [e]) csk' K ∧
        X.WInv en1 nb1 (X.nxtOf nb1 nc) st2 a2 ∧ (calls en1).length = nc ∧ cl.f = c.callee ∧
        cl.args.length = c.args.length ∧ (callTaken X.σ s ↔ cl.taken = true) ∧
        (∀ v ∈ cl.args, ∀ cc, vcell X.pf.locs v = some cc → st2.has cc = true) ∧
        e.names = cl.args ++ cl.rets ∧
        (∀ v ∈ cl.rets, ∀ cc, vcell X.pf.locs v = some cc → cc ∈ c.rets) ∧
        cl.rets.length = c.rets.length ∧ (cl.taken = false → c.loop.isSome = true) ∧
        (cl.taken = false → cl.rets = []) := by
    rcases hsS with ⟨f, args, rets, rfl, rfl, hcin, hal, hrl, hz⟩ |
      ⟨cv, f, args, rfl, rfl, hcin, hal, hcr, hlp⟩
    · obtain ⟨hpf, hpk⟩ := PathK.stmt (E := [.call c.callee args rets]) hp (by rw [walk1])
      refine ⟨en ++ as.map .atom, .call c.callee args rets, ⟨c.callee, args, rets, true⟩, rfl, hpf, hpk, hI2,
        by rw [calls_atomsEv]; exact hA.calls, rfl, hal, by simp [callTaken],
        fun v hv cc hcc => cellsIn_mem hcin hv hcc, rfl, ?_, hrl, (fun h => by simp at h), (fun h => by simp at h)⟩
      intro v hv cc hcc
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hv
      have hi1 : i < rets.length := (List.getElem?_eq_some_iff.mp hi).1
      have hi' : i < c.rets.length := by rw [← hrl]; exact hi1
      have hmz : (v, c.rets[i]) ∈ rets.zip c.rets :=
        List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨hi, List.getElem?_eq_getElem hi'⟩⟩
      have := List.all_eq_true.mp hz _ hmz
      simp only [isCell] at this
      rw [show X.cx.locs = X.pf.locs from rfl, hcc] at this
      simp only [beq_iff_eq, Option.some.injEq] at this
      rw [this]
      exact List.getElem_mem _
    · have hpfK : ∀ E, en ++ as.map .atom ++ ([.inK cv] ++ E) = (en ++ as.map .atom ++ [.inK cv]) ++ E :=
        fun E => by simp
      have hen1 : (calls (en ++ as.map .atom ++ [.inK cv])).length = nc := by
        rw [calls_inK, calls_atomsEv]; exact hA.calls
      by_cases hz : X.σ cv = 0
      · obtain ⟨hpf, hpk⟩ := PathK.stmt (E := [.inK cv, .skip c.callee args]) hp (by rw [walk1]; simp [hz])
        rw [show [Ev.inK cv, .skip c.callee args] = [.inK cv] ++ [.skip c.callee args] from rfl, hpfK] at hpf hpk
        have hI := hEn X hX _ _ _ st2 a2 (.inK cv) hI2 hcur2 ((List.prefix_append _ _).trans hpf) rfl
          (fun x h => by cases h) (by
            intro v hv cc hcc
            simp only [Ev.names, Ev.uses, List.mem_singleton] at hv
            subst hv
            exact hI2.minv.S cc (cellsIn_mem hcin (List.mem_cons_self) hcc))
        refine ⟨_, .skip c.callee args, ⟨c.callee, args, [], false⟩, rfl, hpf, hpk, hI, hen1, rfl, hal,
          by simp [callTaken, hz], fun v hv cc hcc => cellsIn_mem hcin (List.mem_cons_of_mem _ hv) hcc,
          by simp [Ev.names, Ev.uses], (fun v hv => by simp at hv), by simp [hcr], (fun _ => hlp), (fun _ => rfl)⟩
      · obtain ⟨hpf, hpk⟩ := PathK.stmt (E := [.inK cv, .call c.callee args []]) hp (by rw [walk1]; simp [hz])
        rw [show [Ev.inK cv, .call c.callee args []] = [.inK cv] ++ [.call c.callee args []] from rfl, hpfK]
          at hpf hpk
        have hI := hEn X hX _ _ _ st2 a2 (.inK cv) hI2 hcur2 ((List.prefix_append _ _).trans hpf) rfl
          (fun x h => by cases h) (by
            intro v hv cc hcc
            simp only [Ev.names, Ev.uses, List.mem_singleton] at hv
            subst hv
            exact hI2.minv.S cc (cellsIn_mem hcin (List.mem_cons_self) hcc))
        refine ⟨_, .call c.callee args [], ⟨c.callee, args, [], true⟩, rfl, hpf, hpk, hI, hen1, rfl, hal,
          by simp [callTaken, hz], fun v hv cc hcc => cellsIn_mem hcin (List.mem_cons_of_mem _ hv) hcc,
          by simp [Ev.names, Ev.uses], (fun v hv => by simp at hv), by simp [hcr], (fun h => by simp at h),
          (fun h => by simp at h)⟩
  subst hcl1
  -- the kid
  rcases hks : X.ksOf ck (calls en1).length with _ | ⟨⟨kfp, ckj⟩, ks'⟩
  · simp [cplS, hcs', hks] at hcpl
  simp only [cplS, hcs', hks] at hcpl
  obtain ⟨hkf, hseg, hjmp⟩ := hcpl
  obtain ⟨hsegS, hsegT⟩ : SegHolds X.Γ (addressOfIndex X.fp)
      [LOp.set c.entry (.entry c.callee), LOp.set c.back (.local (pos + c.args.length + 6))] ∧
      SegHolds X.Γ (addressOfIndex X.fp) (callStores c.nfp c.back c.args) := List.forall_mem_append.mp hseg
  obtain ⟨hkfp, hks1⟩ := ksOf_cons hks
  have hcj := calls_getElem_of_prefix he hpfx1
  obtain ⟨k, hkk, hkn, hkv⟩ := (kidsValid_getW hE.kidsValid).2 _ cl hcj
  have hneq : c.callee ≠ X.tf.core.id := by
    have hl := hE.loopOk
    simp only [loopB, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hl
    exact (hl.1.1 c hcs).2
  have hnl : X.W.core.loop X.f = true → (calls en1).length + 1 < X.kids.length := fun hl =>
    Env.not_last hX hE he hpfx1 (by rw [hcf]; exact hneq) hl
  have hkB : X.kidsB[(calls en1).length]? = some k := kidsB_get hkk hnl
  have hkp := kidPos_get (fs := X.W.fsB) (lp := X.W.core.loop) (p := (X.I.fp, X.I.cur)) (f := X.f)
    (bufs := X.bufs) (kids := X.kids) (by unfold kidsB at hkB; exact hkB)
  obtain ⟨J, hJ, hJt, hJfp, hJcur⟩ := insts_kid_cur (fs := X.W.fsB) (lp := X.W.core.loop) (H := X.W.hdrB) X.T _
    X.hdr X.I hE.inst _ k _ (by rw [hX.node]; exact hkk) (by rw [hX.node]; exact hkp)
  have hkfps := honest_kidFps hE.inst
  have en1' : X.I.t.name = X.f := by rw [hX.node]; rfl
  have en2' : X.I.t.bufs = X.bufs := by rw [hX.node]; rfl
  have en3' : X.I.t.kids = X.kids := by rw [hX.node]; rfl
  rw [en1', en2', en3'] at hkfps
  have hJfp' : X.I.kidFps[(calls en1).length]? = some J.fp := by
    rw [hkfps, List.getElem?_map, hkp, hJfp]
    rfl
  obtain rfl : kfp = J.fp := Option.some.inj (hkfp.symm.trans hJfp')
  have hkfpE : J.fp = X.nxtOf X.bufs.length (calls en1).length := by
    rw [hJfp, nxtOf_all]; unfold kidsB; rfl
  have hend := honest_end hJ
  have hTU : X.T.total X.W.fsB ≤ X.U := le_two_pow_logMem _
  have hU28 := hX.U28
  have hkle : J.fp ≤ maxCells := by omega
  have hJlt : J.fp < X.U := by
    have := (hX.deref_kid hatT hsegT hkf hkle (off := 0) (src := c.back) (by simp [callStores])).2.1
    omega
  -- the reservation
  have hnfpM : X.M (X.fp + c.nfp) = ofK (g ^ J.fp) := (hX.readF hsmJ.2.2 hkf).2
  have hargs : ∀ i (hi : i < cl.args.length) (hi' : i < c.args.length),
      X.M (X.fp + c.args[i]) = X.σ cl.args[i] := by
    intro i hi hi'
    obtain ⟨hsrc, -, v3, hv3, hr⟩ := hX.deref_kid hatT hsegT hkf hkle (off := argBase + i) (src := c.args[i])
      (List.mem_append_left _ (List.mem_map.mpr
        ⟨(c.args[i], i), List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi'), rfl⟩))
    have e1 : X.L.read (g ^ (J.fp + (argBase + i))) = some (X.σ cl.args[i]) :=
      (hE.frame.kid _ cl J.fp hcj hJfp').2.2.2 i hi
    rw [hr] at e1
    rw [(hX.readF hsrc hv3).2]
    exact Option.some.inj e1
  have hres0 := hX.call_res hE he hpfx1 hcs hcf.symm hclen.symm
    (by by_cases ht : cl.taken = true
        · exact Or.inl ht
        · exact Or.inr (hun (by simpa using ht))) hkB (by rw [← hkfpE]; exact hnfpM) hargs
  -- the entry's and the return address's `SET`s
  obtain ⟨b2, hsb, hgb, hnb, hcb, hmb, -⟩ := hX.seg_run_m _ _ pos hatS
    (fun o' h' => by rcases List.mem_pair.mp h' with rfl | rfl <;> rfl) hsegS
    (fun i hi => by
      obtain rfl : i = 0 := by simpa using hi
      simpa using noHints_at hnh1 (i := 0) (by omega))
    (fun o' h' x first dst e => by subst e; simp at h')
    (show [LOp.set c.entry (.entry c.callee), LOp.set c.back (.local (pos + c.args.length + 6))].foldlM
      (opIn X.cx none) st2 = some ((st2.add c.entry).add c.back) by simp [opIn]) hhint hg2 hI3.minv hI3.tables
  have hIS : X.WInv en1 nb1 (X.nxtOf nb1 (calls en1).length) ((st2.add c.entry).add c.back) b2 :=
    hI3.bump rfl rfl rfl hI3.hq hgb (hnb.trans hI3.next) hcb hmb
  -- the callee's frame stored
  have hnxP : IW.bufsOf (hintsAt X.cx (pos + 2)) ≠ [] →
      X.nxtOf nb1 (calls en1).length = X.I.cur + (X.bufs.take nb1).sum := by
    intro hne
    have hr2 : st2.res = false := by
      by_contra hr'
      exact hne ((storesSt_bq hr h3).2 (by simpa [MSt.add] using hr')).1
    exact nxtOf_nil (hA.take_nil fun r => by rw [(hres2 r).1] at hr2; cases hr2) nb1
  obtain ⟨a4, hs4, hgb4, hI4⟩ := hX.stores_run hr hatT
    (fun i hi => by
      have := noHints_at hnh (i := i) (by omega)
      rwa [show pos + 3 + i = pos + 2 + 1 + i by omega] at this)
    hsegT hIS h3 hpairs1 hnxP (by rw [nxtOf_add, hnbF]; exact hres0)
  rw [nxtOf_add, hnbF] at hI4
  have hsP : TSeg X.prog X.L X.C (c.args.length + 5) (X.pc0 + pos) X.fp a
      (X.pc0 + (pos + (c.args.length + 5))) X.fp a4 := by
    have := TSeg.trans (n := 2) (pc1 := X.pc0 + (pos + 2)) hsb hs4
    rwa [show 2 + (c.args.length + 3) = c.args.length + 5 by omega,
      show pos + 2 + (c.args.length + 3) = pos + (c.args.length + 5) by omega] at this
  have hg4 : LeanVM.Compiler.Grows a a4 := fun x hx => hgb4 _ (hgb _ (hg2 _ hx))
  have hcur6 : st3.cur = none := by rw [hcur3]; exact hcur2
  have hnb6 : (bufHints en1).length ≤ X.bufs.length := by
    rw [← hX.nbufs]
    obtain ⟨r, hr⟩ := hpfx1
    rw [← hr]; simp [bufHints, List.filterMap_append]
  have hpre' : ∀ x b, Written (X.pre ++ X.stepsOf en1) x → x = addressOfIndex b → b < X.U → a4.W b := by
    intro x b hx hxb hb
    apply hI4.written x b _ hxb hb
    rw [dsteps_all hX hcur6 (by omega)]
    exact hx
  -- the jump
  have hWoc : a4.W (X.fp + c.oc) := hI4.minv.S c.oc hoc
  have hnoJ := hX.noHint hposJ (by
    have := noHints_at hnh (i := c.args.length + 2) (by omega)
    rwa [show pos + 3 + (c.args.length + 2) = pos + (c.args.length + 5) by omega] at this) a4
  have hmax : maxCells ≤ 2 ^ 63 := maxCells_le
  have hlenK := (kidsValid_getW hE.kidsValid).1
  have hkfacts : cl.taken = true → ∃ g' σ' bufs' kids' fn es' vs', k = .node g' σ' bufs' kids' ∧
      X.W.core.find? g' = some fn ∧ g' = c.callee ∧ fn.params.length = c.args.length ∧
      walk σ' fn.body = .ret es' vs' ∧ vs'.length = c.rets.length := by
    intro ht
    have hv := hkv ht
    cases k with
    | phantom => exact hv.elim
    | node g' σ' bufs' kids' =>
      obtain ⟨fn, hf, hpar, es', vs', hw', hvs, -, -⟩ := hv
      refine ⟨g', σ', bufs', kids', fn, es', vs', rfl, hf, ?_, ?_, hw', ?_⟩
      · rw [← hcf, ← hkn]; rfl
      · have := congrArg List.length hpar; simp at this; omega
      · have := congrArg List.length hvs; simp at this; omega
  -- what the callee's run must give, then the walk's state after the call
  suffices hfin : ∃ nJ aJ, TSeg X.prog X.L X.C nJ (X.pc0 + pos) X.fp a
        (X.pc0 + (pos + c.args.length + 6)) X.fp aJ ∧ LeanVM.Compiler.Grows a aJ ∧
      LeanVM.Compiler.Grows a4 aJ ∧
      (∀ s', aJ.cur s' = ((X.pops ++ X.popsOf en1 ++ (X.kps.drop (calls en1).length).headD []).filter
        (·.1 == s')).length) ∧
      (∀ x b, Written (X.pre ++ X.stepsOf en1 ++ (X.kss.drop (calls en1).length).headD []) x →
        x = addressOfIndex b → b < X.U → aJ.W b) ∧
      (∀ i < c.rets.length, J.fp + (argBase + c.args.length + i) < maxCells ∧
        aJ.W (J.fp + (argBase + c.args.length + i))) ∧
      aJ.next = X.nxtOf X.bufs.length ((calls en1).length + 1) ∧
      (X.W.core.loop X.f = true → (calls en1).length + 1 = (calls X.es).length →
        ∀ c' ∈ (calls X.es).getLast?, c'.taken = false) ∧
      SegHolds X.Γ (addressOfIndex X.fp) (callRets c.nfp c.args.length c.rets) ∧ next csk' ks' by
    obtain ⟨nJ, aJ, hsJ, hgaJ, hgJ, hcJ, hwJ, hheap, hnx, hlast, hsegR, hnext⟩ := hfin
    obtain ⟨aR, hsR, hgR, hIR⟩ := hX.call_post hI4 hcur6 he hpfx1
      (show CodeAt (blockOps X.pf.fn.body 0) (pos + c.args.length + 6) (callRets c.nfp c.args.length c.rets) by
        rw [show pos + c.args.length + 6 = pos + (c.args.length + 5) + 1 by omega]; exact hatR)
      (fun i hi => by
        have := noHints_at hnh (i := c.args.length + 3 + i) (by omega)
        rwa [show pos + 3 + (c.args.length + 3 + i) = pos + c.args.length + 6 + i by omega] at this)
      hsegR hgJ hnfp3 hnfpM hheap hcJ hwJ hnx hnb6 (by
        intro v hv cc hcc
        rw [hnames, List.mem_append] at hv
        rcases hv with hv | hv
        · exact Or.inl (hI4.minv.S cc (hK3 cc
            (MSt.has_add.mpr (Or.inr (MSt.has_add.mpr (Or.inr (hargC v hv cc hcc)))))))
        · exact Or.inr (hretC v hv cc hcc))
    have hnbX : nb + (pbS X.cx X.σ (.call h c) (as.map Stmt.atom ++ s :: csk') pos).length = X.bufs.length := by
      rw [hpb, List.length_append]; omega
    refine ⟨nJ + c.rets.length, X.pc0 + (pos + stmtSize (.call h c)), X.fp, aR, ?_,
      fun x hx => hgR _ (hgaJ _ hx), Or.inl ⟨rfl, rfl, hopsT, ⟨[], by rw [hopsC]; rfl⟩, en1 ++ [e],
        (calls en1).length + 1, ⟨?_, by rw [calls_snoc_call he]; simp, fun _ => hres', hlast⟩, hpk1,
        by simp only [hopsC, hks1]; exact hnext⟩⟩
    · have := hsJ.trans hsR
      rwa [show pos + c.args.length + 6 + c.rets.length = pos + stmtSize (.call h c) by
        simp only [stmtSize]; omega] at this
    · rw [hnbX]; exact hIR
  have hjmp' := jumpAt_reads hjmp
  rcases jump_tracked X hX _ c.oc c.entry c.nfp hatJ _ _ hjmp'
      (fun d fv ⟨⟨ht, hd, hf, _⟩, _⟩ => by
        obtain ⟨g', σ', bufs', kids', fn, es', vs', rfl, hfind, hg, -, -, -⟩ := hkfacts (htk.mp ht)
        obtain ⟨tfg, htfg, rfl, hfn⟩ := core_find hfind
        have hentg := Env.ent_lt hX hE htfg
        rw [hfn, hg] at hentg
        exact ⟨X.W.ent c.callee, J.fp, by rw [hd, limb_ofK]; rfl, by rw [hf, limb_ofK], hentg,
          by omega⟩)
      a4 a4 hnoJ hWoc
      (hI4.minv.S c.entry (hK3 _ (MSt.has_add.mpr (Or.inr (MSt.has_add.mpr (Or.inl rfl))))))
      (hI4.minv.S c.nfp hnfp3) with
    ⟨⟨hnt, hsegR, hnext⟩, TJ⟩ |
    ⟨d, fv, pc', fp', ⟨⟨htk', hd, hf, r, hkr, hrr, hsegR, hnext⟩, -, -, vc, hvc, hvc0⟩, e1, e2, TJ⟩
  · -- not entered: a phantom
    have htF : cl.taken = false := by
      cases ht : cl.taken
      · rfl
      · exact absurd (htk.mpr ht) hnt
    obtain ⟨⟨fph, σph, rfl⟩, -⟩ := kidsValid_getP hE.kidsValid _ cl _ hcj hkk htF
    have hr0 : c.rets = [] := by
      have := hrlen; rw [hunr htF] at this; exact List.eq_nil_of_length_eq_zero this.symm
    refine ⟨c.args.length + 5 + 1, a4, hsP.trans (by
        rw [show X.pc0 + (pos + c.args.length + 6) = X.pc0 + (pos + (c.args.length + 5)) + 1 by omega]
        exact TJ), hg4, fun _ h => h, ?_, ?_, ?_, ?_, ?_, hsegR, hnext⟩
    · intro s'; rw [kps_headD hkk]; simpa [Tree.pops] using hI4.cur s'
    · intro x b hx hxb hb; rw [kss_headD hkk] at hx; simp only [Tree.steps, List.append_nil] at hx
      exact hpre' x b hx hxb hb
    · intro i hi; rw [hr0] at hi; simp at hi
    · rw [hI4.next, nxtOf_succ hkB, Memory.block_phantom]; rfl
    · intro _ hn c' hc'
      rw [getLast?_of_getElem? hcj hn, Option.mem_def, Option.some.injEq] at hc'
      rw [← hc']; exact htF
  · -- entered: the callee's run
    have ht : cl.taken = true := htk.mp htk'
    obtain ⟨g', σ', bufs', kids', fn, es', vs', rfl, hfind, hg, hpl, hw', hvl⟩ := hkfacts ht
    obtain ⟨tfg, htfg, rfl, hfn⟩ := core_find hfind
    have hentg := Env.ent_lt hX hE htfg
    rw [hfn, hg] at hentg
    have hops := hX.ops_le
    obtain ⟨hpc', hfp'⟩ := TSeg.bound TJ one_pos
    rw [hd, limb_ofK] at e1
    rw [hf, limb_ofK] at e2
    obtain rfl : pc' = X.W.ent c.callee := gpow_inj (by omega) (by omega) e1
    obtain rfl : fp' = J.fp := gpow_inj (by omega) (by omega) e2
    have hJn : J.t.name = c.callee := by rw [hJt, ← hg]; rfl
    have hWc := hE.chk.compiled
    obtain ⟨htfX, -, -, -⟩ := fnOf_spec hE.fnOf
    have hJm : J.t.name ≠ 1 := by
      rw [hJn, ← hcf]; exact no_main_call hWc htfX hX.walk cl (List.mem_of_getElem? hcj)
    have hnd := hWc.nodup
    have hpreJ : InstPre X.W X.T X.L X.C J (X.pre ++ X.stepsOf en1) (X.pops ++ X.popsOf en1) a4 := {
      next := by rw [hI4.next, hJcur, nxtOf_all]; rfl
      cur := hI4.cur
      entry := by
        intro tf htf hname
        obtain rfl : tf = tfg := eq_of_name hnd htf htfg (by rw [hname, hJn, ← hg, ← hfn])
        exact hX.stored_entry hr h3 hatT hsegT hkf hkle hnfpM hI4.minv hpl
      tables := fun s hs h => hI4.tables s hs (hct (fun c' hc' => by
        cases hc'
        rw [(hX.readF hsmJ.1 hvc).2]
        exact hvc0) s (hJn ▸ h))
      written := hpre'
      ret := fun _ => ⟨X.pc0 + (pos + c.args.length + 6), X.fp,
        by rw [show retRegs X.L (addressOfIndex J.fp) = some r from hkr.1, hrr]; rfl,
        by have := hX.next_lt hatJ; omega, hX.fp_lt⟩ }
    obtain ⟨post1, hplace⟩ := hX.kid_place he hpfx1 hkk
    obtain ⟨post2, hpplace⟩ := hX.kid_pplace he hpfx1 hkk
    obtain ⟨nJ, pcJ, fpJ, aJ, TSJ, hretJ, hpost⟩ := hE.kids _ _ J hkk hJ hJt hJfp'
      ⟨g', σ', bufs', kids', rfl⟩ (X.pre ++ X.stepsOf en1) (X.pops ++ X.popsOf en1)
      (Ok.kid_preId hX en1) ⟨post1, by rw [hJt]; exact hplace⟩ ⟨post2, by rw [hJt]; exact hpplace⟩ a4 hpreJ
    simp only [hJm, ↓reduceIte] at hretJ
    rw [show retRegs X.L (addressOfIndex J.fp) = some r from hkr.1] at hretJ
    rw [hJn] at TSJ
    obtain ⟨hpcJ, hfpJ⟩ := TSeg.bound' TSJ hentg (by omega)
    rw [hrr] at hretJ
    simp only [Option.some.injEq, Registers.mk.injEq] at hretJ
    obtain rfl : pcJ = X.pc0 + (pos + c.args.length + 6) :=
      gpow_inj (by omega) (by have := hX.next_lt hatJ; omega) hretJ.1.symm
    obtain rfl : fpJ = X.fp := gpow_inj (by omega) (by have := hX.fp_lt; omega) hretJ.2.symm
    refine ⟨c.args.length + 5 + (1 + nJ), aJ, hsP.trans (TJ.trans TSJ), fun x hx => hpost.grows _ (hg4 _ hx),
      hpost.grows, ?_, ?_, ?_, ?_, ?_, hsegR, hnext⟩
    · intro s'; rw [kps_headD hkk, ← hJt]; exact hpost.cur s'
    · intro x b hx hxb hb; rw [kss_headD hkk, ← hJt] at hx; exact hpost.written x b hx hxb hb
    · intro i hi
      refine ⟨by have := Ok.rets_read hX hatR hsegR hkf hkle hi; omega, ?_⟩
      have := hpost.rets tfg.core (by rw [hJt]; exact hfind) es' vs' (by rw [hJt]; exact hw') i (by omega)
      rwa [hpl] at this
    · rw [hpost.next, hJcur, nxtOf_succ hkB, nxtOf_all, hJt]
      have := block_le_total (fs := X.W.fsB) (lp := X.W.core.loop) (Memory.Tree.node g' σ' bufs' kids')
      unfold kidsB
      omega
    · intro hl hn
      have := hnl hl
      omega

end IW

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.IW.ts_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.IW.ts_call
