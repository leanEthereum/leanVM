/-
  LeanVM.Guest.CoreMode.Fn.pcs_queries.PqQ

  A leanPCS level at the instances of `pcs_queries`, of its loop and of `pcs_path` (`PqQ`), carried
  to every honest instance.
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_queries.PqQDefs
public import LeanVM.Guest.CoreMode.Fn.pcs_queries.PqQAll
public import LeanVM.Guest.CoreMode.Fam.TermDefs
public import LeanVM.Guest.CoreMode.Fam.Down
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Memory.GuestLoops.Data
public import LeanVM.Guest.B1.Opening.QueriesFlatC
import LeanVM.Guest.CoreMode.Fn.opening_queries.OqQ
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemWalk
import LeanVM.Guest.CoreMode.Fn.open_stacked.LqQ
import LeanVM.Guest.CoreMode.Fn.verify_bus_gkr.GlCaller
import LeanVM.Guest.CoreMode.Fam.MonoChain
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.B1.Whir.LqFrame
import LeanVM.Guest.B1.Opening.Marks
import LeanVM.Guest.B1.Opening.QueriesMain
import LeanVM.Guest.B1.Opening.WalkTie
import LeanVM.Guest.B1.Pcs.QueriesPre
import LeanVM.Guest.B1.Pcs.PathFrames
import LeanVM.Guest.EndExecW
import LeanVM.Guest.EndExecDefs
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Value.Bits

/-!
# A leanPCS level at its paths' instances

`pqQ_all` (`pqQAll_of`, as one statement): `PqQ` at every honest instance, from the level at
`pcs_queries`' instances (`PqPre`, owed by its callers) and the paths' callers (`PqCallers`),
carried down the tree in four kinds of step (`pqQ_step`).

* To `pcs_queries`, whatever its caller: its own level (`PqPre`), and its marks from its meaning at
  its own frame (`pcs_queries_sound`, `pq_marks`).
* `pcs_queries` to its loop: the call is entered, so there is a query; it passes the counter's start
  `1`, the links with the windows pointer `0` before the first record, and `n_last = n_g / g`
  (`pqQ_first`).
* The loop to itself: the tail call is entered, so there is a next query; the iteration's path left
  its record in the links (`pqIter_rec`, `walkRecs_snoc`), the other parameters pass unchanged
  (`pqQ_next`).
* The loop to `pcs_path`: the iteration's block gives `PathPre` at the dispatch's arguments
  (`pqIter_pre`, `pqQ_path`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
    LeanVM.Guest.B1
open LeanVM.Guest.B1.Pcs
open LeanVM.Guest.Value
open LeanVM.Guest.CoreMode.Own.opening_queries (walk_flatC_ret)
open LeanVM.Protocol.Verifier (gen)
open LeanPcs (Walked)

@[expose] public section

/-- **The leanPCS paths' callers**, as the registry lists them: a loop is entered by its
specialisation of `pcs_queries`, a `pcs_path` by the two loops of its window count. -/
def PqCallers : Prop := ∀ base ≤ 1, ∀ w, 1 ≤ w → w ≤ 4 →
  Res.glCallers.lookup (pqLoopName base w) = some [pqName base w] ∧
    ∀ c < 3 + 6 * w, Res.glCallers.lookup (pcsPathName c w) = some [pqLoopName 0 w, pqLoopName 1 w]

/-- **The level at a loop iteration's valuation**: `PqQ`'s clause there. -/
def PqLoopAt (rd : Reader) (w : ℕ) (σ : Val) : Prop :=
  ∃ (n cd j : ℕ) (ws : List Walked) (folds : List E),
    σ pqBound = gen ^ n ∧ σ pqNLast = gen ^ (n - 1) ∧
    PqRecs rd w (σ pqQueries) (σ pqTabs) n cd ∧ MarksInj rd (σ pqQueries) n ∧
    σ pqXi = gen ^ j ∧ j < n ∧ LoadHolds rd (σ pqLinks) recWins 0 ∧ ws.length = j ∧
    WalkRecs rd w cd (σ pqLinks) ws folds ∧ ∀ p ∈ ws, p.leafIndex < 2 ^ (qw * w + cd)

end

public section

/-! ## The names -/

/-- None of the functions is `main`. -/
theorem pq_ne_main : ∀ w, 1 ≤ w → w ≤ 4 →
    (∀ base ≤ 1, pqName base w ≠ fn_idx% «main» ∧ pqLoopName base w ≠ fn_idx% «main») ∧
      ∀ c < 3 + 6 * w, pcsPathName c w ≠ fn_idx% «main» := by
  decide +kernel

/-- A `pcs_path` is no loop: it does not call itself. -/
theorem pcsPath_notLoop : ∀ w, 1 ≤ w → w ≤ 4 → ∀ c < 3 + 6 * w,
    (Data.loopsJ (pcsPathName c w - 1)).1 = false := by
  decide +kernel

/-! ## The call sites -/

variable {p : FnId → List V → List V → Bool}

/-- **A call of a path that returns after a flat block, a conditional call and statements that call
nothing** is at a site of the block, or is the conditional call, entered where its guard is not `0`.
-/
theorem callIf_site {σ : Val} {A : List Stmt} (hA : FlatC A) (hsA : Res.sitesB p A = true) {b : V}
    {f : FnId} {args : List V} {T : List Stmt} (hT : Res.sitesB (fun _ _ _ ↦ false) T = true)
    {es : List Ev} {vs : List V} (hw : walk σ (A ++ Stmt.callIf b f args :: T) = .ret es vs)
    {c : Call} (hc : c ∈ calls es) :
    p c.f c.args c.rets = true ∨ (c.f = f ∧ c.args = args ∧ (c.taken = true → σ b ≠ 0)) := by
  obtain ⟨esA, esB, hwA, hwB, rfl⟩ := walk_flatC_ret hA hw
  rw [calls, List.filterMap_append] at hc
  rcases List.mem_append.mp hc with h | h
  · exact .inl (Res.walk_sites A hsA c (by rw [hwA]; exact h))
  right
  rw [walk, walk1] at hwB
  cases hT' : walk σ T with
  | fall _ => rw [hT'] at hwB; simp [Out.seq, Out.pre] at hwB
  | stuck => rw [hT'] at hwB; simp [Out.seq, Out.pre] at hwB
  | ret esT vs' =>
    rw [hT'] at hwB
    simp only [Out.seq, Out.pre, Out.ret.injEq] at hwB
    obtain ⟨rfl, -⟩ := hwB
    have hnil : ∀ c' ∈ calls esT, False := fun c' h' ↦
      Bool.false_ne_true (Res.walk_sites T hT c' (by rw [hT']; exact h'))
    rw [List.filterMap_append] at h
    rcases List.mem_append.mp h with h | h
    · by_cases h0 : σ b = 0
      · simp only [h0, ↓reduceIte, List.filterMap_cons, Ev.call?, List.filterMap_nil, List.mem_cons,
          List.not_mem_nil, or_false] at h
        subst h
        exact ⟨rfl, rfl, fun ht ↦ by simp at ht⟩
      · simp only [h0, ↓reduceIte, List.filterMap_cons, Ev.call?, List.filterMap_nil, List.mem_cons,
          List.not_mem_nil, or_false] at h
        subst h
        exact ⟨rfl, rfl, fun _ ↦ h0⟩
    · exact (hnil c h).elim

/-- **An iteration's block calls its leaf's function on the eq table and the query, and dispatches
to `pcs_path` on its arguments.** -/
theorem pqLoopA_calls (base w : ℕ) :
    (∀ f args rets, Stmt.call f args rets ∈ pqLoopA base w → args = [pqEqw, pqQuery]) ∧
      ∀ x fs args rets, Stmt.dispatch x fs args rets ∈ pqLoopA base w → args = pqPathArgs := by
  have key : ∀ t ∈ pqLoopA base w, (∃ a, t = .atom a) ∨
      t = .call (pqLeafName base) [pqEqw, pqQuery] [pqLeaf] ∨
      t = .dispatch pqTie (pqPathNames w) pqPathArgs [pqTied] := by
    intro t ht
    unfold pqLoopA at ht
    simp only [List.mem_append] at ht
    rcases ht with ((((h | h) | h) | h) | h) | h
    · exact .inl (allAtoms_atoms [_, _, _, _] t h)
    · exact .inl (oqSlotT_atoms _ _ _ _ t h)
    · exact .inr (.inl (List.mem_singleton.mp h))
    · exact .inl (pqRecordA_atoms _ t h)
    · exact .inr (.inr (List.mem_singleton.mp h))
    · exact .inl (pqGuardA_atoms _ t h)
  refine ⟨fun f args rets h ↦ ?_, fun x fs args rets h ↦ ?_⟩
  · rcases key _ h with ⟨a, h'⟩ | h' | h' <;> cases h'
    rfl
  · rcases key _ h with ⟨a, h'⟩ | h' | h' <;> cases h'
    rfl

/-- **The sites of an iteration's block, then a tail**: its two meet `p`. -/
theorem pqLoopA_sites (base w : ℕ) (B : List Stmt) (h2 : ∀ f r, p f [pqEqw, pqQuery] r = true)
    (h8 : ∀ f r, p f pqPathArgs r = true) (hB : Res.sitesB p B = true) :
    Res.sitesB p (pqLoopA base w ++ B) = true :=
  sitesB_flatC B (pqLoopA_flatC base w)
    (fun f a r h ↦ by rw [(pqLoopA_calls base w).1 f a r h]; exact h2 f r)
    (fun x fs a r h ↦ by
      rw [(pqLoopA_calls base w).2 x fs a r h]
      exact List.all_eq_true.mpr fun f _ ↦ h8 f r) hB

/-! ## The marks -/

/-- **A level's marks, from `pcs_queries`' meaning**: path `j` marks its query `g^j`. -/
theorem pq_marks {base folds w cd n : ℕ} {rd : Reader} {ws : List Walked}
    {leaves reached eqw queries tabs nG : E} {rets : List E}
    (hm : MeaningPcsQueries base folds w cd n rd ws [leaves, reached, eqw, queries, tabs, nG] rets)
    (hn : n < ordG) : MarksInj rd queries n ∧ MarksCover rd queries 0 n := by
  obtain ⟨-, -, -, -, slots, -, hopen, -⟩ := hm
  have hmk : ∀ k, oqMark 0 k = gen ^ k := fun k ↦ by simp [oqMark]
  have hs :
      ∀ j < n, slots.getD j 0 < n ∧ LoadHolds rd queries (qMark + slots.getD j 0) (oqMark 0 j) :=
    fun j hj ↦ ⟨(hopen j hj).1, by rw [hmk]; exact (hopen j hj).2.2.1⟩
  have hmi := oqMark_inj (odd := 0) (Nat.zero_le 1) hn
  obtain ⟨-, hcov⟩ := marks_cover (slot := fun j ↦ slots.getD j 0) hmi hs
  refine ⟨fun j hj j' hj' v h h' ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := hcov j hj
    obtain ⟨k', hk', rfl⟩ := hcov j' hj'
    rw [hmi k hk k' hk'
        ((loadHolds_unique (hs k hk).2 h).trans (loadHolds_unique h' (hs k' hk').2))]
  · obtain ⟨k, hk, rfl⟩ := hcov j hj
    exact ⟨k, hk, (hs k hk).2⟩

/-! ## The steps -/

variable {r : Ref}

/-- **At an instance of `pcs_queries`**: its level, owed by its callers, and its marks, distinct and
covering its queries, from its meaning at its own frame. -/
theorem pqQ_main (hr : r.Ok) {J : Inst} (hJ : J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
    (hpre : PqPre r J) {base w : ℕ} (hb : base ≤ 1) (hw1 : 1 ≤ w) (hw4 : w ≤ 4) {σ : Val}
    {bufs : List ℕ} {kids : List Tree} (hJt : J.t = .node (pqName base w) σ bufs kids) :
    ∃ n cd, 1 ≤ n ∧ σ pqmN = gen ^ n ∧ PqRecs r.img.read w (σ pqmQueries) (σ pqmTabs) n cd ∧
      MarksInj r.img.read (σ pqmQueries) n ∧ MarksCover r.img.read (σ pqmQueries) 0 n := by
  have hκ : r.κ ≤ 32 := le_trans (logMemorySize_le_28 (e := r.exec) hr.size) (by norm_num)
  obtain ⟨n, cd, hn1, hN, hrec⟩ := hpre _ σ bufs kids hJt base hb w hw1 hw4 rfl
  obtain ⟨hn, hcd2, hcd8, hrecs, hT⟩ := id hrec
  -- the instance's body, in the program's relation, and a frame map naming its frame
  obtain ⟨⟨fm, hfm, hpm, -⟩, -⟩ := pcsQueries_shape hb hw1 hw4
  obtain ⟨argsJ, retsJ, hvJ⟩ := hr.instValid hJ hJt
  obtain ⟨hpJ, hbKJ⟩ := Res.holds_of_valid Res.fs_pos hvJ hfm
  have hbJ : Stmt.HoldsList (coreProgram.Rel r.img.read) r.img.read σ fm.body False (· = retsJ) :=
    holdsList_mono (fun _ _ _ h ↦ Res.KidRel.rel h) fm.body id (fun _ h ↦ h) hbKJ
  obtain ⟨V, hU, -⟩ := Whir.frameMap_at hfm hpJ hbJ
  -- its meaning at its frame
  obtain ⟨e1, -⟩ := queriesFns_eq base hb w hw1 hw4
  have hpJ' :
      fm.params.map σ = [σ pqmCap, σ pqmFlags, σ pqmEqw, σ pqmQueries, σ pqmTabs, gen ^ n] := by
    rw [hpm, ← hN]; rfl
  have hm := pcs_queries_sound pcsPath_bodySound_frames leafSound (1 - base) hw1 hw4 cd n hcd2 hcd8
      (by omega) hκ r.img
    r.img.read rfl _ V hU (fun _ _ _ h ↦ h) fm σ _ _ _ _ _ retsJ (by rw [e1]; exact hfm)
        hpJ' hbJ hrecs hT
  obtain ⟨hinj, hcov⟩ := pq_marks hm (by show n < 2 ^ 64 - 1; omega)
  exact ⟨n, cd, hn1, hN, hrec, hinj, hcov⟩

/-- **`pcs_queries` to its loop**: the call is entered, so `n ≥ 1`; the first iteration is at
`xi = 1`, the links start after a record whose windows pointer is `0`, `n_last = g^(n - 1)`, and no
path is walked yet. -/
theorem pqQ_first {rd : Reader} {C : CallRel} {loop : FnId} {w : ℕ} {σI σ : Val} {rets : List E}
    (hbI : Stmt.HoldsList C rd σI (pqMainT loop) False (· = rets)) {es : List Ev} {vs : List V}
    (hw : walk σI (pqMainT loop) = .ret es vs) {c : Call} (hc : c ∈ calls es) (hct : c.taken = true)
    (hpar : pqLoopParams.map σ = c.args.map σI) {n cd : ℕ} (hN : σI pqmN = gen ^ n)
    (hrec : PqRecs rd w (σI pqmQueries) (σI pqmTabs) n cd) (hinj : MarksInj rd (σI pqmQueries) n) :
    PqLoopAt rd w σ := by
  -- the call is the function's one, entered
  rw [pqMainT] at hw hbI
  have hAt : AllAtoms pqMainA := allAtoms_atoms [_, _, _, _, _, _, _, _, _, _, _, _, _]
  rcases callIf_site (p := fun _ _ _ ↦ false) (A := pqMainA) (fun s hs ↦ Or.inl (hAt s hs))
      (sitesB_atoms hAt)
    (T := [.atom (.const (.n (pqmT + 12)) (word 0 0)), .ret [.n (pqmT + 12)]]) rfl hw hc with
    h | ⟨-, hargs, hg⟩
  · simp at h
  have hg' := hg hct
  rw [hargs] at hpar
  simp only [pqLoopParams, pqMainRest, List.map_cons, List.map_nil, List.cons.injEq,
      and_true] at hpar
  obtain ⟨p0, p1, p2, p3, p4, -, p6, -, -⟩ := hpar
  -- the body's atoms
  rw [holdsList_append] at hbI
  simp only [pqMainA, pqMainRest, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons,
      List.map_nil] at hbI
  obtain ⟨-, -, -, -, -, -, c6, l6, c7, m8, c9, s10, c11, -⟩ := hbI
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (by rw [s10, c9, word_one, hN, pow_zero]; exact e_add_eq_zero_iff.mpr rfl) hg'
    · exact h
  have hnl : σI pqmNLast = gen ^ (n - 1) := by
    rw [m8, c7, hN, show gen ^ n = gen ^ (n - 1) *
        gen by rw [← pow_succ, Nat.sub_add_cancel hn1], mul_assoc,
      mul_comm gen, oqGInv_mul_gen, mul_one]
  refine ⟨n, cd, 0, [], [], p1.trans hN,
      p4.trans hnl, by rw [p3, p6]; exact hrec, by rw [p3]; exact hinj,
    by rw [p0, c11, word_one, pow_zero], hn1, ?_, rfl, fun k hk ↦ absurd hk (Nat.not_lt_zero k),
    fun q hq ↦ absurd hq List.not_mem_nil⟩
  rw [p2]
  rw [c6, word_zero] at l6
  exact l6

/-- **The loop to itself**: the tail call is entered, so there is a next query; the iteration's path
left its record in the links, and the other parameters pass unchanged. -/
theorem pqQ_next {κ : ℕ} {L : MemoryImage κ} {rd : Reader} (hκ : κ ≤ 32) (hrd : rd = L.read)
    {F : FrameMap} (hU : UnfoldsVP coreProgram rd (coreProgram.Rel rd) F) {base w : ℕ}
    (hb : base ≤ 1) (hw1 : 1 ≤ w) (hw4 : w ≤ 4) {loop : FnId} {fl : Fn}
    (hpl : fl.params = pqLoopParams) {σI σ : Val} {rets : List E}
    (hbI : Stmt.HoldsList (coreProgram.Rel rd) rd σI (pqLoopT base w loop) False (· = rets))
    {es : List Ev} {vs : List V} (hw : walk σI (pqLoopT base w loop) = .ret es vs) {c : Call}
    (hc : c ∈ calls es) (hct : c.taken = true) (hpar : fl.params.map σ = c.args.map σI)
    (hQ : PqLoopAt rd w σI) :
    PqLoopAt rd w σ := by
  obtain ⟨n, cd, j, ws, folds, hN, hnl, hrec, hinj, hx, hjn, hfirst, hlen, hws, hin⟩ := hQ
  obtain ⟨hn, hcd2, hcd8, hrecs, hT⟩ := id hrec
  rw [pqLoopT] at hw hbI
  rw [holdsList_append, holdsList_flatC (pqLoopA_flatC _ _)] at hbI
  have hA := hbI.1
  -- the call is the tail call, entered
  have hlen9 : c.args.length = 9 := by
    have h := congrArg List.length hpar
    rw [hpl] at h
    simpa [pqLoopParams] using h.symm
  have hsA :=
      pqLoopA_sites (p := fun _ a _ ↦ a.length != 9) base w [] (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl
  rw [List.append_nil] at hsA
  rcases callIf_site (pqLoopA_flatC base w) hsA (T := [.ret []]) rfl hw hc with h | ⟨-, hargs, hg⟩
  · simp [hlen9] at h
  have hg' : σI (.n (pqW + 9 + 2)) ≠ 0 := hg hct
  -- the guard and the next arguments
  have hpI : fl.params.map σI = σI pqXi :: σI pqBound ::
      [σI pqLinks, σI pqQueries, σI pqNLast, σI pqEqw, σI pqTabs, σI pqCap, σI pqFlags] := by
    rw [hpl]; rfl
  obtain ⟨hgd, hnext⟩ := pqGuard_hc hpl hpI hA (g := pqW + 9) fun a h ↦ pqLoopA_mem_guard h
  rw [hargs, hnext] at hpar
  obtain ⟨q0, q1, qr⟩ := pqLoop_params hpl hpar
  simp only [List.cons.injEq, and_true] at qr
  obtain ⟨r2, r3, r4, -, r6, -, -⟩ := qr
  have hj1 : j + 1 < n := by
    by_contra hlt
    obtain rfl : n = j + 1 := by omega
    exact hg' (by rw [hgd, hx, hN, ← pow_succ]; exact e_add_eq_zero_iff.mpr rfl)
  -- the iteration's path and its record
  obtain ⟨W, hWlt, hWrec⟩ := pqIter_rec (i := 1 - base) pcsPath_bodySound_frames leafSound hκ hrd hU
    (fun _ _ _ h ↦ h) hw1 hw4 hcd2 hcd8 (by omega) (by omega)
        (by rw [levelBase_one_sub hb]; exact hA) hnl hrecs hT hx
    hjn hfirst hlen hws hin
  rw [← hlen] at hWrec
  refine ⟨n, cd, j + 1, ws ++ [W],
      (List.range ws.length).map (fun k ↦ folds.getD k 0) ++ [σI pqFold],
    q1.trans hN, by rw [← r4]; exact hnl, by rw [← r3, ← r6]; exact hrec, by rw [← r3]; exact hinj,
    by rw [q0, hx, pow_succ], hj1, by rw [← r2]; exact hfirst,
    by rw [List.length_append, hlen]; rfl,
    by rw [← r2]; exact walkRecs_snoc hws hWrec, fun q hq ↦ ?_⟩
  rcases List.mem_append.mp hq with h | h
  · exact hin q h
  · rw [List.mem_singleton.mp h]
    exact hWlt

/-- **The loop to `pcs_path`**: the iteration's block gives what the path starts from, at the
dispatch's arguments. -/
theorem pqQ_path {κ : ℕ} {L : MemoryImage κ} {rd : Reader} (hκ : κ ≤ 32) (hrd : rd = L.read)
    {F : FrameMap} (hU : UnfoldsVP coreProgram rd (coreProgram.Rel rd) F) {base w : ℕ}
    (hb : base ≤ 1) {loop : FnId} {σI σ : Val} {rets : List E}
    (hbI : Stmt.HoldsList (coreProgram.Rel rd) rd σI (pqLoopT base w loop) False (· = rets))
    {es : List Ev} {vs : List V} (hw : walk σI (pqLoopT base w loop) = .ret es vs) {c : Call}
    (hc : c ∈ calls es) (hpar : ppParams.map σ = c.args.map σI) (hQ : PqLoopAt rd w σI) :
    ∃ (cd j : ℕ) (ws : List Walked) (folds : List E) (q : ℕ) (row : List K) (wins fold : E),
      2 ≤ cd ∧ cd ≤ 8 ∧
        PathPre w cd rd (σ ppLeaf) (σ ppRec) (σ ppPrev) (σ ppLinks) (σ ppXi) (σ ppTabs)
            j ws folds q row wins
          fold := by
  obtain ⟨n, cd, j, ws, folds, hN, hnl, hrec, hinj, hx, hjn, hfirst, hlen, hws, hin⟩ := hQ
  obtain ⟨hn, hcd2, hcd8, hrecs, hT⟩ := id hrec
  -- the call is the dispatch
  have hlen8 : c.args.length = 8 := by
    have h := congrArg List.length hpar
    simpa [ppParams] using h.symm
  have hs :
      Res.sitesB (fun _ a _ ↦ a.length != 8 || a == pqPathArgs) (pqLoopT base w loop) = true := by
    rw [pqLoopT]
    exact pqLoopA_sites base w _ (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) rfl
  have hargs := Res.calls_sites hs hw c hc
  simp only [hlen8, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hargs
  rw [hargs] at hpar
  simp only [ppParams, pqPathArgs, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpar
  obtain ⟨p0, p1, p2, p3, p4, p5, -, -⟩ := hpar
  -- the iteration's block
  rw [pqLoopT, holdsList_append, holdsList_flatC (pqLoopA_flatC _ _)] at hbI
  obtain ⟨q, hP⟩ := pqIter_pre (i := 1 - base) (cd := cd) leafSound hκ hrd hU (fun _ _ _ h ↦ h)
      (by omega) (by omega)
    (by rw [levelBase_one_sub hb]; exact hbI.1) hnl hrecs hT hx hjn hfirst hlen hws hin
  exact ⟨cd, j, ws, folds, q, _, _, _, hcd2, hcd8, by rw [p0, p1, p2, p3, p4, p5]; exact hP⟩

/-- **The level passes down**: to `pcs_queries` from its callers, from it to its loop, from one
iteration to the next, and from an iteration to `pcs_path`. -/
theorem pqQ_step (hr : r.Ok) (hcal : PqCallers)
    (hpre : ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, PqPre r J) :
    Res.KidStep coreProgram r.img.read B2C.H
    (honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) (PqQ r) := by
  intro I hI fI σI bufsI kidsI hIt fnI hfI es vs hw hh i c J hci hJS hk _ _ hname hval hph hQI
    f σ bufs kids hJt w hw1 hw4
  have hc : c ∈ calls es := List.mem_of_getElem? hci
  have hκ : r.κ ≤ 32 := le_trans (logMemorySize_le_28 (e := r.exec) hr.size) (by norm_num)
  obtain ⟨fn, hfn, hpar⟩ := kid_fn hJt hval hph
  have hcf : c.f = f := by rw [← hname, hJt]; rfl
  have hct : c.taken = true := by
    cases h : c.taken
    · obtain ⟨g', σ', h'⟩ := hph h
      rw [hJt] at h'; cases h'
    · rfl
  -- the caller's body, in the program's relation, and a frame map naming its frame
  obtain ⟨args, rets, hv⟩ := hr.instValid hI hIt
  obtain ⟨hpI, hbK⟩ := Res.holds_of_valid Res.fs_pos hv hfI
  have hbI : Stmt.HoldsList (coreProgram.Rel r.img.read) r.img.read σI fnI.body False (· = rets) :=
    holdsList_mono (fun _ _ _ h ↦ Res.KidRel.rel h) fnI.body id (fun _ h ↦ h) hbK
  obtain ⟨V, hU, -⟩ := Whir.frameMap_at hfI hpI hbI
  refine ⟨fun base hb hf ↦ ?_, fun base hb hf ↦ ?_, fun c' hc' hf ↦ ?_⟩
  · -- `pcs_queries`, whatever its caller
    subst hf
    exact pqQ_main hr hJS (hpre J hJS) hb hw1 hw4 hJt
  · -- the loop
    subst hf
    obtain ⟨⟨fm, hfm, hpm, hbm⟩, fl, hfl, hpl, hbl⟩ := pcsQueries_shape hb hw1 hw4
    obtain rfl : fn = fl := Option.some.inj (hfn.symm.trans hfl)
    rcases gl_caller hfI hw hc (hcal base hb w hw1 hw4).1 hcf with h | ⟨h, -⟩
    · -- from `pcs_queries`
      rw [List.mem_singleton] at h
      subst h
      obtain rfl : fnI = fm := Option.some.inj (hfI.symm.trans hfm)
      obtain ⟨n, cd, -, hN, hrec, hinj, -⟩ := (hQI _ σI bufsI kidsI hIt w hw1 hw4).1 base hb rfl
      rw [hbm] at hw hbI
      rw [hpl] at hpar
      exact pqQ_first hbI hw hc hct hpar hN hrec hinj
    · -- its own tail call
      subst h
      obtain rfl : fnI = fn := Option.some.inj (hfI.symm.trans hfl)
      rw [hbl] at hw hbI
      exact pqQ_next (L := r.img) hκ rfl hU hb hw1 hw4 hpl hbI hw hc hct hpar
        ((hQI _ σI bufsI kidsI hIt w hw1 hw4).2.1 base hb rfl)
  · -- `pcs_path`, from an iteration
    subst hf
    obtain ⟨fp, hfp, hpp, -⟩ := pcsPath_shape hw1 hw4 hc'
    obtain rfl : fn = fp := Option.some.inj (hfn.symm.trans hfp)
    rcases gl_caller hfI hw hc ((hcal 0 (Nat.zero_le 1) w hw1 hw4).2 c' hc') hcf with h | ⟨h, hl⟩
    swap
    · subst h
      rw [loop_eq_loopsJ hfI, pcsPath_notLoop w hw1 hw4 c' hc'] at hl
      cases hl
    obtain ⟨base, hb, rfl⟩ : ∃ base ≤ 1, fI = pqLoopName base w := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      exacts [⟨0, Nat.zero_le 1, h⟩, ⟨1, le_rfl, h⟩]
    obtain ⟨-, fl, hfl, -, hbl⟩ := pcsQueries_shape hb hw1 hw4
    obtain rfl : fnI = fl := Option.some.inj (hfI.symm.trans hfl)
    rw [hbl] at hw hbI
    rw [hpp] at hpar
    exact pqQ_path (L := r.img) hκ rfl hU hb hbI hw hc hpar
      ((hQI _ σI bufsI kidsI hIt w hw1 hw4).2.1 base hb rfl)

/-- **The level at every honest instance of `pcs_queries`, of its loop and of `pcs_path`**, from the
level at `pcs_queries`' instances and the paths' callers. -/
theorem pqQ_all (hr : r.Ok) (hcal : PqCallers)
    (hpre : ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, PqPre r J) :
    ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, PqQ r J := by
  refine insts_all hr (pqQ_step hr hcal hpre) fun J hroot f σ bufs kids hJt w hw1 hw4 ↦ ?_
  have hm := hroot _ _ _ _ hJt
  obtain ⟨h1, h2⟩ := pq_ne_main w hw1 hw4
  exact ⟨fun base hb hf ↦ absurd (hf.symm.trans hm) (h1 base hb).1,
    fun base hb hf ↦ absurd (hf.symm.trans hm) (h1 base hb).2, fun c hc hf ↦
        absurd (hf.symm.trans hm) (h2 c hc)⟩

/-- **The level at every honest instance, as one statement**, from the paths' callers and the level
at `pcs_queries`' instances. -/
theorem pqQAll_of (hcal : PqCallers)
    (hpre : ∀ {r : Ref}, r.Ok → ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, PqPre r J) :
    PqQAll :=
  fun hr ↦ pqQ_all hr hcal (hpre hr)

end

end LeanVM.Guest.EndExec
