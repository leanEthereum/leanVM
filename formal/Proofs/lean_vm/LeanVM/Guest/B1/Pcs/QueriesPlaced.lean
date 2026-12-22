/-
  LeanVM.Guest.B1.Pcs.QueriesPlaced

  `pcs_queries`' loop, placed: an iteration on the rest of the loop.
-/

module

public import LeanVM.Guest.B1.Pcs.QueriesPlacedDefs
public import LeanVM.Guest.B1.Digest.PlacedPops
import LeanVM.Guest.Memory.GuestWf
import Mathlib.Tactic.IntervalCases

/-!
# `pcs_queries`' loop, placed

Iteration `j` of the loop opens a query, hashes its row (`pcs_leaf`), writes the record of path `j`
and walks the path (`pcs_path`), then calls the next iteration. Its record lies in the caller's
`links` buffer and holds addresses inside the iteration's own block (the leaf's run, the path's
runs), so the iteration demands the record's cells of its caller (`Demands.lean`).

* `pq_names`, `pqLoop_loop`, `pqLoopA_flat`: the functions and the body's kind;
* `iterKids`, `IterT`: the iteration's callees and their trees' predicate, by the callee's name;
* `iterKids_dem`: the callees are complete with their demands, from the leaves' and the path's
  placed lemmas;
* `walkIn_succ`: the layout with what an iteration adds holds what the next iterations read;
* `iter_tree`: an iteration's node pops the walk's entries from its path on and is exact;
* **`pq_iter`**: iteration `j` on the rest of the loop (`loop_stepDemK`);
* **`pq_LR`**, **`pq_loop`**: the iterations from `j` on, by induction on their number, and the
  loop entered.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL spliceS)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanVM.Guest.B1.Digest (popSD flatND splice_flatND)
open LeanPcs

@[expose] public noncomputable section

/-! ## The functions -/

theorem pq_fns_eq : ∀ b ≤ 1, ∀ w, 1 ≤ w → w ≤ 4 →
    queriesFn (1 - b) w = pqName b w ∧ queriesLoopFn (1 - b) w = pqLoopName b w ∧
      leafFn (1 - b) = pqLeafName b := by
  decide

/-- The witness's names of `pcs_queries`, its loop and its leaf are the templates'. -/
theorem pq_names (i : ℕ) {w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) :
    queriesFn i w = pqName (levelBase i) w ∧ queriesLoopFn i w = pqLoopName (levelBase i) w ∧
      leafFn i = pqLeafName (levelBase i) := by
  by_cases hi : i = 0
  · subst hi
    exact pq_fns_eq 1 le_rfl w hw1 hw4
  · have h := pq_fns_eq 0 (Nat.zero_le _) w hw1 hw4
    simp only [queriesFn, queriesLoopFn, leafFn, levelBase, hi, ↓reduceIte] at h ⊢
    exact h

theorem pqLoop_isLoop : (pqLoopNames.all fun f ↦ coreProgram.loop f) = true := by decide +kernel

/-- The loop helpers are loops. -/
theorem pqLoop_loop {base w : ℕ} (hb : base ≤ 1) (hw1 : 1 ≤ w) (hw4 : w ≤ 4) :
    coreProgram.loop (pqLoopName base w) = true := by
  obtain ⟨hi, -⟩ := pqPlace_shape base hb w hw1 hw4
  have hlen : pqPlace base w < pqLoopNames.length := hi
  refine List.all_eq_true.mp pqLoop_isLoop _ ?_
  rw [pqLoopName, List.getD_eq_getElem _ _ hlen]
  exact List.getElem_mem hlen

theorem levelBase_le (i : ℕ) : levelBase i ≤ 1 := by
  unfold levelBase
  split_ifs <;> omega

/-- The iteration's statements before its next call are flat, with no branch. -/
theorem pqLoopA_flat (base w : ℕ) : (pqLoopA base w).all Stmt.flat = true ∧
    (pqLoopA base w).all noLoadIte = true ∧ (pqLoopA base w).all flatND = true :=
  ⟨rfl, rfl, rfl⟩

theorem pqLoopA_allocSz (base w : ℕ) : (pqLoopA base w).filterMap Main.Stmt.allocSz = [] := rfl

theorem pqLoopA_addrS (base w : ℕ) : (pqLoopA base w).filterMap Main.Stmt.addrS = [] := rfl

/-- The frames the iteration's statements set up: the leaf's, then the tie's path's. -/
theorem pqLoopA_calls (base w : ℕ) (σ : Val) :
    flatCalls (pqLoopA base w) σ =
      [⟨pqLeafName base, [pqEqw, pqQuery], [pqLeaf], true⟩,
        ⟨(pqPathNames w).getD (logG (σ pqTie)) 0, pqPathArgs, [pqTied], true⟩] := rfl

/-- What the iteration's statements pop: the slot's entry, then its three callees' in turn. -/
theorem pqLoopA_popSD (base w : ℕ) (c0 : V) (f : FnId) (args : List V) :
    (pqLoopA base w ++ [Stmt.callIf c0 f args]).filterMap popSD =
      [some ("merkle_slots", Dest.stack [.n pqSlot, pqTie]), none, none, none] := rfl

/-! ## The iteration's callees -/

variable (X : Lvl) (A : Adr) (P : Pos) (L : Main.Layout) (leafRun : List K → List E) (off : ℕ)

/-- What the path's call reads, the leaf's run at `leafA`: the iteration's words, the leaf's run and
the record's cells from `REC_WINS`. -/
def iterLp (j leafA : ℕ) : Main.Layout :=
  L ++ [(leafA, leafRun (X.path j).leaf),
    (A.recE j + recWins, X.recTail A (P.set j leafA fun _ ↦ 0) j)]

/-- **The iteration's callees**: the leaf on the eq table's row and the query's fold cell, then the
tie's path on the iteration's words, the leaf's run and its record. -/
def iterKids (ews : List E) (j : ℕ) : List KidDem :=
  [⟨leafFn X.i, true, fun _ ↦ [ptr A.eqwE, ptr (A.queriesE + X.slots.getD j 0)],
      fun _ ↦ [(A.eqwE, ews), (A.queriesE + X.slots.getD j 0 + qFold, [X.folds.getD j 0])],
      fun ps rets Lout Ldem ↦ (rets = [ptr (ps.getLastD 0 + off)] ∧
        Lout = [(ps.getLastD 0 + off, leafRun (X.path j).leaf)]) ∧ Ldem = []⟩,
    ⟨pcsPathName (X.path j).tie.code X.w, true,
      fun ps ↦ pathArgs A (P.set j (ps.getD 0 0 + off) fun _ ↦ 0) j,
      fun ps ↦ iterLp X A P L leafRun j (ps.dropLast.getD 0 0 + off),
      fun ps ↦ PathOut X A j (ps.getLastD 0)⟩]

/-- **The predicate of the iteration's callees' trees**, by the callee: every node exact; the
leaf's pops the row's cells; the path's pops the path's; the next iteration's the rest of the
walk's. -/
def IterT (j : ℕ) : Reader → Tree → Prop := fun rd t ↦
  t.Every (ExactAt coreProgram rd) ∧
    (t.name = leafFn X.i → SameStreams (t.pops coreProgram rd)
      [("pcs_rows", Prover.leafCells (decide (X.i = 0)) (X.path j).leaf)]) ∧
    (t.name = pcsPathName (X.path j).tie.code X.w →
      SameStreams (t.pops coreProgram rd) (pathPops (X.path j))) ∧
    (t.name = queriesLoopFn X.i X.w → SameStreams (t.pops coreProgram rd) (X.popsFrom (j + 1)))

variable {X A P L leafRun off}

theorem getLastD_snoc {α : Type} (l : List α) (a d : α) : (l ++ [a]).getLastD d = a := by
  simp [List.getLastD_eq_getLast?]

theorem dropLast_snoc {α : Type} (l : List α) (a : α) : (l ++ [a]).dropLast = l := by
  simp

/-- The functions of a level are those of level `0` or `1`. -/
theorem fn_small (i : ℕ) : ∃ i' < 2, leafFn i = leafFn i' ∧
    ∀ w, queriesLoopFn i w = queriesLoopFn i' w := by
  by_cases h : i = 0
  · exact ⟨0, by omega, by rw [h], fun w ↦ by rw [h]⟩
  · exact ⟨1, by omega, by simp [leafFn, h], fun w ↦ by simp [queriesLoopFn, h]⟩

/-- `pcs_path`'s specialisations are neither the leaves nor the loop helpers, which differ. -/
theorem pq_names_ne' : ∀ w, 1 ≤ w → w ≤ 4 → ∀ c < 3 + 6 * w, ∀ i < 2,
    pcsPathName c w ≠ leafFn i ∧ pcsPathName c w ≠ queriesLoopFn i w ∧
      leafFn i ≠ queriesLoopFn i w := by
  decide +kernel

theorem pq_names_ne {w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) {c : ℕ} (hc : c < 3 + 6 * w) (i : ℕ) :
    pcsPathName c w ≠ leafFn i ∧ pcsPathName c w ≠ queriesLoopFn i w ∧
      leafFn i ≠ queriesLoopFn i w := by
  obtain ⟨i', hi', e1, e2⟩ := fn_small i
  rw [e1, e2 w]
  exact pq_names_ne' w hw1 hw4 c hc i' hi'

/-! ## The placement of a path -/

theorem Pos.set_leafE_self (P : Pos) (j a : ℕ) (r : ℕ → ℕ) : (P.set j a r).leafE j = a := by
  simp [Pos.set]

theorem Pos.set_leafE_ne (P : Pos) {j k : ℕ} (h : k ≠ j) (a : ℕ) (r : ℕ → ℕ) :
    (P.set j a r).leafE k = P.leafE k := by
  simp [Pos.set, h]

theorem Pos.set_runE_self (P : Pos) (j a : ℕ) (r : ℕ → ℕ) : (P.set j a r).runE j = r := by
  simp [Pos.set]

theorem Pos.set_runE_ne (P : Pos) {j k : ℕ} (h : k ≠ j) (a : ℕ) (r : ℕ → ℕ) :
    (P.set j a r).runE k = P.runE k := by
  simp [Pos.set, h]

theorem recTail_set_ne (X : Lvl) (A : Adr) (P : Pos) {j k : ℕ} (h : k ≠ j) (a : ℕ) (r : ℕ → ℕ) :
    X.recTail A (P.set j a r) k = X.recTail A P k := by
  rw [Lvl.recTail, Lvl.recTail, Pos.set_leafE_ne P h]

theorem recTail_set_self (X : Lvl) (A : Adr) (P : Pos) (j a : ℕ) (r r' : ℕ → ℕ) :
    X.recTail A (P.set j a r) j = X.recTail A (P.set j a r') j := by
  rw [Lvl.recTail, Lvl.recTail, Pos.set_leafE_self, Pos.set_leafE_self]

/-- **The layout of the path's call holds what path `j` reads.** -/
theorem pathIn_iter {ews : List E}
    (hnode : ∀ k < X.ws.length,
      digestOdd ((X.path k).nodes.getD 0 default) <+: leafRun (X.path k).leaf)
    {j : ℕ} (hj : j < X.ws.length) (hL : WalkIn L X A P ews j) (leafA : ℕ) :
    PathIn (iterLp X A P L leafRun j leafA) X A (P.set j leafA fun _ ↦ 0) j := by
  have hsub : ∀ q ∈ L, q ∈ iterLp X A P L leafRun j leafA := fun q hq ↦ List.mem_append_left _ hq
  refine ⟨hsub _ hL.tabs, fun k hk ↦ (hL.wins k (by omega)).mono hsub, fun k hk ↦ ?_,
    fun k hk ↦ ?_, hL.first.mono hsub, fun k hk v hv ↦ ?_, fun k hk v hv ↦ ?_,
    fun hr ↦ ⟨((hL.cap j hj hr).1).mono hsub, ((hL.cap j hj hr).2).mono hsub⟩⟩
  · rcases Nat.lt_or_eq_of_le hk with h | rfl
    · rw [Pos.set_leafE_ne P (Nat.ne_of_lt h)]
      exact (hL.leaf k h).mono hsub
    · rw [Pos.set_leafE_self]
      exact ⟨(leafA, leafRun (X.path k).leaf), List.mem_append_right _ (List.mem_cons_self ..),
        0, rfl, hnode k hj⟩
  · rcases Nat.lt_or_eq_of_le hk with h | rfl
    · rw [recTail_set_ne X A P (Nat.ne_of_lt h)]
      exact (hL.tail k h).mono hsub
    · exact SubRun.of_mem (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  · rw [Pos.set_runE_ne P (Nat.ne_of_lt hk)]
    exact (hL.ptrs k hk v hv).mono hsub
  · rw [Pos.set_runE_ne P (Nat.ne_of_lt hk)]
    exact (hL.runs k hk v hv).mono hsub

/-- **The iteration's callees are complete with their demands**, by trees of `IterT`: the leaf
within its frame, the path within its words. -/
theorem iterKids_dem {ews : List E} {Bp : ℕ → ℕ} (hw1 : 1 ≤ X.w) (hw4 : X.w ≤ 4)
    (hleaf : LeafPlacedHyp X ews leafRun off) (hpath : PathPlacedHyp X Bp)
    (hnode : ∀ k < X.ws.length,
      digestOdd ((X.path k).nodes.getD 0 default) <+: leafRun (X.path k).leaf)
    (hcode : ∀ k < X.ws.length, (X.path k).tie.code < 3 + 6 * X.w)
    {j : ℕ} (hj : j < X.ws.length) (hL : WalkIn L X A P ews j) :
    KidsDem LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 (IterT X j)
      (iterKids X A P L leafRun off ews j) [LeanVM.Guest.B2C.fs (leafFn X.i), Bp j] := by
  obtain ⟨n1, n2, n3⟩ := pq_names_ne hw1 hw4 (hcode j hj) X.i
  refine ⟨fun _ ps ↦ ?_, fun _ ps ↦ ?_, trivial⟩
  · have h := CompleteAtDem.ofFBT (hleaf j A.eqwE (A.queriesE + X.slots.getD j 0)
      [(A.eqwE, ews), (A.queriesE + X.slots.getD j 0 + qFold, [X.folds.getD j 0])] hj
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    show CompleteAtDem _ _ _ (leafFn X.i) (fun _ ↦ _) _
      (fun p rets Lout Ldem ↦ (rets = [ptr ((ps ++ [p]).getLastD 0 + off)] ∧
        Lout = [((ps ++ [p]).getLastD 0 + off, leafRun (X.path j).leaf)]) ∧ Ldem = []) _ _
    simp only [getLastD_snoc]
    exact CompleteAtDem.monoN h le_rfl fun rd t rets hn _ hT ↦
      ⟨hT.2, fun _ ↦ hT.1, fun hc ↦ absurd (hn.symm.trans hc).symm n1,
        fun hc ↦ absurd (hn.symm.trans hc) n3⟩
  · have hP := pathIn_iter hnode hj hL (ps.getD 0 0 + off)
    show CompleteAtDem _ _ _ (pcsPathName (X.path j).tie.code X.w)
      (fun p ↦ iterLp X A P L leafRun j ((ps ++ [p]).dropLast.getD 0 0 + off))
      (pathArgs A (P.set j (ps.getD 0 0 + off) fun _ ↦ 0) j)
      (fun p ↦ PathOut X A j ((ps ++ [p]).getLastD 0)) _ _
    simp only [dropLast_snoc]
    exact CompleteAtDem.monoN (hpath j A _ _ hj hP) le_rfl fun rd t rets hn _ hT ↦
      ⟨hT.2, fun hc ↦ absurd (hn.symm.trans hc) n1, fun _ ↦ hT.1,
        fun hc ↦ absurd (hn.symm.trans hc) n2⟩

/-! ## Layouts, entry by entry -/

theorem memL_nil {rd : Reader} : MemL rd [] := fun _ h ↦ absurd h List.not_mem_nil

theorem memL_cons {rd : Reader} {e : ℕ} {ws : List E} {N : Main.Layout} :
    MemL rd ((e, ws) :: N) ↔ ReadsAt rd (ptr e) ws ∧ MemL rd N := by
  simp only [MemL, List.mem_cons, forall_eq_or_imp]

theorem regionL_cons {e : ℕ} {ws : List E} {N : Main.Layout} {i : ℕ} :
    RegionL ((e, ws) :: N) i ↔ (e ≤ i ∧ i < e + ws.length) ∨ RegionL N i := by
  simp only [RegionL, List.mem_cons, exists_eq_or_imp]

theorem regionL_nil {i : ℕ} : ¬ RegionL [] i := fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil

theorem regionL_append {N N' : Main.Layout} {i : ℕ} :
    RegionL (N ++ N') i ↔ RegionL N i ∨ RegionL N' i := by
  rw [regionL_append_eq]

/-- An address of words that lie in a layout is in its region. -/
theorem SubRun.region' {N : Main.Layout} {e : ℕ} {ws : List E} (h : SubRun N e ws) {i : ℕ}
    (h1 : e ≤ i) (h2 : i < e + ws.length) : RegionL N i := by
  have := h.region (i := i - e) (by omega)
  rwa [Nat.add_sub_cancel' h1] at this

/-- **Every entry of `N` lies in `M`.** -/
def SubL (N M : Main.Layout) : Prop := ∀ q ∈ N, SubRun M q.1 q.2

theorem SubL.memL {N M : Main.Layout} (h : SubL N M) {rd : Reader} (hm : MemL rd M) : MemL rd N :=
  fun q hq ↦ (h q hq).reads hm

theorem SubL.region {N M : Main.Layout} (h : SubL N M) {i : ℕ} (hi : RegionL N i) :
    RegionL M i := by
  obtain ⟨q, hq, h1, h2⟩ := hi
  exact (h q hq).region' h1 h2

theorem subL_nil {M : Main.Layout} : SubL [] M := fun _ h ↦ absurd h List.not_mem_nil

theorem subL_cons {e : ℕ} {ws : List E} {N M : Main.Layout} (h1 : SubRun M e ws) (h2 : SubL N M) :
    SubL ((e, ws) :: N) M := fun q hq ↦ by
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h1
  · exact h2 q hq

theorem subL_append {N N' M : Main.Layout} (h1 : SubL N M) (h2 : SubL N' M) : SubL (N ++ N') M :=
  fun q hq ↦ (List.mem_append.mp hq).elim (h1 q) (h2 q)

theorem subL_of_mem {N M : Main.Layout} (h : ∀ q ∈ N, q ∈ M) : SubL N M :=
  fun q hq ↦ SubRun.of_mem (h q hq)

/-- A load of word `k` of words that lie in a layout, through any pointer and offset to its
address: it holds on a memory that holds the layout, in the layout's region. -/
theorem SubRun.loadAt {M : Main.Layout} {a : ℕ} {ws : List E} (h : SubRun M a ws) {rd : Reader}
    (hm : MemL rd M) {k : ℕ} (hk : k < ws.length) {e off : ℕ} (he : a + k = e + off) :
    LoadHolds rd (ptr e) off ws[k] ∧
      ∃ i, (ptr e).limb 0 * addressOfIndex off = addressOfIndex i ∧ RegionL M i := by
  refine ⟨?_, e + off, Main.addr_ofK e off, ?_⟩
  · have h1 := h.load hm hk
    have h2 : LoadHolds rd (ptr (a + k)) 0 ws[k] := by
      rw [VerifySub.ptr_add, loadHolds_mul_gen_pow, Nat.add_zero]
      exact h1
    rw [he, VerifySub.ptr_add, loadHolds_mul_gen_pow, Nat.add_zero] at h2
    exact h2
  · rw [← he]
    exact h.region hk

/-- The record's cells: the windows pointer, the fold, the leaf pointer and the rest follow the
run pointers. -/
theorem rec_layout : recFold = recWins + 1 ∧ recLeaf = recWins + 2 ∧ recRest = recWins + 3 ∧
    pcsRec = recWins + 4 := by decide

theorem length_recHead {runs : List ℕ} (h : runs.length ≤ recWins) :
    (recHead runs).length = recWins := by
  rw [recHead, List.length_append, List.length_map, List.length_replicate]
  omega

theorem length_recWords (X : Lvl) (A : Adr) (P : Pos) {k : ℕ} (h : X.runs k ≤ recWins) :
    (X.recWords A P k).length = pcsRec := by
  rw [Lvl.recWords, List.length_append, length_recHead (by simpa using h), rec_layout.2.2.2]
  rfl

theorem Adr.recE_succ (A : Adr) (k : ℕ) : A.recE (k + 1) = A.recE k + pcsRec := by
  rw [Adr.recE, Adr.recE, Nat.mul_succ]
  omega

/-! ## The next iterations' words -/

/-- The runs' addresses, read off the path's returned layout. -/
def outRuns (outs : List (List E × Main.Layout)) : ℕ → ℕ :=
  fun v ↦ ((outs.getD 1 ([], [])).2.getD v (0, [])).1

/-- The placement with path `j`'s runs where the iteration's callees left them: the leaf's at its
frame pointer, the path's read off its returned layout. -/
def iterPos (P : Pos) (off j : ℕ) (fps : List ℕ) (outs : List (List E × Main.Layout)) : Pos :=
  P.set j (fps.getD 0 0 + off) (outRuns outs)

variable (X A P leafRun off) in
/-- **What iteration `j` adds to the words the next iterations read**: the leaf's run, the record
and the path's runs. -/
def iterNew (j : ℕ) (fps : List ℕ) (outs : List (List E × Main.Layout)) : Main.Layout :=
  [(fps.getD 0 0 + off, leafRun (X.path j).leaf),
      (A.recE j, X.recWords A (iterPos P off j fps outs) j)] ++
    (List.range (X.runs j)).map fun v ↦ (outRuns outs v, X.runW j v)

/-- **The next iterations' words are held**: the layout with what iteration `j` adds holds what the
iterations from `j + 1` on read. -/
theorem walkIn_succ {ews : List E}
    (hnode : ∀ k < X.ws.length,
      digestOdd ((X.path k).nodes.getD 0 default) <+: leafRun (X.path k).leaf)
    (hruns : ∀ k < X.ws.length, X.runs k ≤ recWins)
    {j : ℕ} (hj : j < X.ws.length) (hL : WalkIn L X A P ews j) (fps : List ℕ)
    (outs : List (List E × Main.Layout)) :
    WalkIn (L ++ iterNew X A P leafRun off j fps outs) X A (iterPos P off j fps outs) ews
      (j + 1) := by
  have hsub : ∀ q ∈ L, q ∈ L ++ iterNew X A P leafRun off j fps outs :=
    fun q hq ↦ List.mem_append_left _ hq
  have hrecm : (A.recE j, X.recWords A (iterPos P off j fps outs) j) ∈
      L ++ iterNew X A P leafRun off j fps outs :=
    List.mem_append_right _
        (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  have hhead : (recHead ((List.range (X.runs j)).map ((iterPos P off j fps outs).runE j))).length =
      recWins := length_recHead (by simpa using hruns j hj)
  refine ⟨hsub _ hL.tabs, hsub _ hL.eqw, hL.first.mono hsub, fun k hk ↦ (hL.qwins k hk).mono hsub,
    fun k hk ↦ (hL.qmark k hk).mono hsub, fun k hk ↦ (hL.qfold k hk).mono hsub,
    fun k hk ↦ (hL.wins k hk).mono hsub,
    fun k hk hr ↦ ⟨((hL.cap k hk hr).1).mono hsub, ((hL.cap k hk hr).2).mono hsub⟩,
    fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk v hv ↦ ?_, fun k hk v hv ↦ ?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with h | rfl
    · rw [iterPos, Pos.set_leafE_ne P (Nat.ne_of_lt h)]
      exact (hL.leaf k h).mono hsub
    · rw [iterPos, Pos.set_leafE_self]
      exact ⟨(fps.getD 0 0 + off, leafRun (X.path k).leaf),
        List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_self ..)), 0, rfl,
        hnode k hj⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with h | rfl
    · rw [iterPos, recTail_set_ne X A P (Nat.ne_of_lt h)]
      exact (hL.tail k h).mono hsub
    · refine ⟨_, hrecm, recWins, rfl, ?_⟩
      rw [Lvl.recWords, List.drop_left' hhead]
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with h | rfl
    · rw [iterPos, Pos.set_runE_ne P (Nat.ne_of_lt h)]
      exact (hL.ptrs k h v hv).mono hsub
    · refine ⟨_, hrecm, v, rfl, ?_⟩
      have hlt : v < (X.recWords A (iterPos P off k fps outs) k).length := by
        rw [length_recWords X A _ (hruns k hj)]
        have := hruns k hj
        have := rec_layout.2.2.2
        omega
      rw [List.drop_eq_getElem_cons hlt]
      refine List.prefix_iff_eq_take.mpr ?_
      have e : (X.recWords A (iterPos P off k fps outs) k)[v] =
          ptr ((iterPos P off k fps outs).runE k v) := by
        have h1 : (X.recWords A (iterPos P off k fps outs) k)[v]? =
            some (ptr ((iterPos P off k fps outs).runE k v)) := by
          rw [Lvl.recWords, recHead, List.append_assoc,
            List.getElem?_append_left (by simpa using hv), List.getElem?_map, List.getElem?_map,
            List.getElem?_range hv]
          rfl
        exact Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans h1)
      rw [e]
      rfl
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with h | rfl
    · rw [iterPos, Pos.set_runE_ne P (Nat.ne_of_lt h)]
      exact (hL.runs k h v hv).mono hsub
    · refine SubRun.of_mem (List.mem_append_right _ (List.mem_append_right _ ?_))
      rw [iterPos, Pos.set_runE_self]
      exact List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩

/-! ## An iteration's tree -/

theorem pqLoopT_split (base w : ℕ) (loop : FnId) :
    pqLoopT base w loop =
      (pqLoopA base w ++ [Stmt.callIf (.n (pqW + 11)) loop (pqNextArgs (pqW + 9))]) ++
        [Stmt.ret []] := by
  rw [List.append_assoc]
  rfl

/-- The frames the iteration sets up: the leaf's, the tie's path's, and the next iteration's. -/
theorem pqLoop_calls (base w : ℕ) (σ : Val) (c0 : V) (f : FnId) (args : List V) :
    flatCalls (pqLoopA base w ++ [Stmt.callIf c0 f args]) σ =
      [⟨pqLeafName base, [pqEqw, pqQuery], [pqLeaf], true⟩,
        ⟨(pqPathNames w).getD (logG (σ pqTie)) 0, pqPathArgs, [pqTied], true⟩,
        ⟨f, args, [], decide (σ c0 ≠ 0)⟩] := rfl

/-- The loop's body has no computed hint. -/
theorem pqLoopT_pinned (base w : ℕ) (loop : FnId) :
    Stmt.blockNextOk isComputed pinsInverse (pqLoopT base w loop) = true := rfl

theorem pqPathNames_getD {w c : ℕ} (hc : c < 3 + qw * w) :
    (pqPathNames w).getD c 0 = pcsPathName c w := by
  rw [pqPathNames, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc]
  rfl

/-- **An iteration's node pops the walk's entries from its path on and is exact at every node**,
its callees' trees of `IterT`: the slot's entry, then the leaf's, the path's and the next
iterations'. -/
theorem iter_tree {rd : Reader} {n j : ℕ} (hn : X.ws.length = n) (hj : j < n) (hw1 : 1 ≤ X.w)
    (hw4 : X.w ≤ 4) {fl : Fn}
    (hfl : coreProgram.find? (pqLoopName (levelBase X.i) X.w) = some fl)
    (hbl : fl.body = pqLoopT (levelBase X.i) X.w (pqLoopName (levelBase X.i) X.w))
    (hcode : (X.path j).tie.code < 3 + qw * X.w)
    {σ : Val} {ks : List Tree} {args rets : List E}
    (hv : (Memory.Tree.node (pqLoopName (levelBase X.i) X.w) σ [] ks).Valid
        coreProgram rd args rets)
    (hdisp : ∀ s ∈ pqLoopA (levelBase X.i) X.w, DispOk σ s)
    (hslot : σ (.n pqSlot) = gen ^ X.slots.getD j 0) (htie : σ pqTie = gen ^ (X.path j).tie.code)
    (hlast : σ (.n (pqW + 11)) ≠ 0 ↔ j + 1 < n)
    (hK : ∀ es vs', walk σ fl.body = .ret es vs' →
      KidsT (calls es) [IterT X j rd, IterT X j rd, IterT X j rd] ks) :
    PopsExact (X.popsFrom j) rd (Memory.Tree.node (pqLoopName (levelBase X.i) X.w) σ [] ks) := by
  obtain ⟨-, hln, hleafn⟩ := pq_names X.i hw1 hw4
  obtain ⟨F, hF⟩ : ∃ F, F = pqLoopName (levelBase X.i) X.w := ⟨_, rfl⟩
  rw [← hF] at hfl hbl hv hln ⊢
  obtain ⟨pre, hpre⟩ : ∃ pre, pre = pqLoopA (levelBase X.i) X.w ++
      [Stmt.callIf (.n (pqW + 11)) F (pqNextArgs (pqW + 9))] := ⟨_, rfl⟩
  have hflat : pre.all Stmt.flat = true := by
    rw [hpre, List.all_append, (pqLoopA_flat _ _).1]
    rfl
  have hnd : pre.all flatND = true := by
    rw [hpre, List.all_append, (pqLoopA_flat _ _).2.2]
    rfl
  have hdo : ∀ s ∈ pre, DispOk σ s := fun s hs ↦ by
    rw [hpre] at hs
    rcases List.mem_append.mp hs with h | h
    · exact hdisp s h
    · rw [List.mem_singleton.mp h]
      trivial
  have hw : walk σ fl.body = .ret (pre.flatMap (flEvs σ)) [] := by
    rw [hbl, pqLoopT_split, ← hpre]
    exact walk_flat σ [] pre hflat hdo
  have hc27 : (X.path j).tie.code < 2 ^ 64 - 1 := by
    have h6 := qw_eq
    rw [h6] at hcode
    omega
  have hc : calls (pre.flatMap (flEvs σ)) = [⟨leafFn X.i, [pqEqw, pqQuery], [pqLeaf], true⟩,
      ⟨pcsPathName (X.path j).tie.code X.w, pqPathArgs, [pqTied], true⟩,
      ⟨F, pqNextArgs (pqW + 9), [], decide (σ (.n (pqW + 11)) ≠ 0)⟩] := by
    have h0 : calls (pre.flatMap (flEvs σ)) = flatCalls pre σ := (flat_parts σ pre hflat).2.2.2.1
    rw [h0, hpre, pqLoop_calls, ← hleafn, htie, logG_gen_pow hc27, pqPathNames_getD hcode]
  have hKT := hK _ _ hw
  have hv' := hv
  obtain ⟨fn', hf', -, es, vs, hwv, -, hes, hkv⟩ := hv'
  rw [hfl, Option.some.injEq] at hf'
  subst hf'
  rw [hw, Out.ret.injEq] at hwv
  obtain ⟨rfl, rfl⟩ := hwv
  have hKT' := hKT
  rw [hc] at hkv hKT'
  obtain ⟨k0, k1, k2, rfl⟩ : ∃ a b c, ks = [a, b, c] := by
    rcases ks with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
    · exact hkv.elim
    · exact hkv.2.2.elim
    · exact hkv.2.2.2.2.elim
    · exact ⟨a, b, c, rfl⟩
    · exact hkv.2.2.2.2.2.2.elim
  obtain ⟨hn0, -, hn1, -, hn2, hv2, -⟩ := hkv
  obtain ⟨hT0, hT1, hT2, -⟩ := hKT'
  have hpops : (Memory.Tree.node F σ [] [k0, k1, k2]).pops coreProgram rd =
      ("merkle_slots", [σ (.n pqSlot), σ pqTie]) :: (k0.pops coreProgram rd ++
        (k1.pops coreProgram rd ++ (k2.pops coreProgram rd ++ []))) := by
    rw [Tree.pops_node hfl hw, splice_flatND pre hnd, hpre, pqLoopA_popSD]
    rfl
  have h0 := (hT0 rfl).2.1 hn0
  have h1 := (hT1 rfl).2.2.1 hn1
  have h2 : SameStreams (k2.pops coreProgram rd) (X.popsFrom (j + 1)) := by
    by_cases ht : σ (.n (pqW + 11)) ≠ 0
    · exact (hT2 (decide_eq_true ht)).2.2.2 (hn2.trans hln.symm)
    · simp only [decide_eq_false ht, Bool.false_eq_true, ↓reduceIte] at hv2
      obtain ⟨⟨f', σ', rfl⟩, -⟩ := hv2
      have hend : j + 1 = n := by
        have := hlast.not.mp ht
        omega
      rw [hend, ← hn, Lvl.popsFrom_end]
      exact SameStreams.of_eq (by rw [Tree.pops])
  refine ⟨?_, every_node_of_exact (Ts := [IterT X j rd, IterT X j rd, IterT X j rd]) hfl hw
    (exact_of_pinned (by rw [hbl]; exact pqLoopT_pinned _ _ _) hw hes rd) hv
    (by rw [hc]; exact le_rfl) (fun T hT t hTt ↦ ?_) hKT⟩
  · rw [hpops, hslot, htie, Lvl.popsFrom_succ X (hn ▸ hj), iterPops]
    have := ((SameStreams.refl
      [("merkle_slots", [gen ^ X.slots.getD j 0, gen ^ (X.path j).tie.code])]).append h0).append
      (h1.append h2)
    simpa [List.append_assoc] using this
  · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hT
    rw [hT] at hTt
    exact hTt.1

/-! ## An iteration on the rest of the loop -/

theorem pathArgs_set (A : Adr) (P : Pos) (j a : ℕ) (r r' : ℕ → ℕ) :
    pathArgs A (P.set j a r) j = pathArgs A (P.set j a r') j := by
  rw [pathArgs, pathArgs, Pos.set_leafE_self, Pos.set_leafE_self]

/-- **Iteration `j` on the rest of the loop**: complete with its demand, the record of its path
and the records after it, by a tree that pops the walk's entries from path `j` on and is exact;
the rest complete likewise on every layout that holds what it reads. -/
theorem pq_iter {n : ℕ} (hn : X.ws.length = n) (hw1 : 1 ≤ X.w) (hw4 : X.w ≤ 4)
    {ews : List E} {Bp : ℕ → ℕ}
    (hleaf : LeafPlacedHyp X ews leafRun off)
    (hnode : ∀ k < X.ws.length,
      digestOdd ((X.path k).nodes.getD 0 default) <+: leafRun (X.path k).leaf)
    (hpath : PathPlacedHyp X Bp) (hiter : IterHonest X n)
    (hcode : ∀ k < X.ws.length, (X.path k).tie.code < 3 + 6 * X.w)
    (hruns : ∀ k < X.ws.length, X.runs k ≤ recWins)
    {j : ℕ} (hj : j < n) (A : Adr) (P : Pos) (L : Main.Layout) (hL : WalkIn L X A P ews j)
    (Bt : ℕ) (BdT : ℕ → Prop)
    (htail : j + 1 < n → ∀ (P' : Pos) (L' : Main.Layout), WalkIn L' X A P' ews (j + 1) →
      CompleteAtLRDem LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 (queriesLoopFn X.i X.w)
        (fun _ ↦ L') (loopArgs A n (j + 1)) (LoopOut A n (j + 1))
        (PopsExact (X.popsFrom (j + 1))) Bt BdT)
    (Bd : ℕ → Prop)
    (hBd : ∀ x, (j + 1 < n → BdT x) →
      (¬ j + 1 < n → x = LeanVM.Guest.B2C.fs (tailKey (queriesLoopFn X.i X.w))) →
      ∀ y ≤ LeanVM.Guest.B2C.fs (leafFn X.i) + Bp j,
        Bd (LeanVM.Guest.B2C.fs (queriesLoopFn X.i X.w) + y + x)) :
    CompleteAtLRDem LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 (queriesLoopFn X.i X.w)
      (fun _ ↦ L) (loopArgs A n j) (LoopOut A n j) (PopsExact (X.popsFrom j))
      (LeanVM.Guest.B2C.fs (queriesLoopFn X.i X.w) +
        if decide (j + 1 < n) then Bt
        else LeanVM.Guest.B2C.fs (tailKey (queriesLoopFn X.i X.w))) Bd := by
  have hjl : j < X.ws.length := hn ▸ hj
  obtain ⟨-, hln, hleafn⟩ := pq_names X.i hw1 hw4
  obtain ⟨-, fl, hfl, hpl, hbl⟩ := pcsQueries_shape (levelBase_le X.i) hw1 hw4
  obtain ⟨n1, n2, n3⟩ := pq_names_ne hw1 hw4 (hcode j hjl) X.i
  have hcode' : (X.path j).tie.code < 3 + qw * X.w := by rw [qw_eq]; exact hcode j hjl
  obtain ⟨tk, htk⟩ : ∃ tk, tk = decide (j + 1 < n) := ⟨_, rfl⟩
  have htk1 : tk = true ↔ j + 1 < n := by rw [htk, decide_eq_true_iff]
  rw [← htk, hln]
  have htail' : j + 1 < n → ∀ (P' : Pos) (L' : Main.Layout), WalkIn L' X A P' ews (j + 1) →
      CompleteAtLRDem LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16
        (pqLoopName (levelBase X.i) X.w) (fun _ ↦ L') (loopArgs A n (j + 1))
        (LoopOut A n (j + 1)) (PopsExact (X.popsFrom (j + 1))) Bt BdT := by
    rw [← hln]
    exact htail
  have hBd' : ∀ x, (j + 1 < n → BdT x) →
      (¬ j + 1 < n → x = LeanVM.Guest.B2C.fs (tailKey (pqLoopName (levelBase X.i) X.w))) →
      ∀ y ≤ LeanVM.Guest.B2C.fs (leafFn X.i) + Bp j,
        Bd (LeanVM.Guest.B2C.fs (pqLoopName (levelBase X.i) X.w) + y + x) := by
    rw [← hln]
    exact hBd
  have hstep := loop_stepDemK (fs := LeanVM.Guest.B2C.fs) (cert := LeanVM.Guest.B2C.cert) hfl
    (pqLoop_loop (levelBase_le X.i) hw1 hw4) 16 (fun _ ↦ L) (loopArgs A n j)
    (pre := pqLoopA (levelBase X.i) X.w) (c0 := .n (pqW + 11)) (args' := pqNextArgs (pqW + 9))
    (vs := []) (by rw [hbl]; rfl) (pqLoopA_flat _ _).1 (pqLoopA_flat _ _).2.1
    (fun _ _ ↦ []) (fun _ _ ↦ []) (fun _ _ q hq ↦ absurd hq List.not_mem_nil)
    (fun _ _ ↦ List.Pairwise.nil)
    (fun _ ↦ iterKids X A P L leafRun off ews j) [LeanVM.Guest.B2C.fs (leafFn X.i), Bp j]
    (LeanVM.Guest.B2C.fs (leafFn X.i) + Bp j) (IterT X j)
    (fun _ ↦ iterKids_dem hw1 hw4 hleaf hpath hnode hcode hjl hL)
    (fun _ ↦ by simp [kidsDBound, iterKids])
    tk (fun _ _ _ _ ↦ loopArgs A n (j + 1))
    (fun _ fps outs _ _ ↦ L ++ iterNew X A P leafRun off j fps outs)
    (LoopOut A n (j + 1)) (fun _ _ _ _ h ↦ h.1) Bt BdT
    (fun h _ fps outs _ ↦ CompleteAtLRDem.monoN
      (htail' (htk1.mp h) _ _ (walkIn_succ (off := off) hnode hruns hjl hL fps outs))
      fun rd t rets hnm _ hT ↦ ⟨hT.2, fun hc ↦ absurd (hnm.symm.trans hc).symm (hln ▸ n3),
        fun hc ↦ absurd (hnm.symm.trans hc).symm (hln ▸ n2), fun _ ↦ hT.1⟩)
    Bd (fun x h1 h2 y hy ↦ hBd' x (fun h ↦ h1 (htk1.mpr h))
      (fun h ↦ h2 (by rw [htk]; exact decide_eq_false h)) y hy)
    (fun _ _ _ _ _ ↦ [])
    (fun _ fps outs _ rest ↦ [(A.recE j, X.recWords A (iterPos P off j fps outs) j ++
      if tk then (rest.2.headD (0, [])).2 else [])])
    (LoopOut A n j)
    (fun _ _ _ σ ↦ σ (.n pqSlot) = gen ^ X.slots.getD j 0 ∧
      σ pqTie = gen ^ (X.path j).tie.code ∧ (∀ s ∈ pqLoopA (levelBase X.i) X.w, DispOk σ s) ∧
      (σ (.n (pqW + 11)) ≠ 0 ↔ j + 1 < n)) ?_
  · refine CompleteAtLRDem.monoV hstep fun rd t rets hv ⟨fp, fps, σ, ks, hQ, ht, hK⟩ ↦ ?_
    subst ht
    exact iter_tree hn hj hw1 hw4 hfl hbl hcode' hv hQ.2.2.1 hQ.1 hQ.2.1 hQ.2.2.2
      fun es vs' hw ↦ (hK es vs' hw).1
  -- the callees' results
  intro fp fps outs dems rest hfps hdems hok hrest
  obtain ⟨p0, p1, rfl⟩ : ∃ a b, fps = [a, b] := by
    rcases fps with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp [iterKids] at hfps
    exact ⟨a, b, rfl⟩
  obtain ⟨d0, d1, rfl⟩ : ∃ a b, dems = [a, b] := by
    rcases dems with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp [iterKids] at hdems
    exact ⟨a, b, rfl⟩
  obtain ⟨o0, o1, rfl⟩ : ∃ a b, outs = [a, b] := by
    rcases outs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩
    · exact (show False from hok).elim
    · exact (show _ ∧ False from hok).2.elim
    · exact ⟨a, b, rfl⟩
    · exact (show _ ∧ _ ∧ False from hok).2.2.elim
  obtain ⟨h0, h1, -⟩ := hok
  obtain ⟨⟨ho01, ho02⟩, hd0⟩ := h0 rfl
  obtain ⟨ho11, r, ho12, hd1⟩ := h1 rfl
  have hp0 : (([p0] : List ℕ) ++ [p0]).getLastD 0 = p0 := rfl
  change o0.1 = [ptr (p0 + off)] at ho01
  change o0.2 = [(p0 + off, leafRun (X.path j).leaf)] at ho02
  obtain ⟨P', hP'⟩ : ∃ P', P' = iterPos P off j [p0, p1] [o0, o1] := ⟨_, rfl⟩
  have hPl : P'.leafE j = p0 + off := by rw [hP', iterPos, Pos.set_leafE_self]; rfl
  have hr : ∀ v < X.runs j, outRuns [o0, o1] v = r v := fun v hv ↦ by
    show ((o1.2).getD v (0, [])).1 = r v
    rw [ho12, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]
    rfl
  have hPr : (List.range (X.runs j)).map (P'.runE j) = (List.range (X.runs j)).map r := by
    rw [hP', iterPos, Pos.set_runE_self]
    exact List.map_congr_left fun v hv ↦ hr v (List.mem_range.mp hv)
  have hnewr : ((List.range (X.runs j)).map fun v ↦ (outRuns [o0, o1] v, X.runW j v)) = o1.2 := by
    rw [ho12]
    exact List.map_congr_left fun v hv ↦ by rw [hr v (List.mem_range.mp hv)]
  have hhead : (recHead ((List.range (X.runs j)).map (P'.runE j))).length = recWins :=
    length_recHead (by simpa using hruns j hjl)
  have hrecl : (X.recWords A P' j).length = pcsRec := length_recWords X A P' (hruns j hjl)
  obtain ⟨tl, htl⟩ : ∃ tl : List E, tl = if tk then (rest.2.headD (0, [])).2 else [] := ⟨_, rfl⟩
  rw [← hP', ← htl]
  -- the rest's results
  have hR : tk = true → rest.1 = [] ∧ tl.length = pcsRec * (n - (j + 1)) ∧
      rest.2 = [(A.recE (j + 1), tl)] := fun h ↦ by
    obtain ⟨_, -, hr1, W, hW, hr2⟩ := hrest h
    refine ⟨hr1, ?_, ?_⟩
    · rw [htl, ite_eq_left h, hr2]
      exact hW
    · rw [htl, ite_eq_left h, hr2]
      rfl
  have hnoR : tk = false → tl = [] ∧ j + 1 = n := fun h ↦ by
    refine ⟨by rw [htl, h]; rfl, ?_⟩
    have : ¬ j + 1 < n := fun h' ↦ by rw [htk1.mpr h'] at h; cases h
    omega
  refine ⟨⟨rfl, ?_, X.recWords A P' j ++ tl, ?_, rfl⟩, ?_⟩
  · cases htkb : tk
    · rfl
    · exact (hR htkb).1
  · rw [List.length_append, hrecl]
    cases htkb : tk
    · obtain ⟨e1, e2⟩ := hnoR htkb
      rw [e1, show n - j = 1 by omega]
      simp
    · rw [(hR htkb).2.1, show n - j = (n - (j + 1)) + 1 by have := htk1.mp htkb; omega,
        Nat.mul_succ]
      omega
  -- the memory
  intro rd hlow _ hLin hDem hto hrest1
  obtain ⟨Dem, hDemd⟩ : ∃ Dem : Main.Layout, Dem = [(A.recE j, X.recWords A P' j ++ tl)] :=
    ⟨_, rfl⟩
  rw [← hDemd] at hDem ⊢
  have hto' : MemL rd (o0.2 ++ (o1.2 ++ [])) := hto
  have mLeaf : ReadsAt rd (ptr (p0 + off)) (leafRun (X.path j).leaf) :=
    hto' (p0 + off, leafRun (X.path j).leaf)
      (List.mem_append_left _ (ho02 ▸ List.mem_singleton_self _))
  -- what lies in the demand
  have dMem : (A.recE j, X.recWords A P' j ++ tl) ∈ Dem := hDemd ▸ List.mem_singleton_self _
  have sRec : SubRun Dem (A.recE j) (X.recWords A P' j) :=
    ⟨_, dMem, 0, rfl, List.prefix_append _ _⟩
  have sTail : SubRun Dem (A.recE j + recWins) (X.recTail A P' j) :=
    ⟨_, dMem, recWins, rfl, by
      rw [Lvl.recWords, List.append_assoc, List.drop_left' hhead]
      exact List.prefix_append _ _⟩
  have sHead : SubRun Dem (A.recE j) ((List.range (X.runs j)).map fun v ↦ ptr (r v)) :=
    ⟨_, dMem, 0, rfl, by
      rw [Lvl.recWords, hPr, recHead, List.map_map, List.append_assoc, List.append_assoc]
      exact List.prefix_append _ _⟩
  have sRest : SubRun Dem (A.recE (j + 1)) tl :=
    ⟨_, dMem, pcsRec, A.recE_succ j, by rw [List.drop_left' hrecl]⟩
  -- the iteration's loads
  have hld : ∀ x ∈ iterLoads X A P' j, LoadHolds rd x.1 x.2.1 x.2.2 ∧
      ∃ i, x.1.limb 0 * addressOfIndex x.2.1 = addressOfIndex i ∧
        (RegionL L i ∨ RegionL Dem i) := by
    obtain ⟨e1, e2, -, e4⟩ := rec_layout
    have ea : A.recE j = A.linksE + pcsRec * j + pcsRec := by rw [Adr.recE, Nat.mul_succ]; omega
    intro x hx
    simp only [iterLoads, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨a, i, b, c⟩ := (hL.qmark j hjl).loadAt hLin (k := 0) (by simp)
        (e := A.queriesE + X.slots.getD j 0) (off := qMark) rfl
      exact ⟨a, i, b, Or.inl c⟩
    · obtain ⟨a, i, b, c⟩ := (hL.qwins j hjl).loadAt hLin (k := 0) (by simp)
        (e := A.queriesE + X.slots.getD j 0) (off := qWins) rfl
      exact ⟨a, i, b, Or.inl c⟩
    · obtain ⟨a, i, b, c⟩ := sTail.loadAt hDem (k := 0) (by simp [Lvl.recTail])
        (e := A.linksE + pcsRec * j) (off := pcsRec + recWins) (by omega)
      exact ⟨a, i, b, Or.inr c⟩
    · obtain ⟨a, i, b, c⟩ := (hL.qfold j hjl).loadAt hLin (k := 0) (by simp)
        (e := A.queriesE + X.slots.getD j 0) (off := qFold) rfl
      exact ⟨a, i, b, Or.inl c⟩
    · obtain ⟨a, i, b, c⟩ := sTail.loadAt hDem (k := 1) (by simp [Lvl.recTail])
        (e := A.linksE + pcsRec * j) (off := pcsRec + recFold) (by omega)
      exact ⟨a, i, b, Or.inr c⟩
    · obtain ⟨a, i, b, c⟩ := sTail.loadAt hDem (k := 2) (by simp [Lvl.recTail])
        (e := A.linksE + pcsRec * j) (off := pcsRec + recLeaf) (by omega)
      exact ⟨a, i, b, Or.inr c⟩
  have hheld : LoadsHeld rd (iterLoads X A P' j) := fun x hx ↦ (hld x hx).1
  obtain ⟨σ, hpar, hblk, hbody, hdisp, hslot, htie, hlargs, hleafv, hpargs, htied, hguard,
    hnext⟩ := hiter j A P' rd hj hlow
  have eLeafA : ((([p0] : List ℕ) ++ [p1]).dropLast.getD 0 0 + off) = p0 + off := rfl
  refine ⟨?_, fun h ↦ ?_, ⟨fun _ i hi ↦ ?_, fun _ i hi ↦ ?_, trivial⟩, fun h i hi ↦ ?_,
    σ, by rw [hpl]; exact hpar, hdisp, by rw [hbl]; exact hbody hheld _, pqLoopA_allocSz _ _,
    ?_, ?_, ?_,
    hguard.trans htk1.symm, hnext, ?_, hslot, htie, hdisp, hguard⟩
  · -- the callees' words are held
    show MemL rd (([(A.eqwE, ews), (A.queriesE + X.slots.getD j 0 + qFold, [X.folds.getD j 0])] ++
      d0) ++ ((iterLp X A P L leafRun j (p0 + off) ++ d1) ++ []))
    rw [hd0, hd1, List.append_nil, List.append_nil]
    refine Main.memL_append.mpr ⟨memL_cons.mpr ⟨hLin _ hL.eqw,
      memL_cons.mpr ⟨(hL.qfold j hjl).reads hLin, memL_nil⟩⟩,
      Main.memL_append.mpr ⟨Main.memL_append.mpr ⟨hLin, memL_cons.mpr ⟨mLeaf,
        memL_cons.mpr ⟨?_, memL_nil⟩⟩⟩, memL_cons.mpr ⟨sHead.reads hDem, memL_nil⟩⟩⟩
    rw [recTail_set_self X A P j (p0 + off) (fun _ ↦ 0) (outRuns [o0, o1])]
    have := sTail.reads hDem
    rwa [hP', iterPos] at this
  · -- the rest's words are held
    obtain ⟨-, -, hr2⟩ := hR h
    rw [hr2]
    refine Main.memL_append.mpr ⟨Main.memL_append.mpr ⟨hLin, ?_⟩,
      memL_cons.mpr ⟨sRest.reads hDem, memL_nil⟩⟩
    show MemL rd ([(p0 + off, leafRun (X.path j).leaf),
      (A.recE j, X.recWords A (iterPos P off j [p0, p1] [o0, o1]) j)] ++ _)
    rw [hnewr, ← hP']
    exact memL_cons.mpr ⟨mLeaf, memL_cons.mpr ⟨sRec.reads hDem,
      fun q hq ↦ hto' q (List.mem_append_right _ (List.mem_append_left _ hq))⟩⟩
  · -- the leaf reads the iteration's words
    have hi' : RegionL [(A.eqwE, ews),
        (A.queriesE + X.slots.getD j 0 + qFold, [X.folds.getD j 0])] i := by
      have : RegionL ([(A.eqwE, ews),
          (A.queriesE + X.slots.getD j 0 + qFold, [X.folds.getD j 0])] ++ d0) i := hi
      rwa [hd0, List.append_nil] at this
    rcases regionL_cons.mp hi' with ⟨a, b⟩ | hi'
    · exact Or.inl (Or.inl ⟨_, hL.eqw, a, b⟩)
    · rcases regionL_cons.mp hi' with ⟨a, b⟩ | hi'
      · exact Or.inl (Or.inl ((hL.qfold j hjl).region' a b))
      · exact absurd hi' regionL_nil
  · -- the path reads the iteration's words, its record and the leaf's run
    have hi' : RegionL (iterLp X A P L leafRun j (p0 + off) ++ d1) i := hi
    rw [hd1] at hi'
    rcases regionL_append.mp hi' with hi' | hi'
    · rcases regionL_append.mp hi' with hi' | hi'
      · exact Or.inl (Or.inl hi')
      · rcases regionL_cons.mp hi' with ⟨a, b⟩ | hi'
        · exact Or.inr (Or.inr ⟨rfl, ho02 ▸ regionL_cons.mpr (Or.inl ⟨a, b⟩)⟩)
        · rcases regionL_cons.mp hi' with ⟨a, b⟩ | hi'
          · refine Or.inl (Or.inr (Or.inl (sTail.region' a ?_)))
            rw [recTail_set_self X A P j (p0 + off) (fun _ ↦ 0) (outRuns [o0, o1])] at b
            rwa [hP', iterPos]
          · exact absurd hi' regionL_nil
    · rcases regionL_cons.mp hi' with ⟨a, b⟩ | hi'
      · exact Or.inl (Or.inr (Or.inl (sHead.region' a b)))
      · exact absurd hi' regionL_nil
  · -- the rest reads the iteration's words, its demand and its callees' runs
    obtain ⟨-, -, hr2⟩ := hR h
    rw [hr2] at hi
    rcases regionL_append.mp hi with hi | hi
    · rcases regionL_append.mp hi with hi | hi
      · exact Or.inl hi
      · have hi' : RegionL ([(p0 + off, leafRun (X.path j).leaf),
            (A.recE j, X.recWords A (iterPos P off j [p0, p1] [o0, o1]) j)] ++
            (List.range (X.runs j)).map fun v ↦ (outRuns [o0, o1] v, X.runW j v)) i := hi
        rw [hnewr, ← hP'] at hi'
        rcases regionL_cons.mp hi' with ⟨a, b⟩ | hi'
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ho02 ▸ regionL_cons.mpr (Or.inl ⟨a, b⟩)⟩)))
        · rcases regionL_cons.mp hi' with ⟨a, b⟩ | hi'
          · exact Or.inr (Or.inl (sRec.region' a b))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi'⟩))))
    · rcases regionL_cons.mp hi with ⟨a, b⟩ | hi
      · exact Or.inr (Or.inl (sRest.region' a b))
      · exact absurd hi regionL_nil
  · -- no run's address
    intro q hq
    rw [pqLoopA_addrS] at hq
    exact absurd hq List.not_mem_nil
  · -- no run
    intro i hi
    exact absurd hi regionL_nil
  · -- the calls
    rw [pqLoopA_calls]
    refine ⟨hleafn.symm, rfl, fun _ ↦ ⟨hlargs, ?_⟩, ?_, rfl, fun _ ↦ ⟨?_, ?_⟩, trivial⟩
    · show [σ pqLeaf] = o0.1
      rw [ho01, hleafv, hPl]
    · show (pqPathNames X.w).getD (logG (σ pqTie)) 0 = pcsPathName (X.path j).tie.code X.w
      rw [htie, logG_gen_pow (by rw [qw_eq] at hcode'; omega), pqPathNames_getD hcode']
    · show pqPathArgs.map σ = pathArgs A (P.set j (p0 + off) fun _ ↦ 0) j
      rw [hpargs, hP', iterPos]
      exact pathArgs_set A P j (p0 + off) _ _
    · show [σ pqTied] = o1.1
      rw [ho11, htied]
  · -- the loads
    intro q hq
    obtain ⟨v, hv⟩ := hblk.loadS q hq
    obtain ⟨-, i, hi, hreg⟩ := hld _ hv
    exact ⟨i, hi, hreg.elim Or.inl fun h ↦ Or.inr (Or.inl h)⟩

/-! ## The loop -/

/-- **The iterations from `j` on**, `m` of them, on every placement and every layout that holds
what they read: complete with their demand, the records from path `j`'s on, within `m` frames and
the last call's tail frame, and `m` times an iteration's callees' words. -/
theorem pq_LR {n : ℕ} (hn : X.ws.length = n) (hw1 : 1 ≤ X.w) (hw4 : X.w ≤ 4)
    {ews : List E} {Bp : ℕ → ℕ} {Bmax : ℕ}
    (hleaf : LeafPlacedHyp X ews leafRun off)
    (hnode : ∀ k < X.ws.length,
      digestOdd ((X.path k).nodes.getD 0 default) <+: leafRun (X.path k).leaf)
    (hpath : PathPlacedHyp X Bp) (hBp : ∀ k < n, Bp k ≤ Bmax) (hiter : IterHonest X n)
    (hcode : ∀ k < X.ws.length, (X.path k).tie.code < 3 + 6 * X.w)
    (hruns : ∀ k < X.ws.length, X.runs k ≤ recWins) (A : Adr) :
    ∀ (m j : ℕ), j + m = n → 0 < m → ∀ (P : Pos) (L : Main.Layout), WalkIn L X A P ews j →
      CompleteAtLRDem LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 (queriesLoopFn X.i X.w)
        (fun _ ↦ L) (loopArgs A n j) (LoopOut A n j) (PopsExact (X.popsFrom j))
        (m * LeanVM.Guest.B2C.fs (queriesLoopFn X.i X.w) +
          LeanVM.Guest.B2C.fs (tailKey (queriesLoopFn X.i X.w)))
        (fun x ↦ x ≤ m * (LeanVM.Guest.B2C.fs (queriesLoopFn X.i X.w) +
          (LeanVM.Guest.B2C.fs (leafFn X.i) + Bmax)) +
          LeanVM.Guest.B2C.fs (tailKey (queriesLoopFn X.i X.w))) := by
  intro m
  induction m with
  | zero => exact fun _ _ h0 ↦ absurd h0 (Nat.lt_irrefl 0)
  | succ m ih =>
    intro j hjm _ P L hL
    have hj : j < n := by omega
    obtain ⟨fF, hfF⟩ : ∃ fF, fF = LeanVM.Guest.B2C.fs (queriesLoopFn X.i X.w) := ⟨_, rfl⟩
    obtain ⟨fT, hfT⟩ : ∃ fT, fT = LeanVM.Guest.B2C.fs (tailKey (queriesLoopFn X.i X.w)) :=
      ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = LeanVM.Guest.B2C.fs (leafFn X.i) + Bmax := ⟨_, rfl⟩
    have h := pq_iter hn hw1 hw4 hleaf hnode hpath hiter hcode hruns hj A P L hL (m * fF + fT)
      (fun x ↦ x ≤ m * (fF + c) + fT)
      (fun hlt P' L' hL' ↦ by
        rw [hfF, hfT, hc]
        exact ih (j + 1) (by omega) (by omega) P' L' hL')
      (fun x ↦ x ≤ (m + 1) * (fF + c) + fT)
      (fun x h1 h2 y hy ↦ by
        have hy' : y ≤ c := by
          have := hBp j hj
          omega
        rw [← hfF, Nat.succ_mul]
        by_cases hlt : j + 1 < n
        · have := h1 hlt
          omega
        · have hx := h2 hlt
          have hm0 : m = 0 := by omega
          rw [← hfT] at hx
          subst hm0
          omega)
    have e : (fF + if decide (j + 1 < n) then m * fF + fT else fT) = (m + 1) * fF + fT := by
      rw [Nat.succ_mul]
      by_cases hlt : j + 1 < n
      · rw [decide_eq_true hlt]
        simp only [↓reduceIte]
        omega
      · rw [decide_eq_false hlt]
        have hm0 : m = 0 := by omega
        subst hm0
        simp
    rw [← hfF, ← hfT, e] at h
    rw [← hfF, ← hfT, ← hc]
    exact h

/-- **The loop entered at path `j`**, `m` paths left: complete with its demand within its frames
and its callees' words. -/
theorem pq_loop {n : ℕ} (hn : X.ws.length = n) (hw1 : 1 ≤ X.w) (hw4 : X.w ≤ 4)
    {ews : List E} {Bp : ℕ → ℕ} {Bmax : ℕ}
    (hleaf : LeafPlacedHyp X ews leafRun off)
    (hnode : ∀ k < X.ws.length,
      digestOdd ((X.path k).nodes.getD 0 default) <+: leafRun (X.path k).leaf)
    (hpath : PathPlacedHyp X Bp) (hBp : ∀ k < n, Bp k ≤ Bmax) (hiter : IterHonest X n)
    (hcode : ∀ k < X.ws.length, (X.path k).tie.code < 3 + 6 * X.w)
    (hruns : ∀ k < X.ws.length, X.runs k ≤ recWins) (A : Adr) {m j : ℕ} (hjm : j + m = n)
    (hm : 0 < m) (P : Pos) (L : Main.Layout) (hL : WalkIn L X A P ews j) :
    CompleteAtDem LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 (queriesLoopFn X.i X.w)
      (fun _ ↦ L) (loopArgs A n j) (LoopOut A n j) (PopsExact (X.popsFrom j))
      (m * (LeanVM.Guest.B2C.fs (queriesLoopFn X.i X.w) +
          (LeanVM.Guest.B2C.fs (leafFn X.i) + Bmax)) +
        LeanVM.Guest.B2C.fs (tailKey (queriesLoopFn X.i X.w))) :=
  completeAt_ofLRDem (pq_LR hn hw1 hw4 hleaf hnode hpath hBp hiter hcode hruns A m j hjm hm P L hL)
    fun _ hx ↦ hx

end
end LeanVM.Guest.B1.Pcs
