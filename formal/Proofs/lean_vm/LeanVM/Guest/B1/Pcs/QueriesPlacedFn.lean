/-
  LeanVM.Guest.B1.Pcs.QueriesPlacedFn

  `pcs_queries`, placed: the function on its loop, and the iteration's honest valuation.
-/

module

public import LeanVM.Guest.B1.Pcs.QueriesPlaced
public import LeanVM.Guest.B1.Pcs.QueriesComplete
import LeanVM.Guest.Memory.GuestWf

/-!
# `pcs_queries`, placed

The function allocates the `links` buffer, a record a path after the record whose windows pointer
is `0`, and enters the loop. The loop demands the records, which hold addresses inside its block,
so the function chooses the buffer's words after the loop's demand (`completeAt_flatDem`).

* `iterHonest_of`: the iteration's honest valuation, the relation level's `pqIterVal`;
* `QueriesIn L X A ews`: the layout holds what the walk reads of the function's caller;
* `main_tree`: the function's node pops the walk's entries and is exact;
* **`pcs_queries_placedD`**: the function is complete placed, returning `0`, by a tree that pops
  the walk's entries and is exact, within its frame, its buffer and the loop's words.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL spliceS)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanVM.Guest.B1.Digest (popSD flatND splice_flatND)
open LeanPcs

@[expose] public noncomputable section

variable {cert : FnId → V → ℕ}

/-! ## The iteration's honest valuation -/

/-- **The iteration's honest valuation is the relation level's frame**, at the slot, the tie's
number, the windows pointer, the fold and the leaf's pointer of path `j`. -/
theorem iterHonest_of {X : Lvl} {n : ℕ} (hn16 : n ≤ 2 ^ 16) (hw4 : X.w ≤ 4)
    (hslot : ∀ k < n, X.slots.getD k 0 < n)
    (hcode : ∀ k < n, (X.path k).tie.code < 3 + qw * X.w) : IterHonest X n := by
  intro j A P rd hj hlow
  obtain ⟨d, hd⟩ : ∃ d : PqIter, d = ⟨X.slots.getD j 0, (X.path j).tie.code, ptr (A.winsE j),
    X.folds.getD j 0, ptr (P.leafE j), 0⟩ := ⟨_, rfl⟩
  have hwκ : 3 + qw * X.w ≤ 2 ^ 16 := by rw [qw_eq]; omega
  have hds : d.slot < n := by rw [hd]; exact hslot j hj
  have hdt : d.tie < 3 + qw * X.w := by rw [hd]; exact hcode j hj
  have e : iterLoads X A P j = pqIterLoads (ptr A.linksE) (ptr A.queriesE) j d := by
    rw [hd]
    simp only [iterLoads, pqIterLoads, VerifySub.ptr_add]
  have hrec : pathRecPtr (ptr A.linksE) j = ptr (A.recE j) := by
    rw [pathRecPtr, Adr.recE, VerifySub.ptr_add]
  refine ⟨pqIterVal rd X.w n (ptr A.linksE) (ptr A.queriesE) (ptr A.eqwE)
      (ptr A.sqE * gen ^ winTabAt) (ptr A.capE) (ptr A.flagsE) j d, pqIterVal_params, ?_,
    fun hheld loop ↦ pqLoopT_holds hlow hn16 hwκ hw4 hj hds hdt (e ▸ hheld) trivial trivial
      fun _ ↦ trivial,
    pqIterVal_dispOk hdt hw4, ?_, ?_, ?_, ?_, ?_, ?_, pqIterVal_guard_ne hj (by omega),
    pqIterVal_next⟩
  · rw [e]
    exact pqLoopA_in hlow hn16 hwκ hw4 hds hdt trivial trivial
  · rw [pqIterVal_slot, hd]
  · rw [pqIterVal_tie, hd]
  · rw [pqIterVal_leafArgs.1, hd, VerifySub.ptr_add]
  · rw [pqIterVal_leaf, hd]
  · rw [pqIterVal_pathArgs.1, hrec, hd, pathArgs, VerifySub.ptr_add]
  · rw [pqIterVal_tied, hd]

/-! ## The function -/

theorem pqMain_notLoop : (pqNames.all fun f ↦ !coreProgram.loop f) = true := by decide +kernel

/-- The functions are no loops. -/
theorem pqMain_loop {base w : ℕ} (hb : base ≤ 1) (hw1 : 1 ≤ w) (hw4 : w ≤ 4) :
    coreProgram.loop (pqName base w) = false := by
  obtain ⟨hi, -⟩ := pqPlace_shape base hb w hw1 hw4
  have hlen : pqPlace base w < pqNames.length := hi
  have := List.all_eq_true.mp pqMain_notLoop (pqName base w) (by
    rw [pqName, List.getD_eq_getElem _ _ hlen]
    exact List.getElem_mem hlen)
  simpa using this

/-- The function's statements before its return are flat, with no branch and no dispatch. -/
theorem pqMainPre_flat (loop : FnId) : (pqMainPre loop).all Stmt.flat = true ∧
    (pqMainPre loop).all noLoadIte = true ∧ (pqMainPre loop).all flatND = true :=
  ⟨rfl, rfl, rfl⟩

theorem pqMainPre_allocSz (loop : FnId) :
    (pqMainPre loop).filterMap Main.Stmt.allocSz = [(pqmLinks, .inr (.n (pqmT + 4)))] := rfl

theorem pqMainPre_addrS (loop : FnId) : (pqMainPre loop).filterMap Main.Stmt.addrS = [] := rfl

theorem pqMainPre_calls (loop : FnId) (σ : Val) :
    flatCalls (pqMainPre loop) σ =
      [⟨loop, .n (pqmT + 11) :: pqMainRest, [], decide (σ (.n (pqmT + 10)) ≠ 0)⟩] := rfl

theorem pqMainPre_popSD (loop : FnId) : (pqMainPre loop).filterMap popSD = [none] := rfl

theorem pqMainT_pinned (loop : FnId) :
    Stmt.blockNextOk isComputed pinsInverse (pqMainT loop) = true := rfl

/-- A statement that is no dispatch. -/
def noDisp : Stmt → Bool
  | .dispatch .. => false
  | _ => true

theorem dispOk_of_noDisp {ss : List Stmt} (h : ss.all noDisp = true) (σ : Val) :
    ∀ s ∈ ss, DispOk σ s := fun s hs ↦ by
  have := List.all_eq_true.mp h s hs
  cases s <;> trivial

theorem pqMainPre_noDisp (loop : FnId) : (pqMainPre loop).all noDisp = true := rfl

/-- **The layout holds what the walk reads of the function's caller**: the tables and the eq
table's row; of every query its windows pointer, its mark and its fold; every path's windows; the
cap leaf and flag of every path whose tie reaches the cap. -/
structure QueriesIn (L : Main.Layout) (X : Lvl) (A : Adr) (ews : List E) : Prop where
  tabs : (A.sqE, expTabAllWords) ∈ L
  eqw : (A.eqwE, ews) ∈ L
  qwins : ∀ k < X.ws.length, SubRun L (A.queriesE + X.slots.getD k 0 + qWins) [ptr (A.winsE k)]
  qmark : ∀ k < X.ws.length, SubRun L (A.queriesE + X.slots.getD k 0 + qMark) [gen ^ k]
  qfold : ∀ k < X.ws.length, SubRun L (A.queriesE + X.slots.getD k 0 + qFold) [X.folds.getD k 0]
  wins : ∀ k < X.ws.length, SubRun L (A.winsE k) (winsWords X.w X.cd (X.path k).leafIndex)
  cap : ∀ k < X.ws.length, tieReaches (X.path k).tie →
    SubRun L (A.capE + 3 * capIdx X.w (X.path k).leafIndex)
      (digestOdd ((X.path k).nodes.getD (qw * X.w) default)) ∧
    SubRun L (A.flagsE + capIdx X.w (X.path k).leafIndex) [1]

/-- The function's caller's words with the first record hold what the loop reads from its first
iteration. -/
theorem QueriesIn.walkIn {L : Main.Layout} {X : Lvl} {A : Adr} {ews : List E}
    (h : QueriesIn L X A ews) (linksE : ℕ) (P : Pos) :
    WalkIn (L ++ [(linksE, List.replicate pcsRec 0)]) X { A with linksE := linksE } P ews 0 := by
  have hsub : ∀ q ∈ L, q ∈ L ++ [(linksE, List.replicate pcsRec 0)] :=
    fun q hq ↦ List.mem_append_left _ hq
  exact ⟨hsub _ h.tabs, hsub _ h.eqw,
    ⟨(linksE, List.replicate pcsRec 0), List.mem_append_right _ (List.mem_singleton_self _),
      recWins, rfl, ⟨List.replicate 3 0, rfl⟩⟩,
    fun k hk ↦ (h.qwins k hk).mono hsub, fun k hk ↦ (h.qmark k hk).mono hsub,
    fun k hk ↦ (h.qfold k hk).mono hsub, fun k hk ↦ (h.wins k hk).mono hsub,
    fun k hk hr ↦ ⟨((h.cap k hk hr).1).mono hsub, ((h.cap k hk hr).2).mono hsub⟩,
    fun k hk ↦ absurd hk (Nat.not_lt_zero k), fun k hk ↦ absurd hk (Nat.not_lt_zero k),
    fun k hk ↦ absurd hk (Nat.not_lt_zero k), fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩

/-- **The function's node pops the walk's entries and is exact at every node**, its loop's tree
so. -/
theorem main_tree {X : Lvl} {rd : Reader} {base w : ℕ} {fm : Fn} {F : FnId}
    (hfm : coreProgram.find? (pqName base w) = some fm) (hbm : fm.body = pqMainT F)
    {σ : Val} {sizes : List ℕ} {ks : List Tree} {args rets : List E}
    (hv : (Memory.Tree.node (pqName base w) σ sizes ks).Valid coreProgram rd args rets)
    (hg : σ (.n (pqmT + 10)) ≠ 0)
    (hK : KidsT (flatCalls (pqMainPre F) σ) [PopsExact (X.popsFrom 0) rd] ks) :
    PopsExact (X.popsFrom 0) rd (Memory.Tree.node (pqName base w) σ sizes ks) := by
  have hw : walk σ fm.body = .ret ((pqMainPre F).flatMap (flEvs σ)) [.n (pqmT + 12)] := by
    rw [hbm, pqMainT_eq]
    exact walk_flat σ _ _ (pqMainPre_flat F).1 (dispOk_of_noDisp (pqMainPre_noDisp F) σ)
  have hc : calls ((pqMainPre F).flatMap (flEvs σ)) =
      [⟨F, .n (pqmT + 11) :: pqMainRest, [], true⟩] := by
    have h0 : calls ((pqMainPre F).flatMap (flEvs σ)) = flatCalls (pqMainPre F) σ :=
      (flat_parts σ _ (pqMainPre_flat F).1).2.2.2.1
    rw [h0, pqMainPre_calls, decide_eq_true hg]
  have hK' := hK
  rw [pqMainPre_calls, decide_eq_true hg] at hK'
  have hv' := hv
  obtain ⟨fn', hf', -, es, vs, hwv, -, hes, hkv⟩ := hv'
  rw [hfm, Option.some.injEq] at hf'
  subst hf'
  rw [hw, Out.ret.injEq] at hwv
  obtain ⟨rfl, rfl⟩ := hwv
  rw [hc] at hkv
  obtain ⟨k0, rfl⟩ : ∃ a, ks = [a] := by
    rcases ks with _ | ⟨a, _ | ⟨b, _⟩⟩
    · exact hkv.elim
    · exact ⟨a, rfl⟩
    · exact hkv.2.2.elim
  obtain ⟨hT0, -⟩ := hK'
  have hpops : (Memory.Tree.node (pqName base w) σ sizes [k0]).pops coreProgram rd =
      k0.pops coreProgram rd ++ [] := by
    rw [Tree.pops_node hfm hw, splice_flatND _ (pqMainPre_flat F).2.2, pqMainPre_popSD]
    rfl
  refine ⟨?_, every_node_of_exact (Ts := [PopsExact (X.popsFrom 0) rd]) hfm hw
    (exact_of_pinned (by rw [hbm]; exact pqMainT_pinned _) hw hes rd) hv
    (by rw [hc]; exact le_rfl) (fun T hT t hTt ↦ ?_)
    (by
      have h0 : calls ((pqMainPre F).flatMap (flEvs σ)) = flatCalls (pqMainPre F) σ :=
        (flat_parts σ _ (pqMainPre_flat F).1).2.2.2.1
      rw [h0]
      exact hK)⟩
  · rw [hpops, List.append_nil]
    exact (hT0 rfl).1
  · rw [List.mem_singleton.mp hT] at hTt
    exact hTt.2

/-- **`pcs_queries` is complete, placed**: on a layout that holds what the walk reads of its
caller, the function on the cap's leaves, their flags, the eq table's row, the query records, the
tables and the count of queries returns `0`, by a tree that pops the walk's entries and is exact at
every node, within its frame, the `links` buffer, the loop's frames and each path's leaf and
`pcs_path` words. -/
theorem pcs_queries_placedD {X : Lvl} {n : ℕ} (hn : X.ws.length = n) (hn0 : 0 < n)
    (hn16 : n ≤ 2 ^ 16) (hw1 : 1 ≤ X.w) (hw4 : X.w ≤ 4)
    {ews : List E} {leafRun : List K → List E} {off : ℕ} {Bp : ℕ → ℕ} {Bmax : ℕ}
    (hleaf : LeafPlacedHyp cert X ews leafRun off)
    (hnode : ∀ k < X.ws.length,
      digestOdd ((X.path k).nodes.getD 0 default) <+: leafRun (X.path k).leaf)
    (hpath : PathPlacedHyp cert X Bp) (hBp : ∀ k < n, Bp k ≤ Bmax) (hiter : IterHonest X n)
    (hcode : ∀ k < X.ws.length, (X.path k).tie.code < 3 + 6 * X.w)
    (hruns : ∀ k < X.ws.length, X.runs k ≤ recWins) (A : Adr) (L : Main.Layout)
    (hL : QueriesIn L X A ews) :
    CompleteAtDTBR LeanVM.Guest.Deployed.fs cert 16 (queriesFn X.i X.w) L
      [ptr A.capE, ptr A.flagsE, ptr A.eqwE, ptr A.queriesE, ptr A.sqE * gen ^ winTabAt, gen ^ n]
      (Returns [0]) (PopsExact (X.popsFrom 0))
      (LeanVM.Guest.Deployed.fs (queriesFn X.i X.w) + pcsRec * (n + 1) +
        (n * (LeanVM.Guest.Deployed.fs (queriesLoopFn X.i X.w) +
            (LeanVM.Guest.Deployed.fs (leafFn X.i) + Bmax)) +
          LeanVM.Guest.Deployed.fs (tailKey (queriesLoopFn X.i X.w)))) := by
  obtain ⟨hqn, hln, -⟩ := pq_names X.i hw1 hw4
  obtain ⟨⟨fm, hfm, hpm, hbm⟩, -⟩ := pcsQueries_shape (levelBase_le X.i) hw1 hw4
  obtain ⟨Wl, hWl⟩ : ∃ Wl, Wl = n * (LeanVM.Guest.Deployed.fs (queriesLoopFn X.i X.w) +
      (LeanVM.Guest.Deployed.fs (leafFn X.i) + Bmax)) +
    LeanVM.Guest.Deployed.fs (tailKey (queriesLoopFn X.i X.w)) := ⟨_, rfl⟩
  rw [← hWl, hqn]
  have hD := completeAt_flatDem (fs := LeanVM.Guest.Deployed.fs) (cert := cert) hfm
    (pqMain_loop (levelBase_le X.i) hw1 hw4) 16 (fun _ ↦ L)
    [ptr A.capE, ptr A.flagsE, ptr A.eqwE, ptr A.queriesE, ptr A.sqE * gen ^ winTabAt, gen ^ n]
    (pre := pqMainPre (pqLoopName (levelBase X.i) X.w)) (vs := [.n (pqmT + 12)])
    (by rw [hbm]; exact pqMainT_eq _) (pqMainPre_flat _).1 (pqMainPre_flat _).2.1
    [pcsRec * (n + 1)] (fun _ _ ↦ []) (fun _ _ ↦ [])
    (fun _ _ q hq ↦ absurd hq List.not_mem_nil) (fun _ _ ↦ List.Pairwise.nil)
    (fun fp ↦ [⟨queriesLoopFn X.i X.w, true,
      fun _ ↦ loopArgs
          { A with linksE := fp + LeanVM.Guest.Deployed.fs (pqName (levelBase X.i) X.w) } n 0,
      fun _ ↦ L ++
          [(fp + LeanVM.Guest.Deployed.fs (pqName (levelBase X.i) X.w), List.replicate pcsRec 0)],
      fun ps ↦ LoopOut { A with linksE := fp + LeanVM.Guest.Deployed.fs (pqName (levelBase X.i) X.w)
          }
          n 0 (ps.getLastD 0)⟩])
    [Wl] Wl (PopsExact (X.popsFrom 0))
    (fun fp ↦ ⟨fun _ ps ↦ by
      rw [hWl]
      exact pq_loop hn hw1 hw4 hleaf hnode hpath hBp hiter hcode hruns _ (Nat.zero_add n) hn0
        ⟨fun _ ↦ 0, fun _ _ ↦ 0⟩ _
            (hL.walkIn (fp + LeanVM.Guest.Deployed.fs (pqName (levelBase X.i) X.w)) _), trivial⟩)
    (fun _ ↦ by simp [kidsDBound])
    (fun _ _ _ dems ↦ [List.replicate pcsRec 0 ++
      (((dems.getD 0 []).headD (0, [])).2).take (pcsRec * n)])
    (fun _ _ _ dems ↦ List.Forall₂.cons (by
      rw [List.length_append, List.length_replicate, List.length_take, Nat.mul_succ]
      have := Nat.min_le_left (pcsRec * n) (((dems.getD 0 []).headD (0, [])).2).length
      omega) List.Forall₂.nil)
    (fun _ _ _ _ ↦ [0]) (fun _ _ _ _ ↦ [])
    (fun _ rets Lout Ldem ↦ (rets = [0] ∧ Lout = []) ∧ Ldem = [])
    (fun _ _ _ σ ↦ σ (.n (pqmT + 10)) ≠ 0) ?_
  · have h2 := CompleteAtDem.toFBT (CompleteAtDem.monoN
      (B' := LeanVM.Guest.Deployed.fs (pqName (levelBase X.i) X.w) + pcsRec * (n + 1) + Wl) hD (by
          simp)
      fun rd t rets _ hv
      ⟨fp, fps, σ, ks, ht, hQ, hK⟩ ↦ by
        subst ht
        exact main_tree hfm hbm hv hQ hK)
    exact h2
  intro fp fps outs dems hfps hdems _ hok
  obtain ⟨p0, rfl⟩ : ∃ a, fps = [a] := by
    rcases fps with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp at hfps
    exact ⟨a, rfl⟩
  obtain ⟨d0, rfl⟩ : ∃ a, dems = [a] := by
    rcases dems with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp at hdems
    exact ⟨a, rfl⟩
  obtain ⟨o0, rfl⟩ : ∃ a, outs = [a] := by
    rcases outs with _ | ⟨a, _ | ⟨b, _⟩⟩
    · exact (show False from hok).elim
    · exact ⟨a, rfl⟩
    · exact (show _ ∧ False from hok).2.elim
  obtain ⟨h0, -⟩ := hok
  obtain ⟨ho1, ho2, W, hW, hd⟩ := h0 rfl
  refine ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun rd hlow _ hB hLin _ _ ↦ ?_⟩
  obtain ⟨A', hA'⟩ : ∃ A' : Adr, A' =
      { A with linksE := fp + LeanVM.Guest.Deployed.fs (pqName (levelBase X.i) X.w) } := ⟨_, rfl⟩
  have hrec0 : A'.recE 0 = fp + LeanVM.Guest.Deployed.fs (pqName (levelBase X.i) X.w) + pcsRec := by
    rw [hA', Adr.recE, Nat.zero_add, Nat.mul_one]
  rw [← hA'] at hd
  have hd' : d0 = [(fp + LeanVM.Guest.Deployed.fs (pqName (levelBase X.i) X.w) + pcsRec, W)] := by
    rw [hd, hrec0]
  have hWl' : W.length = pcsRec * n := by rw [hW, Nat.sub_zero]
  obtain ⟨Bf, hBf⟩ : ∃ Bf : Main.Layout, Bf =
      bufL (fp + LeanVM.Guest.Deployed.fs (pqName (levelBase X.i) X.w)) [pcsRec * (n + 1)]
      [List.replicate pcsRec 0 ++
        (((([d0] : List Main.Layout).getD 0 []).headD (0, [])).2).take (pcsRec * n)] := ⟨_, rfl⟩
  rw [← hBf] at hB ⊢
  have hBm :
      (fp + LeanVM.Guest.Deployed.fs (pqName (levelBase X.i) X.w),
        List.replicate pcsRec 0 ++ W) ∈ Bf := by
    rw [hBf, hd']
    show _ ∈
        [(fp + LeanVM.Guest.Deployed.fs (pqName (levelBase X.i) X.w), List.replicate pcsRec 0 ++
          W.take (pcsRec * n))]
    rw [List.take_of_length_le (by rw [hWl'])]
    exact List.mem_singleton_self _
  have sZero :
      SubRun Bf (fp + LeanVM.Guest.Deployed.fs (pqName (levelBase X.i) X.w))
          (List.replicate pcsRec 0) :=
    ⟨_, hBm, 0, rfl, List.prefix_append _ _⟩
  have sFirst : SubRun Bf (fp + LeanVM.Guest.Deployed.fs (pqName (levelBase X.i) X.w) + recWins) [0]
      :=
    sZero.sub (k := recWins) ⟨List.replicate 3 0, rfl⟩
  have sW : SubRun Bf (fp + LeanVM.Guest.Deployed.fs (pqName (levelBase X.i) X.w) + pcsRec) W :=
    ⟨_, hBm, pcsRec, rfl, by rw [List.drop_left' (List.length_replicate ..)]⟩
  obtain ⟨a1, i1, b1, c1⟩ := sFirst.loadAt hB (k := 0) (by simp)
      (e := fp + LeanVM.Guest.Deployed.fs (pqName (levelBase X.i) X.w)) (off := recWins) rfl
  refine ⟨?_, ⟨fun _ i hi ↦ ?_, trivial⟩,
    pqMainVal n (ptr A.capE) (ptr A.flagsE) (ptr A.eqwE) (ptr A.queriesE)
      (ptr A.sqE * gen ^ winTabAt) (ptr (fp + LeanVM.Guest.Deployed.fs (pqName (levelBase X.i)
          X.w))),
    by rw [hpm]; exact pqMainVal_params, dispOk_of_noDisp (pqMainPre_noDisp _) _,
    by
      rw [hbm]
      exact pqMainT_holds hn0 (fun x hx ↦ by
        rw [pqMainLoads, List.mem_singleton] at hx
        subst hx
        exact a1) trivial,
    by rw [pqMainPre_allocSz]; show [logG _] = _;
        rw [pqMainVal_size (by have h8 : pcsRec = 8 := rfl; rw [h8]; omega)],
    by rw [pqMainPre_allocSz]; show [_] = _; rw [pqMainVal_links]; rfl,
    fun q hq ↦ by rw [pqMainPre_addrS] at hq; exact absurd hq List.not_mem_nil,
    fun i hi ↦ absurd hi regionL_nil, ?_, ?_, pqMainVal_guard_ne hn0 (by omega)⟩
  · show MemL rd
      (((L ++ [(fp + LeanVM.Guest.Deployed.fs (pqName (levelBase X.i) X.w),
        List.replicate pcsRec 0)]) ++ d0) ++ [])
    rw [hd', List.append_nil]
    exact Main.memL_append.mpr ⟨Main.memL_append.mpr ⟨hLin,
      memL_cons.mpr ⟨sZero.reads hB, memL_nil⟩⟩, memL_cons.mpr ⟨sW.reads hB, memL_nil⟩⟩
  · have hi' :
      RegionL ((L ++
        [(fp + LeanVM.Guest.Deployed.fs (pqName (levelBase X.i) X.w),
          List.replicate pcsRec 0)]) ++ d0) i := hi
    rw [hd'] at hi'
    rcases regionL_append.mp hi' with hi' | hi'
    · rcases regionL_append.mp hi' with hi' | hi'
      · exact Or.inl (Or.inl hi')
      · rcases regionL_cons.mp hi' with ⟨a, b⟩ | hi'
        · exact Or.inl (Or.inr (Or.inr (Or.inr (sZero.region' a b))))
        · exact absurd hi' regionL_nil
    · rcases regionL_cons.mp hi' with ⟨a, b⟩ | hi'
      · exact Or.inl (Or.inr (Or.inr (Or.inr (sW.region' a b))))
      · exact absurd hi' regionL_nil
  · rw [pqMainPre_calls]
    exact ⟨hln.symm, decide_eq_true (pqMainVal_guard_ne hn0 (by omega)),
      fun _ ↦ ⟨pqMainVal_first, ho1.symm ▸ rfl⟩, trivial⟩
  · intro q hq
    rw [pqMainPre_loadS] at hq
    obtain rfl := List.mem_singleton.mp hq
    refine ⟨i1, ?_, Or.inr (Or.inr (Or.inr (Or.inl c1)))⟩
    rw [pqMainVal_links]
    exact b1

end
end LeanVM.Guest.B1.Pcs
