/-
  LeanVM.Guest.B1.Pcs.LeafPlaced

  `pcs_leaf0` and `pcs_leaf1`, placed: the leaf's node run a call leaves, its pops and its
  exactness.
-/

module

public import LeanVM.Guest.B1.Pcs.RunLeaf
public import LeanVM.Guest.B1.Pcs.LeafComplete
import LeanVM.Guest.B2C.RunsFit
import LeanVM.Guest.Memory.LowDef
import LeanVM.Guest.Value.Tower

/-!
# A row's leaf, placed

A call of `pcs_leaf0` or `pcs_leaf1` on the eq table at `eqw` and the query record at `query`
hashes its hinted row, writes the row's fold in the record's fold cell and returns the address of
its last sponge state, which lies in its frame and whose first three words are the leaf's node.
Its callers read the node, so the state's thirteen words are the call's output layout.

* `LeafShape A hint P O N`: the closed facts of a leaf's body `A` the placed lemma reads: no
  `HeapBuf`, one witness hint into the cells `hint`, one run of thirteen cells from `O` whose
  address is the value `P`, loads through `eqw` below `N` and through `query` at the fold cell.
  `leaf0_shape`, `leaf1_shape`: the two bodies have it, by the kernel.
* `leafPops i row`: the call's pops, the row's `pcs_rows` entry.
* **`pcs_leaf_placedF`**: level `i`'s leaf function is complete placed at every frame pointer,
  within its frame, on the table's words `ws` and the fold cell holding `leafFoldW i row ws`: it
  returns the address of its run, which holds `leafRunW i row`, by a tree that pops the row and
  is exact.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest
open LeanVM.Guest.Memory LeanVM.Guest.B1 LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanPcs

@[expose] public section

/-! ## The bodies' shapes -/

/-- **The closed facts of a leaf's body `A`**: no `HeapBuf`, no witness hint into the heap, one
witness hint, of the row, into the cells `hint`; one run, of thirteen cells from the value `O`,
its address the value `P`; loads through the first parameter below `N` and through the second at
the fold cell. -/
structure LeafShape (A : List Stmt) (hint : List V) (P O N : ℕ) : Prop where
  noAlloc : (atomsOf A).all (fun a ↦ !atomAllocB a) = true
  noHeap : (atomsOf A).all (fun a ↦ !heapWitB a) = true
  wits : witsOf A = [("pcs_rows", hint)]
  addrs : addrsOf A = [(.n P, .n O)]
  runs : runsOf A = [(.n O, 13)]
  loads : (loadsOf A).all (fun q ↦ (q.1 == .n 0 && decide (q.2 < N)) ||
    (q.1 == .n 1 && q.2 == qFold)) = true

/-- `pcs_leaf0`'s body has a leaf's shape. -/
theorem leaf0_shape : LeafShape pcsLeaf0A ((List.range 64).map fun j ↦ .n (2 + j)) 439 235 64 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- `pcs_leaf1`'s body has a leaf's shape. -/
theorem leaf1_shape : LeafShape pcsLeaf1A ((List.range 48).map fun j ↦ .n (2 + j)) 436 168 32 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-! ## A leaf of that shape, placed -/

/-- **A function whose body has a leaf's shape is complete placed**, from a frame `val eqw query p`
that holds its arguments, the address `p` at `P` and at the returned value, the run's words `run`
from `O` and the words `pops` in the hinted cells, whose atoms hold where the table's words, the
fold and the run are in memory, and whose atoms are exact. -/
theorem leaf_placedF_of {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hpar : fn.params = pcsLeafParams) {A : List Stmt} {hint : List V} {P O N : ℕ}
    (hb : fn.body = A ⧺ [.ret [.n (P + 1)]]) (hA : AllAtoms A) (S : LeafShape A hint P O N)
    {ws run pops : List E} {fold : E} (hws : ws.length = N) (hrun : run.length = 13)
    (eqwE queryE : ℕ) (Lin : Main.Layout) (heqw : (eqwE, ws) ∈ Lin)
    (hq : (queryE + qFold, [fold]) ∈ Lin) (val : E → E → E → Val)
    (h0 : ∀ e q p, val e q p (.n 0) = e) (h1 : ∀ e q p, val e q p (.n 1) = q)
    (hP : ∀ e q p, val e q p (.n P) = p) (hD : ∀ e q p, val e q p (.n (P + 1)) = p)
    (hO : ∀ e q p c, c < 13 → val e q p (.n (O + c)) = run.getD c 0)
    (hH : ∀ e q p, hint.map (val e q p) = pops)
    (hon : ∀ (rd : Reader) e q p, WordsAt rd e ws → LoadHolds rd q qFold fold →
      (Atom.frameAddr (.n P) ((List.range 13).map fun c ↦ V.n (O + c))).Holds rd (val e q p) →
      ∀ a, Stmt.atom a ∈ A → a.Holds rd (val e q p))
    (hex : ∀ (rd : Reader) e q p, ∀ a, Stmt.atom a ∈ A → a.Exact rd (val e q p)) :
    CompleteAtFBT B2C.fs B2C.cert 16 f (fun _ ↦ Lin)
      [ofK (addressOfIndex eqwE), ofK (addressOfIndex queryE)]
      (fun fp rets Lout ↦ rets = [ofK (addressOfIndex (fp + B2C.cert f (.n O)))] ∧
        Lout = [(fp + B2C.cert f (.n O), run)])
      (PopsExact [("pcs_rows", pops)]) (B2C.fs f) := by
  have hrunA : ∃ a, Stmt.atom a ∈ A ∧ atomRun? a = some (V.n O, 13) :=
    exists_of_mem_runsOf (by rw [S.runs]; exact List.mem_singleton_self _)
  have hfit : B2C.cert f (.n O) + 13 ≤ B2C.fs f := by
    obtain ⟨a, ha, hra⟩ := hrunA
    cases a with
    | frameAddr p rn =>
      cases rn with
      | nil => cases hra
      | cons r rs =>
        simp only [atomRun?, Option.some.injEq, Prod.mk.injEq] at hra
        obtain ⟨rfl, hl⟩ := hra
        have := B2C.runsFit f fn hf p (.n O) rs (Lift.mem_blockAtoms (by
          rw [hb]
          exact List.mem_append_left _ ha))
        omega
    | _ => cases hra
  refine runLeaf_placedF hf hb hA (fun a ha ↦ noAlloc_of_all S.noAlloc ha) hrunA hfit hrun
    fun fp rd _ hLo hLi ↦ ?_
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = val (ofK (addressOfIndex eqwE)) (ofK (addressOfIndex queryE))
    (ofK (addressOfIndex (fp + B2C.cert f (.n O)))) := ⟨_, rfl⟩
  have hRun := hLo (fp + B2C.cert f (.n O), run) (List.mem_singleton_self _)
  have hEq := hLi (eqwE, ws) heqw
  have hFo := hLi (queryE + qFold, [fold]) hq
  have hW : WordsAt rd (ofK (addressOfIndex eqwE)) ws := fun c hc ↦ by
    rw [List.getD_eq_getElem _ _ hc]
    exact hEq c hc
  have hFold : LoadHolds rd (ofK (addressOfIndex queryE)) qFold fold := by
    have h := (hFo 0 (by simp)).2
    rw [Main.addr_ofK, Nat.add_zero] at h
    exact ⟨ofK_isInK _, by rw [Main.addr_ofK]; exact h⟩
  have hF : (Atom.frameAddr (.n P) ((List.range 13).map fun c ↦ V.n (O + c))).Holds rd σ := by
    refine ⟨by rw [hσ, hP]; exact ofK_isInK _, fun c hc w hw ↦ ?_⟩
    have hc13 : c < 13 := by simpa using hc
    have hcr : c < run.length := by rw [hrun]; exact hc13
    rw [hσ, hP] at hw
    rw [Option.some.inj (hw.symm.trans (hRun c hcr).2), List.getElem_map, List.getElem_range,
      hσ, hO _ _ _ c hc13, List.getD_eq_getElem _ _ hcr]
  refine ⟨σ, ?_, ?_, hσ ▸ hon rd _ _ _ hW hFold (hσ ▸ hF), fun a ha q hq' ↦ ?_,
    fun a ha q hq' ↦ ?_, ?_, hσ ▸ hex rd _ _ _⟩
  · rw [hpar, hσ]
    show [val _ _ _ (.n 0), val _ _ _ (.n 1)] = _
    rw [h0, h1]
  · rw [hσ]
    show [val _ _ _ (.n (P + 1))] = _
    rw [hD]
  · have hm := mem_addrsOf ha hq'
    rw [S.addrs, List.mem_singleton] at hm
    subst hm
    rw [hσ]
    exact hP _ _ _
  · have hm := List.all_eq_true.mp S.loads q (mem_loadsOf ha hq')
    obtain ⟨v, off⟩ := q
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
    rcases hm with ⟨rfl, hoff⟩ | ⟨rfl, rfl⟩
    · refine ⟨eqwE + off, ?_, (eqwE, ws), heqw, Nat.le_add_right _ _, ?_⟩
      · show (σ (.n 0)).limb 0 * addressOfIndex off = _
        rw [hσ, h0]
        exact Main.addr_ofK _ _
      · show eqwE + off < eqwE + ws.length
        omega
    · refine ⟨queryE + qFold, ?_, (queryE + qFold, [fold]), hq, le_rfl, ?_⟩
      · show (σ (.n 1)).limb 0 * addressOfIndex qFold = _
        rw [hσ, h1]
        exact Main.addr_ofK _ _
      · show queryE + qFold < queryE + qFold + 1
        omega
  · rw [popsOf_of_wits rd σ S.noHeap, S.wits, hσ]
    show [("pcs_rows", hint.map (val _ _ _))] = _
    rw [hH]

/-! ## The functions, placed -/

/-- **A leaf's pops**: the row's `pcs_rows` entry, `64` words at level `0`, `48` cells later. -/
def leafPops (i : ℕ) (row : List K) : List Pop :=
  [("pcs_rows", LeanVM.Guest.Prover.leafCells (decide (i = 0)) row)]

/-- **The leaf's address atom holds at the honest frame**, on a memory that holds the run's words
behind the address: `pcs_leaf_rel`'s hypothesis. -/
theorem leafAddr_of_readsAt {rd : Reader} {i : ℕ} {eqw query p : E} {row : List K} {ws : List E}
    (h : ReadsAt rd p (leafRunW i row)) (hp : IsInK p) :
    (Atom.frameAddr (.n (leafAddrV i)) ((List.range 13).map fun c ↦ V.n (leafOut i + c))).Holds rd
      (leafVal i eqw query p row ws) := by
  have hrun : (leafRunW i row).length = 13 := by simp [leafRunW]
  refine ⟨by rw [leafVal_addr]; exact hp, fun c hc w hw ↦ ?_⟩
  have hc13 : c < 13 := by simpa using hc
  have hcr : c < (leafRunW i row).length := by rw [hrun]; exact hc13
  rw [leafVal_addr] at hw
  rw [Option.some.inj (hw.symm.trans (h c hcr).2), List.getElem_map, List.getElem_range,
    leafVal_run hc13, List.getD_eq_getElem _ _ hcr]

/-- **Level `i`'s leaf function, placed**: on the eq table's words `ws` at `eqwE` and the fold
cell of the record at `queryE`, which holds the row's fold against `ws`. -/
theorem pcs_leaf_placedF (i : ℕ) {row : List K}
    (hrow : row.length = rowLen (levelBase i) (levelFolds i)) {ws : List E}
    (hws : ws.length = 2 ^ levelFolds i) (eqwE queryE : ℕ) (Lin : Main.Layout)
    (heqw : (eqwE, ws) ∈ Lin) (hq : (queryE + qFold, [leafFoldW i row ws]) ∈ Lin) :
    CompleteAtFBT B2C.fs B2C.cert 16 (leafFn i) (fun _ ↦ Lin)
      [ofK (addressOfIndex eqwE), ofK (addressOfIndex queryE)]
      (fun fp rets Lout ↦
        rets = [ofK (addressOfIndex (fp + B2C.cert (leafFn i) (.n (leafOut i))))] ∧
        Lout = [(fp + B2C.cert (leafFn i) (.n (leafOut i)), leafRunW i row)])
      (PopsExact (leafPops i row)) (B2C.fs (leafFn i)) := by
  have hrun : (leafRunW i row).length = 13 := by simp [leafRunW]
  rcases i with _ | i
  · obtain ⟨fn, hf, hp, hb⟩ := pcs_leaf_fn (i := 0) (by decide)
    exact leaf_placedF_of (f := leafFn 0) hf hp (A := pcsLeaf0A) (by rw [hb]; rfl) pcsLeaf0A_atoms
      leaf0_shape (hws.trans (by decide)) hrun eqwE queryE Lin heqw hq
      (fun e q p ↦ leafVal 0 e q p row ws) (fun _ _ _ ↦ leafVal_eqw) (fun _ _ _ ↦ leafVal_query)
      (fun _ _ _ ↦ leafVal_addr) (fun _ _ _ ↦ leafVal_ret) (fun _ _ _ _ hc ↦ leafVal_run hc)
      (fun _ _ _ ↦ leafVal_hint hrow) (fun _ _ _ _ hW hFo hF ↦ leafA_honest hrow hws hW hFo hF)
      (fun _ _ _ _ ↦ leafA_exact hrow)
  · obtain ⟨fn, hf, hp, hb⟩ := pcs_leaf_fn (i := 1) (by decide)
    have eF : leafFn (i + 1) = pcsLeafNames.getD 1 0 := by
      rw [leafFn, ite_eq_right (Nat.succ_ne_zero i)]
      rfl
    have eL : levelFolds (i + 1) = pcsFold := by
      rw [levelFolds, ite_eq_right (Nat.succ_ne_zero i)]
    have hP' : ∀ e q p, leafVal (i + 1) e q p row ws (.n 436) = p := fun e q p ↦ by
      have h := leafVal_addr (i := i + 1) (eqw := e) (query := q) (p := p) (row := row) (ws := ws)
      rwa [leafAddrV_succ] at h
    have hD' : ∀ e q p, leafVal (i + 1) e q p row ws (.n (436 + 1)) = p := fun e q p ↦ by
      have h := leafVal_ret (i := i + 1) (eqw := e) (query := q) (p := p) (row := row) (ws := ws)
      rwa [leafAddrV_succ] at h
    have hO' : ∀ e q p c, c < 13 → leafVal (i + 1) e q p row ws (.n (168 + c)) =
        (leafRunW (i + 1) row).getD c 0 := fun e q p c hc ↦ by
      have h := leafVal_run (i := i + 1) (eqw := e) (query := q) (p := p) (row := row) (ws := ws) hc
      rwa [leafOut_succ] at h
    have hH' : ∀ e q p, ((List.range 48).map fun j ↦ V.n (2 + j)).map
        (leafVal (i + 1) e q p row ws) =
          LeanVM.Guest.Prover.leafCells (decide (i + 1 = 0)) row := fun e q p ↦ by
      have h := leafVal_hint (i := i + 1) (eqw := e) (query := q) (p := p) (ws := ws) hrow
      rwa [leafHintVs, ite_eq_right (Nat.succ_ne_zero i)] at h
    have hon' : ∀ (rd : Reader) e q p, WordsAt rd e ws →
        LoadHolds rd q qFold (leafFoldW (i + 1) row ws) →
        (Atom.frameAddr (.n 436) ((List.range 13).map fun c ↦ V.n (168 + c))).Holds rd
          (leafVal (i + 1) e q p row ws) →
        ∀ a, Stmt.atom a ∈ pcsLeaf1A → a.Holds rd (leafVal (i + 1) e q p row ws) :=
      fun rd e q p hW hFo hF ↦ by
        have h := leafA_honest (i := i + 1) (rd := rd) (eqw := e) (query := q) (p := p) hrow hws hW
          hFo (by rw [leafAddrV_succ, leafOut_succ]; exact hF)
        rwa [leafA_succ] at h
    have hex' : ∀ (rd : Reader) e q p, ∀ a, Stmt.atom a ∈ pcsLeaf1A →
        a.Exact rd (leafVal (i + 1) e q p row ws) := fun rd e q p ↦ by
      have h := leafA_exact (i := i + 1) (rd := rd) (eqw := e) (query := q) (p := p) (ws := ws) hrow
      rwa [leafA_succ] at h
    rw [eF, leafOut_succ]
    exact leaf_placedF_of (f := pcsLeafNames.getD 1 0) hf hp (A := pcsLeaf1A) (by rw [hb]; rfl)
      pcsLeaf1A_atoms leaf1_shape (hws.trans (by rw [eL]; rfl)) hrun eqwE queryE Lin heqw hq
      (fun e q p ↦ leafVal (i + 1) e q p row ws) (fun _ _ _ ↦ leafVal_eqw)
      (fun _ _ _ ↦ leafVal_query) hP' hD' hO' hH' hon' hex'

end
end LeanVM.Guest.B1.Pcs
