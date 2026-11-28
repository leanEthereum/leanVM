/-
  LeanVM.Compiler.Complete.ReserveAlloc

  The bump allocator's facts the reservations need: every instance's block and its other words
  end by the end of the allocation, the instances inherit a property of the tree closed under
  callees, a loop helper's run reserves its iterations' frames and its phantom's, and a path's
  `HeapBuf` pointers and sizes are those of its `HeapBuf` hints.
-/

module

public import LeanVM.Compiler.Complete.ExecSpec

/-!
# The allocator's facts for the reservations

* `insts_end`: an instance of a subtree at `p = (fp, c)` has its block and its other words before
  the subtree's end `c + (total - block)`; for the honest instances (`honest_end`), before the
  allocation's end `T.total`.
* `insts_closed`: a property of the tree that callees inherit holds of every instance's tree.
* `block_chain`: the block of a run of loop helper `f` of `L` iterations (`chainLen`) is `L` frames
  of `f` and the frame of its phantom.
* `allocDsts_bufHints`, `allocs_bufHints`: a path's `HeapBuf` pointers and sizes are its
  `HeapBuf` hints' (`bufHints`).
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory

@[expose] public section

variable {fs : String → ℕ} {lp : String → Bool} {H : Memory.Inst → ℕ → E × E}

/-! ## The end of an instance -/

/-- **The callees' ends**: a callee's end is at most its caller's. -/
theorem kidPos_end {p : ℕ × ℕ} {f : String} {bufs : List ℕ} {ns : List (ℕ × ℕ)}
    (hns : ∀ s ∈ ns, s.2 ≤ s.1) :
    ∀ q ∈ ns.zip (kidPos fs lp p f bufs ns), q.2.2 + (q.1.1 - q.1.2) ≤
      p.2 + (fs f + (ns.map Prod.fst).sum + bufs.sum - nodeBlock fs lp f ns) := by
  intro q hq
  unfold nodeBlock
  by_cases hl : lp f = true ∧ ns ≠ []
  · obtain ⟨hl, hne⟩ := hl
    obtain ⟨l, b, rfl⟩ := (List.eq_nil_or_concat ns).resolve_left hne
    rw [List.concat_eq_append] at hq hns ⊢
    have hb := hns b (by simp)
    have hlb : lastBlock (l ++ [b]) = b.2 := by simp [lastBlock]
    rw [kidPos_loop hl, List.zip_append length_basesC.symm, List.mem_append] at hq
    simp only [hl, ↓reduceIte, hlb, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil]
    rcases hq with hq | hq
    · obtain ⟨h1, -, h3⟩ := basesC_zip hq
      have hq1 := hns q.1 (List.mem_append_left _ (List.of_mem_zip hq).1)
      omega
    · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hq
      subst hq
      simp only
      omega
  · have hl' : lp f = false ∨ ns = [] := by
      by_cases h : lp f = true
      · exact Or.inr (by simpa using fun h' => hl ⟨h, h'⟩)
      · exact Or.inl (by simpa using h)
    have hb : (if lp f = true then lastBlock ns else 0) = 0 := by
      rcases hl' with h | rfl
      · simp [h]
      · simp [lastBlock]
    rw [kidPos_not_loop' hl'] at hq
    rw [hb]
    obtain ⟨h1, -, h3⟩ := basesC_zip hq
    have hq1 := hns q.1 (List.of_mem_zip hq).1
    omega

mutual
/-- **Every instance ends by its subtree's end**: its block from its frame, its other words from
its cursor. -/
theorem insts_end : ∀ (t : Tree) (p : ℕ × ℕ) (hdr : E × E), p.1 + t.block fs lp ≤ p.2 →
    ∀ I ∈ t.insts fs lp H p hdr, I.fp + I.t.block fs lp ≤ p.2 + (t.total fs - t.block fs lp) ∧
      I.cur + (I.t.total fs - I.t.block fs lp) ≤ p.2 + (t.total fs - t.block fs lp)
  | .node f σ bufs kids, p, hdr, hp, I, hI => by
      rw [insts_node, List.mem_cons] at hI
      rcases hI with rfl | hI
      · exact ⟨by simp only; omega, le_rfl⟩
      · have hp' := hp
        rw [block_node] at hp'
        obtain ⟨q, hq, h1, h2⟩ := instsKids_end kids _ _ 0
          (fun q hq => (kidPos_regions (bufs := bufs) (sz_le kids) hp' q hq).1) I hI
        have he := kidPos_end (fs := fs) (lp := lp) (p := p) (f := f) (bufs := bufs)
          (sz_le kids) q hq
        rw [sum_map_sz, ← block_node, ← total_node] at he
        exact ⟨h1.trans he, h2.trans he⟩
  | .phantom f σ, p, hdr, hp, I, hI => by
      rw [insts_phantom, List.mem_singleton] at hI
      subst hI
      exact ⟨by simp only; omega, by simp only; omega⟩

/-- `insts_end` for the callees at `ps`: every instance ends by its callee's end. -/
theorem instsKids_end : ∀ (ks : List Tree) (ps : List (ℕ × ℕ)) (I : Memory.Inst) (j : ℕ),
    (∀ q ∈ (ks.map (Tree.sz fs lp)).zip ps, q.2.1 + q.1.2 ≤ q.2.2) →
    ∀ J ∈ Tree.instsKids fs lp H I j ps ks, ∃ q ∈ (ks.map (Tree.sz fs lp)).zip ps,
      J.fp + J.t.block fs lp ≤ q.2.2 + (q.1.1 - q.1.2) ∧
        J.cur + (J.t.total fs - J.t.block fs lp) ≤ q.2.2 + (q.1.1 - q.1.2)
  | [], _, _, _, _, J, hJ => by rw [instsKids_nil] at hJ; exact (List.not_mem_nil hJ).elim
  | _ :: _, [], _, _, _, J, hJ => by
      rw [instsKids_nil_left] at hJ; exact (List.not_mem_nil hJ).elim
  | k :: ks, p :: ps, I, j, hps, J, hJ => by
      rw [instsKids_cons, List.mem_append] at hJ
      have hps := zip_cons_hps hps
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, exists_eq_or_imp]
      rcases hJ with hJ | hJ
      · exact Or.inl (insts_end k _ _ hps.1 J hJ)
      · exact Or.inr (instsKids_end ks ps I (j + 1) hps.2 J hJ)
end

/-- **An honest instance ends by the allocation's end**: its block from its frame, its other
words from its cursor. -/
theorem honest_end {P : Core.Program} {hdr : E × E} {T : Tree} {I : Memory.Inst}
    (hI : I ∈ honestInsts P fs H hdr T) :
    I.fp + I.t.block fs P.loop ≤ T.total fs ∧
      I.cur + (I.t.total fs - I.t.block fs P.loop) ≤ T.total fs := by
  have h := insts_end T (0, T.block fs P.loop) hdr (by simp) I hI
  have := block_le_total (fs := fs) (lp := P.loop) T
  simp only at h
  omega

/-! ## Properties the instances inherit -/

mutual
/-- **A property callees inherit holds of every instance.** -/
theorem insts_closed (Q : Tree → Prop)
    (hQ : ∀ f σ bufs kids, Q (.node f σ bufs kids) → ∀ k ∈ kids, Q k) :
    ∀ (t : Tree) (p : ℕ × ℕ) (hdr : E × E), Q t → ∀ I ∈ t.insts fs lp H p hdr, Q I.t
  | .node f σ bufs kids, p, hdr, ht, I, hI => by
      rw [insts_node, List.mem_cons] at hI
      rcases hI with rfl | hI
      · exact ht
      · exact instsKids_closed Q hQ kids _ _ 0 (hQ f σ bufs kids ht) I hI
  | .phantom f σ, p, hdr, ht, I, hI => by
      rw [insts_phantom, List.mem_singleton] at hI
      subst hI
      exact ht

/-- `insts_closed` for the callees. -/
theorem instsKids_closed (Q : Tree → Prop)
    (hQ : ∀ f σ bufs kids, Q (.node f σ bufs kids) → ∀ k ∈ kids, Q k) :
    ∀ (ks : List Tree) (ps : List (ℕ × ℕ)) (I : Memory.Inst) (j : ℕ), (∀ k ∈ ks, Q k) →
      ∀ J ∈ Tree.instsKids fs lp H I j ps ks, Q J.t
  | [], _, _, _, _, J, hJ => by rw [instsKids_nil] at hJ; exact (List.not_mem_nil hJ).elim
  | _ :: _, [], _, _, _, J, hJ => by
      rw [instsKids_nil_left] at hJ; exact (List.not_mem_nil hJ).elim
  | k :: ks, p :: ps, I, j, hks, J, hJ => by
      rw [instsKids_cons, List.mem_append] at hJ
      rcases hJ with hJ | hJ
      · exact insts_closed Q hQ k _ _ (hks k List.mem_cons_self) J hJ
      · exact instsKids_closed Q hQ ks ps I (j + 1)
          (fun k' hk' => hks k' (List.mem_cons_of_mem _ hk')) J hJ
end

theorem bufsOkKids_mem {P : Core.Program} :
    ∀ {ks : List Tree}, Tree.BufsOkKids P ks → ∀ k ∈ ks, k.BufsOk P
  | [], _, _, h => (List.not_mem_nil h).elim
  | k :: ks, h, k', hk' => by
      rw [Tree.BufsOkKids] at h
      rcases List.mem_cons.mp hk' with rfl | hk'
      · exact h.1
      · exact bufsOkKids_mem h.2 k' hk'

/-- **Every honest instance's `HeapBuf`s are its path's.** -/
theorem honest_bufsOk {P : Core.Program} {hdr : E × E} {T : Tree} (hT : T.BufsOk P)
    {I : Memory.Inst}
    (hI : I ∈ honestInsts P fs H hdr T) : I.t.BufsOk P :=
  insts_closed (fun t => t.BufsOk P) (fun f σ bufs kids h => by
      rw [Tree.BufsOk] at h
      exact bufsOkKids_mem h.2) T _ hdr hT I hI

/-! ## A loop's run -/

mutual
/-- **The block of a loop's run**: `L` frames of the loop helper `f`, then its phantom's. -/
theorem block_chain {f : String} (hl : lp f = true) :
    ∀ (t : Tree) (L : ℕ), chainLen f t = some L → t.block fs lp = fs f * L + fs (tailKey f)
  | .node f' σ bufs kids, L, h => by
      rw [chainLen] at h
      by_cases hf : f' = f
      · rw [ite_eq_left hf] at h
        rcases hc : chainLenLast f kids with _ | L'
        · rw [hc] at h; cases h
        · rw [hc, Option.map_some, Option.some.injEq] at h
          subst h hf
          rw [Tree.block, ite_eq_left hl, blockLast_chain hl kids L' hc]
          ring
      · rw [ite_eq_right hf] at h; cases h
  | .phantom f' σ, L, h => by
      rw [chainLen] at h
      by_cases hf : f' = f
      · rw [ite_eq_left hf, Option.some.injEq] at h
        subst h hf
        rw [Tree.block]
        simp
      · rw [ite_eq_right hf] at h; cases h

/-- `block_chain` of the last of a list of subtrees. -/
theorem blockLast_chain {f : String} (hl : lp f = true) :
    ∀ (ks : List Tree) (L : ℕ), chainLenLast f ks = some L →
      Tree.blockLast fs lp ks = fs f * L + fs (tailKey f)
  | [], _, h => by rw [chainLenLast] at h; cases h
  | [k], L, h => by
      rw [chainLenLast] at h
      rw [Tree.blockLast]
      exact block_chain hl k L h
  | _ :: k :: ks, L, h => by
      rw [chainLenLast] at h
      rw [Tree.blockLast]
      exact blockLast_chain hl (k :: ks) L h
end

/-! ## A path's `HeapBuf`s -/

/-- A `HeapBuf` hint's pointer. -/
def bufDst : Core.Hint → V
  | .alloc d _ => d
  | .allocDyn d _ => d
  | _ => default

/-- A `HeapBuf` hint's size under `σ`: its constant, or the exponent of its size word. -/
noncomputable def bufSize (σ : Val) : Core.Hint → ℕ
  | .alloc _ n => n
  | .allocDyn _ s => logG (σ s)
  | _ => 0

/-- The `HeapBuf` hint of an event. -/
def bufHint? (e : Ev) : Option Core.Hint :=
  match e with
  | .atom (.hint h) => if isHeapBufB h then some h else none
  | _ => none

theorem bufHints_eq (es : List Ev) : bufHints es = es.filterMap bufHint? := rfl

theorem allocDst?_eq (e : Ev) : Ev.allocDst? e = (bufHint? e).map bufDst := by
  rcases e with a | _ | _ | _
  · cases a with
    | hint h => cases h <;> rfl
    | _ => rfl
  all_goals rfl

theorem alloc?_eq (σ : Val) (e : Ev) : Ev.alloc? σ e = (bufHint? e).map (bufSize σ) := by
  rcases e with a | _ | _ | _
  · cases a with
    | hint h => cases h <;> rfl
    | _ => rfl
  all_goals rfl

/-- **A path's `HeapBuf` pointers** are its `HeapBuf` hints'. -/
theorem allocDsts_bufHints (es : List Ev) : allocDsts es = (bufHints es).map bufDst := by
  rw [bufHints_eq, List.map_filterMap, allocDsts]
  exact List.filterMap_congr fun e _ => allocDst?_eq e

/-- **A path's `HeapBuf` sizes** are its `HeapBuf` hints'. -/
theorem allocs_bufHints (σ : Val) (es : List Ev) : allocs σ es = (bufHints es).map (bufSize σ) := by
  rw [bufHints_eq, List.map_filterMap, allocs]
  exact List.filterMap_congr fun e _ => alloc?_eq σ e

end
end LeanVM.Compiler.Complete
