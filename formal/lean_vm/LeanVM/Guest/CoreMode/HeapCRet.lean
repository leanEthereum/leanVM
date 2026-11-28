/-
  LeanVM.Guest.CoreMode.HeapCRet

  What a heap certificate checks of a return's frame run cells and of the continuations it duplicates in each
  branch, for both heap checkers.
-/

module

public import LeanVM.Guest.CoreMode.HeapC
public import LeanVM.Guest.CoreMode.HeapCStmt
public import LeanVM.Guest.Memory.StaticSound

/-!
# Frame run cells at return, continuations in each branch

`faOk_spec`: the frame run cells a certificate guarantees at return (`HCert.fas`) are cells of a `frameAddr` among the
top-level atoms before the first `ret`, which are on every path that returns (`topAtoms_on_path`), so frame run
cells of the path (`fax_faw`). `walk_bodyC`: the body with the continuations `HCert.dups` lists copied into each
branch walks as the body.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Exec (Trie)
open LeanVM.Guest.Check (getF)

public section

/-- **A top-level atom before the first `ret` is on every path that returns.** -/
theorem topAtoms_on_path {σ : Val} : ∀ {body : List Stmt} {es : List Ev} {vs : List V},
    walk σ body = .ret es vs → ∀ a ∈ topAtoms body, Ev.atom a ∈ es
  | [], _, _, _, a, ha => by simp [topAtoms] at ha
  | s :: ss, es, vs, h, a, ha => by
    unfold topAtoms at ha
    cases hn : Memory.Stmt.noRet s with
    | false => rw [hn] at ha; simp at ha
    | true =>
      rw [hn, Bool.cond_true] at ha
      rw [walk] at h
      rcases walk1_noRet (σ := σ) s hn with ⟨es1, h1⟩ | h1
      · rw [h1] at h
        simp only [Out.seq] at h
        cases h2 : walk σ ss with
        | fall _ => rw [h2] at h; simp [Out.pre] at h
        | stuck => rw [h2] at h; simp [Out.pre] at h
        | ret es2 vs2 =>
          rw [h2] at h
          simp only [Out.pre, Out.ret.injEq] at h
          obtain ⟨rfl, -⟩ := h
          have ih := topAtoms_on_path h2 a
          cases s with
          | atom b =>
            simp only at ha
            rcases List.mem_cons.mp ha with rfl | ha
            · simp only [walk1, Out.fall.injEq] at h1
              subst h1
              exact List.mem_append_left _ List.mem_cons_self
            · exact List.mem_append_right _ (ih ha)
          | ite _ _ _ => exact List.mem_append_right _ (ih ha)
          | match_ _ _ => exact List.mem_append_right _ (ih ha)
          | call _ _ _ => exact List.mem_append_right _ (ih ha)
          | callIf _ _ _ => exact List.mem_append_right _ (ih ha)
          | dispatch _ _ _ _ => exact List.mem_append_right _ (ih ha)
          | ret _ => simp [Memory.Stmt.noRet] at hn
      · rw [h1] at h; simp [Out.seq] at h

theorem getF_keysT : ∀ (l : List ℕ) (t : Trie Unit) {k : ℕ}, (getF (keysT l t) k).isSome = true →
    k ∈ l ∨ (getF t k).isSome = true
  | [], _, _, h => Or.inr h
  | a :: l, t, k, h => by
    rw [keysT, Trie.seq_eq] at h
    rcases getF_keysT l _ h with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
      rcases Check.getF_setF hu with ⟨rfl, -⟩ | hu
      · exact Or.inl List.mem_cons_self
      · exact Or.inr (by rw [hu]; rfl)

/-- **The frame run cells a certificate guarantees at return**: each a cell of a `frameAddr` among the atoms,
its value defined by one of them, or past a nonempty run. -/
theorem faOk_spec {as : List Atom} {fas : List (ℕ × ℕ)} (h : faOk as (dstKeys as) fas = true) :
    ∀ p ∈ fas, (∃ run v, Atom.frameAddr (V.n p.1) run ∈ as ∧ run[p.2]? = some v ∧ ∃ a ∈ as, v ∈ atomDst a) ∨
      ∃ run, Atom.frameAddr (V.n p.1) run ∈ as ∧ run ≠ [] ∧ run.length ≤ p.2 := by
  intro p hp
  rw [faOk, Exec.listSeq_eq, List.all_eq_true] at h
  obtain ⟨⟨k, run⟩, hr, hfa⟩ := List.any_eq_true.mp (h p hp)
  obtain ⟨a, ha, hfr⟩ := List.mem_filterMap.mp hr
  simp only [Bool.and_eq_true, faCell, Bool.or_eq_true] at hfa
  obtain ⟨hk, hv⟩ := hfa
  have hk : k = p.1 := Nat.eq_of_beq_eq_true hk
  subst hk
  have ha : Atom.frameAddr (V.n p.1) run ∈ as := by
    cases a with
    | frameAddr q run' =>
      cases hqn : vnum q with
      | none => simp [frOf, hqn] at hfr
      | some k' =>
        simp only [frOf, hqn, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfr
        obtain ⟨rfl, rfl⟩ := hfr
        rwa [vnum_eq hqn] at ha
    | _ => simp [frOf] at hfr
  rcases hv with hv | hv
  · left
    cases hri : run[p.2]? with
    | none => rw [hri] at hv; cases hv
    | some v =>
      simp only [hri] at hv
      cases hvn : vnum v with
      | none => simp only [hvn] at hv; cases hv
      | some k' =>
        simp only [hvn] at hv
        rcases getF_keysT _ _ hv with hm | hm
        · obtain ⟨v', hv', hv'n⟩ := List.mem_filterMap.mp hm
          obtain ⟨a', ha', hva'⟩ := List.mem_flatMap.mp hv'
          refine ⟨run, v, ha, hri, a', ha', ?_⟩
          rw [vnum_eq hvn, ← vnum_eq hv'n]
          exact hva'
        · simp [getF_nil] at hm
  · right
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, Nat.ble_eq] at hv
    exact ⟨run, ha, hv.1, hv.2⟩

/-- No frame run cell guaranteed (`HCert.fas` empty), none among them. -/
theorem noFAX {H : HCert} (hn : H.fas = []) {σ : Val} {x : K} : ¬ FAX H σ x := by
  rintro ⟨p, hp, -⟩
  rw [hn] at hp
  cases hp

/-- The frame run cells the certificate guarantees at return are frame run cells of the path. -/
theorem fax_faw {σ : Val} {H : HCert} {f : Fn} {es : List Ev} {vs : List V}
    (hfa : faOk (topAtoms f.body) (dstKeys (topAtoms f.body)) H.fas = true) (hw : walk σ f.body = .ret es vs)
    {x : K} (h : FAX H σ x) : FAW σ H.fas es x := by
  obtain ⟨p, hp, rfl⟩ := h
  rcases faOk_spec hfa p hp with ⟨run, v, hfr, hv, a, ha, hva⟩ | ⟨run, hfr, hne, hle⟩
  · exact Or.inl ⟨V.n p.1, run, p.2, v, topAtoms_on_path hw _ hfr, hv, ⟨a, topAtoms_on_path hw _ ha, hva⟩, rfl⟩
  · exact Or.inr ⟨p.1, p.2, run, hp, topAtoms_on_path hw _ hfr, hne, hle, rfl⟩

theorem out_pre_seqC (es : List Ev) : ∀ (o k : Out), (o.pre es).seq k = (o.seq k).pre es
  | .fall es', k => by cases k <;> simp [Out.seq, Out.pre, List.append_assoc]
  | .ret es' vs, k => by simp [Out.seq, Out.pre]
  | .stuck, k => by simp [Out.seq, Out.pre]

theorem out_seq_nilC : ∀ (o : Out), o.seq (.fall []) = o
  | .fall es => by simp [Out.seq, Out.pre]
  | .ret _ _ => rfl
  | .stuck => rfl

/-- **The body the pass reads walks as the body**: an `ite`'s continuation in each branch is one walk. -/
theorem walk_dupB (σ : Val) (ds : List ℕ) : ∀ ss : List Stmt, walk σ (dupB ds ss) = walk σ ss
  | [] => rfl
  | s :: ss => by
    cases s with
    | ite c z n =>
      simp only [dupB]
      cases dupC ds c with
      | false => simp only [Bool.cond_false, walk, walk_dupB σ ds ss]
      | true =>
        simp only [Bool.cond_true, walk, walk1, walk_append, out_seq_nilC]
        rw [out_pre_seqC]
        split_ifs <;> rfl
    | atom a => simp only [dupB, walk, walk_dupB σ ds ss]
    | match_ x arms => simp only [dupB, walk, walk_dupB σ ds ss]
    | call g args rets => simp only [dupB, walk, walk_dupB σ ds ss]
    | callIf c g args => simp only [dupB, walk, walk_dupB σ ds ss]
    | dispatch x fs args rets => simp only [dupB, walk, walk_dupB σ ds ss]
    | ret vs => simp only [dupB, walk, walk_dupB σ ds ss]

theorem walk_bodyC (σ : Val) (ds : List ℕ) (ss : List Stmt) : walk σ (bodyC ds ss) = walk σ ss := by
  unfold bodyC
  cases ds.isEmpty
  · exact walk_dupB σ ds ss
  · rfl

end

end LeanVM.Guest.CoreMode
