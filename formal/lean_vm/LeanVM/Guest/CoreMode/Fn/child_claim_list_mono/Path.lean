/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.Path

  A block's path down nested branches: the atoms it passes, and the branches a call forces.
-/

module

public import LeanVM.Guest.Memory.SizeTotal
public import LeanVM.Guest.Memory.Static
public import LeanVM.Guest.CoreMode.Fam.Down
import LeanVM.Guest.Memory.StaticSound

/-!
# Paths down branches

A path `p` names, at each level, the first `ite` on a value `x` and the branch taken (`true`: `x ≠ 0`)
(`pathFind`). `pathAtoms ss p`: the top-level atoms before each step's `ite`, and at the last level
those before the first statement that may return; on a block's path that is not stuck, with the
branches `p` names taken (`Taken`), each is an event (`pathAtoms_evs`). `onlyPath f ss p`: at each
level `f` is called by no statement but the step's `ite`, and not in its other branch; so a call of
`f` on the block's path takes the branches `p` names (`onlyPath_taken`), and lies on the last block's
path.
-/

namespace LeanVM.Guest.Res

open LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- A block's top-level atoms. -/
def blockAtoms (ss : List Stmt) : List Atom := ss.filterMap fun | .atom a => some a | _ => none

/-- An `ite` on `x`. -/
def isIteOn (x : V) : Stmt → Bool
  | .ite c _ _ => decide (c = x)
  | _ => false

/-- The `ite` at `i`, after statements that do not return. -/
def pathFindAt (ss : List Stmt) (i : ℕ) : Option (List Stmt × List Stmt × List Stmt × List Stmt) :=
  match ss[i]? with
  | some (.ite _ z n) => if Stmt.noRetListS (ss.take i) then some (ss.take i, z, n, ss.drop (i + 1)) else none
  | _ => none

/-- **The first `ite` on `x`**, after statements that do not return: those statements, its branches, and
the statements after it. -/
def pathFind (ss : List Stmt) (x : V) : Option (List Stmt × List Stmt × List Stmt × List Stmt) :=
  pathFindAt ss (ss.findIdx (isIteOn x))

/-- **The atoms a path passes**: before each step's `ite`, and at the last level before the first
statement that may return. -/
def pathAtoms : List Stmt → List (V × Bool) → List Atom
  | ss, [] => blockAtoms (ss.takeWhile Stmt.noRet)
  | ss, (x, br) :: p => match pathFind ss x with
    | some (pre, z, n, _) => blockAtoms pre ++ pathAtoms (if br then n else z) p
    | none => []

/-- **Calls `P` holds of are made only down the path**: at each level at no site but in the step's `ite`,
and not in its other branch. -/
noncomputable def onlyPath (P : FnId → List V → Bool) : List Stmt → List (V × Bool) → Bool
  | _, [] => true
  | ss, (x, br) :: p => match pathFind ss x with
    | some (pre, z, n, post) => sitesB (fun g a _ => !P g a) pre && sitesB (fun g a _ => !P g a) post &&
        sitesB (fun g a _ => !P g a) (if br then z else n) && onlyPath P (if br then n else z) p
    | none => false

/-- The block a path ends in. -/
def pathEnd : List Stmt → List (V × Bool) → List Stmt
  | ss, [] => ss
  | ss, (x, br) :: p => match pathFind ss x with
    | some (_, z, n, _) => pathEnd (if br then n else z) p
    | none => []

/-- The branches a path names are taken: `x ≠ 0` exactly at `true`. -/
def Taken (σ : Val) (p : List (V × Bool)) : Prop := ∀ s ∈ p, (σ s.1 ≠ 0 ↔ s.2 = true)

variable {σ : Val}

theorem pathFind_spec {ss : List Stmt} {x : V} {pre z n post : List Stmt}
    (h : pathFind ss x = some (pre, z, n, post)) :
    ss = pre ++ .ite x z n :: post ∧ Stmt.noRetListS pre = true := by
  unfold pathFind pathFindAt at h
  generalize hi : ss.findIdx (isIteOn x) = i at h
  cases hs : ss[i]? with
  | none => rw [hs] at h; cases h
  | some s =>
    rw [hs] at h
    cases s with
    | ite c z' n' =>
      dsimp only at h
      by_cases hn : Stmt.noRetListS (ss.take i) = true
      · rw [ite_eq_left hn] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ : ss.take i = pre ∧ z' = z ∧ n' = n ∧ ss.drop (i + 1) = post := by
          simpa using h
        obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hs
        have hc : isIteOn x ss[ss.findIdx (isIteOn x)] = true := List.findIdx_getElem (w := by omega)
        simp only [hi, he, isIteOn, decide_eq_true_eq] at hc
        subst hc
        refine ⟨?_, hn⟩
        conv_lhs => rw [← List.take_append_drop i ss]
        rw [List.drop_eq_getElem_cons hlt, he]
      · rw [ite_eq_right hn] at h; cases h
    | _ => cases h

theorem walk_append : ∀ (a b : List Stmt), walk σ (a ++ b) = (walk σ a).seq (walk σ b)
  | [], b => by
    rw [List.nil_append, walk]
    cases walk σ b <;> simp [Out.seq, Out.pre]
  | s :: a, b => by
    rw [List.cons_append, walk, walk, walk_append a b]
    cases walk1 σ s <;> cases walk σ a <;> cases walk σ b <;> simp [Out.seq, Out.pre]

theorem atoms_fall : ∀ {ss : List Stmt} {es : List Ev}, walk σ ss = .fall es →
    ∀ a ∈ blockAtoms ss, Ev.atom a ∈ es
  | [], _, _, a, ha => by simp [blockAtoms] at ha
  | s :: ss, es, h, a, ha => by
    rw [walk] at h
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall h
    cases s with
    | atom a' =>
      simp only [blockAtoms, List.filterMap_cons, List.mem_cons] at ha
      rcases ha with rfl | ha
      · simp only [walk1, Out.fall.injEq] at h1
        subst h1
        exact List.mem_append_left _ List.mem_cons_self
      · exact List.mem_append_right _ (atoms_fall h2 a ha)
    | _ =>
      simp only [blockAtoms, List.filterMap_cons] at ha
      exact List.mem_append_right _ (atoms_fall h2 a ha)

/-- A prefix that does not return falls through on a path that is not stuck. -/
theorem prefix_fall {pre rest : List Stmt} (hpre : Stmt.noRetListS pre = true)
    (h : walk σ (pre ++ rest) ≠ .stuck) :
    ∃ es1, walk σ pre = .fall es1 ∧ walk σ (pre ++ rest) = (walk σ rest).pre es1 ∧ walk σ rest ≠ .stuck := by
  rw [walk_append] at h ⊢
  rcases walk_noRet pre hpre with ⟨es1, he⟩ | he
  · rw [he] at h ⊢
    refine ⟨es1, rfl, rfl, fun hs => h ?_⟩
    rw [Out.seq, hs]; rfl
  · rw [he] at h; exact absurd rfl h

theorem evs_pre {o : Out} {es : List Ev} (h : o ≠ .stuck) : (o.pre es).evs = es ++ o.evs := by
  cases o <;> simp_all [Out.pre, Out.evs]

/-- **An `ite` after a prefix that does not return**: its branch on `x` falls or returns, its events among
the block's. -/
theorem ite_evs {pre post z n : List Stmt} {x : V} (hpre : Stmt.noRetListS pre = true)
    (h : walk σ (pre ++ .ite x z n :: post) ≠ .stuck) :
    walk σ (if σ x = 0 then z else n) ≠ .stuck ∧
      ∀ e ∈ (walk σ (if σ x = 0 then z else n)).evs, e ∈ (walk σ (pre ++ .ite x z n :: post)).evs := by
  obtain ⟨es1, -, he, hns⟩ := prefix_fall hpre h
  have hw2 : walk σ (.ite x z n :: post) =
      ((walk σ (if σ x = 0 then z else n)).pre [.inK x]).seq (walk σ post) := by
    rw [walk, walk1, apply_ite (walk σ)]
  rw [he]
  rw [hw2] at hns ⊢
  cases ho : walk σ (if σ x = 0 then z else n) with
  | stuck => rw [ho] at hns; simp [Out.seq, Out.pre] at hns
  | ret e2 vs => refine ⟨by simp, fun e he' => ?_⟩; simp_all [Out.seq, Out.pre, Out.evs]
  | fall e2 =>
    rw [ho] at hns
    cases hp : walk σ post with
    | stuck => rw [hp] at hns; simp [Out.seq, Out.pre] at hns
    | fall e3 => refine ⟨by simp, fun e he' => ?_⟩; simp_all [Out.seq, Out.pre, Out.evs]
    | ret e3 vs => refine ⟨by simp, fun e he' => ?_⟩; simp_all [Out.seq, Out.pre, Out.evs]

theorem noRet_takeWhile : ∀ ss : List Stmt, Stmt.noRetListS (ss.takeWhile Stmt.noRet) = true
  | [] => rfl
  | s :: ss => by
    cases h : Stmt.noRet s
    · simp [h, Stmt.noRetListS]
    · simp [h, Stmt.noRetListS, noRet_takeWhile ss]

theorem not_mem_of_contains {l : List FnId} {f : FnId} (h : l.contains f = false) : f ∉ l := fun hm => by
  rw [List.contains_iff_mem.mpr hm] at h; cases h

/-- **The atoms a path passes are events**, on a path that is not stuck taking the branches it names. -/
theorem pathAtoms_evs : ∀ (ss : List Stmt) (p : List (V × Bool)), walk σ ss ≠ .stuck → Taken σ p →
    ∀ a ∈ pathAtoms ss p, Ev.atom a ∈ (walk σ ss).evs
  | ss, [], h, _, a, ha => by
    have hss := List.takeWhile_append_dropWhile (p := Stmt.noRet) (l := ss)
    have hn := noRet_takeWhile ss
    rw [← hss] at h ⊢
    obtain ⟨es1, h1, he, hns⟩ := prefix_fall hn h
    rw [he, evs_pre hns]
    exact List.mem_append_left _ (atoms_fall h1 a ha)
  | ss, (x, br) :: p, h, ht, a, ha => by
    unfold pathAtoms at ha
    split at ha
    · rename_i pre z n post hf
      obtain ⟨rfl, hpre⟩ := pathFind_spec hf
      obtain ⟨hns, hsub⟩ := ite_evs hpre h
      have hbr : (if br then n else z) = (if σ x = 0 then z else n) := by
        have := ht (x, br) List.mem_cons_self
        by_cases h0 : σ x = 0
        · rw [ite_eq_left h0, ite_eq_right (by intro hb; exact (this.mpr hb) h0)]
        · rw [ite_eq_right h0, ite_eq_left (this.mp h0)]
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨es1, h1, he, hns'⟩ := prefix_fall hpre h
        rw [he, evs_pre hns']
        exact List.mem_append_left _ (atoms_fall h1 a ha)
      · rw [hbr] at ha
        exact hsub _ (pathAtoms_evs _ p hns (fun s hs => ht s (List.mem_cons_of_mem _ hs)) a ha)
    · simp at ha

theorem mem_blockCallees {f : FnId} : ∀ {ss : List Stmt} {s : Stmt}, s ∈ ss → f ∈ Stmt.callees s →
    f ∈ Stmt.blockCallees ss
  | t :: ss, s, hs, hf => by
    rw [Stmt.blockCallees, List.mem_append]
    rcases List.mem_cons.mp hs with rfl | hs
    · exact Or.inl hf
    · exact Or.inr (mem_blockCallees hs hf)

/-- A call of a block's path is a call of one of its statements' paths. -/
theorem calls_mem : ∀ {ss : List Stmt} {c : Call}, c ∈ calls (walk σ ss).evs →
    ∃ s ∈ ss, c ∈ calls (walk1 σ s).evs
  | [], c, h => by simp [walk, Out.evs, calls] at h
  | s :: ss, c, h => by
    rw [walk] at h
    rcases Out.calls_seq h with h | h
    · exact ⟨s, List.mem_cons_self, h⟩
    · obtain ⟨s', hs', h'⟩ := calls_mem h
      exact ⟨s', List.mem_cons_of_mem _ hs', h'⟩

theorem sitesB_mem {q : FnId → List V → List V → Bool} : ∀ {ss : List Stmt} {s : Stmt}, sitesB q ss = true →
    s ∈ ss → sitesS q s = true
  | t :: ss, s, h, hs => by
    replace h : (sitesS q t && sitesB q ss) = true := h
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h.1
    · exact sitesB_mem h.2 hs

/-- **A call `P` holds of takes the branches of the path along which alone such calls are made**, and lies on
the path of the block it ends in. -/
theorem onlyPath_taken {P : FnId → List V → Bool} : ∀ (ss : List Stmt) (p : List (V × Bool)) {c : Call},
    onlyPath P ss p = true → c ∈ calls (walk σ ss).evs → P c.f c.args = true →
      Taken σ p ∧ c ∈ calls (walk σ (pathEnd ss p)).evs
  | ss, [], c, _, hc, _ => ⟨fun _ h => by simp at h, hc⟩
  | ss, (x, br) :: p, c, h, hc, hP => by
    unfold onlyPath at h
    split at h
    · rename_i pre z n post hfd
      obtain ⟨rfl, -⟩ := pathFind_spec hfd
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hpre, hpost⟩, hoth⟩, hp⟩ := h
      have hno : ∀ {q : List Stmt}, sitesB (fun g a _ => !P g a) q = true →
          c ∉ calls (walk σ q).evs := fun hq hcq => by
        have := walk_sites _ hq c hcq
        simp [hP] at this
      obtain ⟨s, hs, hcs⟩ := calls_mem hc
      have hno1 : ∀ {q : List Stmt}, sitesB (fun g a _ => !P g a) q = true → s ∉ q := fun hq hsq => by
        have := walk1_sites s (sitesB_mem hq hsq) c hcs
        simp [hP] at this
      rcases List.mem_append.mp hs with hs | hs
      · exact absurd hs (hno1 hpre)
      rcases List.mem_cons.mp hs with rfl | hs
      · rw [walk1, Out.calls_pre_inK] at hcs
        have hb : (σ x ≠ 0 ↔ br = true) := by
          by_cases h0 : σ x = 0
          · rw [ite_eq_left h0] at hcs
            cases br
            · simp [h0]
            · exact absurd hcs (hno hoth)
          · rw [ite_eq_right h0] at hcs
            cases br
            · exact absurd hcs (hno hoth)
            · simp [h0]
        have hcs' : c ∈ calls (walk σ (if br then n else z)).evs := by
          by_cases h0 : σ x = 0
          · rw [ite_eq_left h0] at hcs
            rw [ite_eq_right (by intro hb'; exact (hb.mpr hb') h0)]; exact hcs
          · rw [ite_eq_right h0] at hcs
            rw [ite_eq_left (hb.mp h0)]; exact hcs
        obtain ⟨ht, he⟩ := onlyPath_taken _ p hp hcs' hP
        refine ⟨fun s hs => ?_, ?_⟩
        · rcases List.mem_cons.mp hs with rfl | hs
          · exact hb
          · exact ht s hs
        · unfold pathEnd; rw [hfd]; exact he
      · exact absurd hs (hno1 hpost)
    · cases h

/-- A `callIf` of `f` on `x`. -/
def isCallIf (x : V) (f : FnId) : Stmt → Bool
  | .callIf x' f' _ => decide (x' = x) && decide (f' = f)
  | _ => false

/-- **A taken call of `f` in a block whose only calls of `f` are `callIf`s on `x`**: `x ≠ 0`. -/
theorem callIf_taken {f : FnId} {ss : List Stmt} {c : Call} {x : V}
    (honly : ss.all (fun s => !(Stmt.callees s).contains f || isCallIf x f s) = true)
    (hc : c ∈ calls (walk σ ss).evs) (hf : c.f = f) (ht : c.taken = true) : σ x ≠ 0 := by
  obtain ⟨s, hs, hcs⟩ := calls_mem hc
  have hfs := walk1_callees s hcs
  rw [hf] at hfs
  have h1 := List.all_eq_true.mp honly s hs
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
  rcases h1 with h1 | h1
  · exact absurd hfs (not_mem_of_contains h1)
  cases s with
  | callIf x' f' args =>
    simp only [isCallIf, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rw [walk1] at hcs
    split_ifs at hcs with h0
    · simp only [Out.evs, calls, List.filterMap_cons, Ev.call?, List.filterMap_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hcs
      subst hcs; simp at ht
    · exact h0
  | _ => simp [isCallIf] at h1

/-- **The block a path ends in falls or returns, its events among the block's**, on a path that is not stuck
taking the branches it names. -/
theorem pathEnd_evs : ∀ (ss : List Stmt) (p : List (V × Bool)), walk σ ss ≠ .stuck → Taken σ p →
    walk σ (pathEnd ss p) ≠ .stuck ∧ ∀ e ∈ (walk σ (pathEnd ss p)).evs, e ∈ (walk σ ss).evs
  | ss, [], h, _ => ⟨h, fun _ he => he⟩
  | ss, (x, br) :: p, h, ht => by
    unfold pathEnd
    split
    · rename_i pre z n post hf
      obtain ⟨rfl, hpre⟩ := pathFind_spec hf
      obtain ⟨hns, hsub⟩ := ite_evs hpre h
      have hbr : (if br then n else z) = (if σ x = 0 then z else n) := by
        have := ht (x, br) List.mem_cons_self
        by_cases h0 : σ x = 0
        · rw [ite_eq_left h0, ite_eq_right (by intro hb; exact (this.mpr hb) h0)]
        · rw [ite_eq_right h0, ite_eq_left (this.mp h0)]
      rw [hbr] at ⊢
      have := pathEnd_evs _ p hns (fun s hs => ht s (List.mem_cons_of_mem _ hs))
      exact ⟨this.1, fun e he => hsub _ (this.2 e he)⟩
    · exact ⟨by simp [walk], fun e he => by simp [walk, Out.evs] at he⟩

/-- A block starting with a call: its call is an event of its path, if not stuck. -/
theorem call_head_evs {f : FnId} {args rets : List V} {rest : List Stmt}
    (h : walk σ (.call f args rets :: rest) ≠ .stuck) : Ev.call f args rets ∈ (walk σ (.call f args rets :: rest)).evs := by
  rw [walk, walk1] at h ⊢
  cases hr : walk σ rest <;> simp_all [Out.seq, Out.pre, Out.evs]


end

end LeanVM.Guest.Res
