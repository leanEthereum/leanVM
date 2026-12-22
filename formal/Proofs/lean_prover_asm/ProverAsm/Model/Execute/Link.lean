module

public import ProverAsm.Model.Execute.MemFacts

/-!
# A link

`DEREF` between two unwritten cells links them: the Rust adds an edge each way (`Mem::link`), the
statement joins their classes (`Exec.Mem.link`). `LinkResult` states what the statement's link
does, whatever case it takes: the cells' values stay, the two cells and their classes form one
class `kk` without a value, the other classes stay. `link_rel` turns it into `MemRel`.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Prover Relation

@[expose] public section

/-- The cells a link of `a` and `b` gathers: `a`, `b` and their classes. -/
def LinkGroup (sm : Exec.Mem) (a b x : Nat) : Prop :=
  x = a ∨ x = b ∨ ((sm.clsOf x).isSome ∧ (sm.clsOf x = sm.clsOf a ∨ sm.clsOf x = sm.clsOf b))

/-- What the statement's link of `a` and `b` does. -/
structure LinkResult (sm sm' : Exec.Mem) (a b kk : Nat) : Prop where
  used : sm'.used = max sm.used (max a b + 1)
  get : ∀ x, sm'.get x = sm.get x
  wf : SpecMem.WF sm'
  inG : ∀ x, LinkGroup sm a b x → sm'.clsOf x = some kk
  outG : ∀ x, ¬ LinkGroup sm a b x → sm'.clsOf x = sm.clsOf x
  outNe : ∀ x, ¬ LinkGroup sm a b x → sm'.clsOf x ≠ some kk
  val : (sm'.vals[kk]?).join = none
  vals : ∀ j, j ≠ kk → (sm'.vals[j]?).join = (sm.vals[j]?).join

namespace LinkResult

open Exec.Mem ProverAsm.SpecMem

variable {sm : Exec.Mem} {a b : Nat}

theorem pending_of_cls (hw : SpecMem.WF sm) {x i : Nat} (hx : sm.clsOf x = some i) (hg : sm.get x = none) :
    (sm.vals[i]?).join = none ∧ i < sm.vals.size :=
  ⟨by rw [← get_of_clsOf hx, hg], (hw.cls x i hx).1⟩

theorem not_group_cls {x i : Nat} (hG : ¬ LinkGroup sm a b x) (hx : sm.clsOf x = some i) :
    sm.clsOf a ≠ some i ∧ sm.clsOf b ≠ some i := by
  unfold LinkGroup at hG
  refine ⟨fun e ↦ hG (.inr (.inr ⟨by simp [hx], .inl (hx.trans e.symm)⟩)),
    fun e ↦ hG (.inr (.inr ⟨by simp [hx], .inr (hx.trans e.symm)⟩))⟩

/-- The statement's link of two free cells: a fresh class, before the cells join it. -/
def fresh (sm : Exec.Mem) (a b : Nat) : Exec.Mem :=
  { linked0 sm a b with vals := sm.vals.push none, members := sm.members.push #[] }

/-- A link that keeps every cell's value and the classes' values. -/
theorem get_of_cellD {sm sm' : Exec.Mem} (hw : SpecMem.WF sm) {x : Nat}
    (hv : ∀ k, k < sm.vals.size → sm'.vals[k]? = sm.vals[k]?) (hx : sm'.cellD x = sm.cellD x) :
    sm'.get x = sm.get x := by
  rw [get_eq, get_eq, hx]
  rcases hcx : sm.cellD x with _ | w | k
  · rfl
  · rfl
  · dsimp only; rw [hv k (hw.cls x k (clsOf_eq_some.2 hcx)).1]

/-- A cell newly in class `k`, whose value is none, had none. -/
theorem get_of_cls {sm sm' : Exec.Mem} {x k : Nat} (hx : sm'.clsOf x = some k)
    (hk : (sm'.vals[k]?).join = none) (hg : sm.get x = none) : sm'.get x = sm.get x := by
  rw [get_of_clsOf hx, hk, hg]

/-- Joining a free cell to the class of a cell `b` of class `j`. -/
theorem of_join {sm : Exec.Mem} (hw : SpecMem.WF sm) {a b j : Nat} (ha : sm.get a = none)
    (hca : sm.clsOf a = none) (hb : sm.get b = none) (hcb : sm.clsOf b = some j) :
    LinkResult sm ((linked0 sm a b).join a j) a b j := by
  obtain ⟨hjv, hjs⟩ := pending_of_cls hw hcb hb
  have hcls : ∀ x, ((linked0 sm a b).join a j).clsOf x = if x = a then some j else sm.clsOf x :=
    fun x ↦ by rw [clsOf_join, linked0_clsOf]
  have hvals : ((linked0 sm a b).join a j).vals = sm.vals := by rw [join_vals, linked0_vals]
  refine {
    used := by rw [join_used, linked0_used]
    get := fun x ↦ ?_
    wf := (hw.linked0 a b).join (by rw [linked0_vals]; exact hjs)
      (fun k hk ↦ by rw [linked0_clsOf, hca] at hk; cases hk)
    inG := fun x hx ↦ ?_
    outG := fun x hx ↦ ?_
    outNe := fun x hx ↦ ?_
    val := by rw [hvals]; exact hjv
    vals := fun k _ ↦ by rw [hvals] }
  · by_cases hxa : x = a
    · subst hxa; exact get_of_cls ((hcls x).trans (ite_eq_left rfl)) (by rw [hvals]; exact hjv) ha
    · refine get_of_cellD hw (fun k _ ↦ by rw [hvals]) ?_
      rw [join_eq]; exact (cellD_setCell _ _ _ x).trans (ite_eq_right hxa)
  · rw [hcls]
    split_ifs with hxa
    · rfl
    · rcases hx with h | h | ⟨hs, h | h⟩
      · exact absurd h hxa
      · rw [h, hcb]
      · rw [h, hca] at hs; cases hs
      · rw [h, hcb]
  · rw [hcls, ite_eq_right fun e ↦ hx (.inl e)]
  · rw [hcls, ite_eq_right fun e ↦ hx (.inl e)]
    intro e
    exact (not_group_cls hx e).2 hcb

/-- Joining a free cell `b` to the class of a cell `a` of class `i`. -/
theorem of_join' {sm : Exec.Mem} (hw : SpecMem.WF sm) {a b i : Nat} (ha : sm.get a = none)
    (hca : sm.clsOf a = some i) (hb : sm.get b = none) (hcb : sm.clsOf b = none) :
    LinkResult sm ((linked0 sm a b).join b i) a b i := by
  obtain ⟨hiv, his⟩ := pending_of_cls hw hca ha
  have hcls : ∀ x, ((linked0 sm a b).join b i).clsOf x = if x = b then some i else sm.clsOf x :=
    fun x ↦ by rw [clsOf_join, linked0_clsOf]
  have hvals : ((linked0 sm a b).join b i).vals = sm.vals := by rw [join_vals, linked0_vals]
  refine {
    used := by rw [join_used, linked0_used]
    get := fun x ↦ ?_
    wf := (hw.linked0 a b).join (by rw [linked0_vals]; exact his)
      (fun k hk ↦ by rw [linked0_clsOf, hcb] at hk; cases hk)
    inG := fun x hx ↦ ?_
    outG := fun x hx ↦ ?_
    outNe := fun x hx ↦ ?_
    val := by rw [hvals]; exact hiv
    vals := fun k _ ↦ by rw [hvals] }
  · by_cases hxb : x = b
    · subst hxb; exact get_of_cls ((hcls x).trans (ite_eq_left rfl)) (by rw [hvals]; exact hiv) hb
    · refine get_of_cellD hw (fun k _ ↦ by rw [hvals]) ?_
      rw [join_eq]; exact (cellD_setCell _ _ _ x).trans (ite_eq_right hxb)
  · rw [hcls]
    split_ifs with hxb
    · rfl
    · rcases hx with h | h | ⟨hs, h | h⟩
      · rw [h, hca]
      · exact absurd h hxb
      · rw [h, hca]
      · rw [h, hcb] at hs; cases hs
  · rw [hcls, ite_eq_right fun e ↦ hx (.inr (.inl e))]
  · rw [hcls, ite_eq_right fun e ↦ hx (.inr (.inl e))]
    intro e
    exact (not_group_cls hx e).1 hca

/-- `LinkGroup` is symmetric. -/
theorem linkGroup_comm {sm : Exec.Mem} {a b x : Nat} : LinkGroup sm a b x ↔ LinkGroup sm b a x := by
  unfold LinkGroup; constructor <;> rintro (h | h | ⟨hs, h | h⟩) <;> simp_all

theorem symm {sm sm' : Exec.Mem} {a b kk : Nat} (h : LinkResult sm sm' b a kk) :
    LinkResult sm sm' a b kk where
  used := by rw [h.used, Nat.max_comm b a]
  get := h.get
  wf := h.wf
  inG x hx := h.inG x (linkGroup_comm.1 hx)
  outG x hx := h.outG x (fun e ↦ hx (linkGroup_comm.1 e))
  outNe x hx := h.outNe x (fun e ↦ hx (linkGroup_comm.1 e))
  val := h.val
  vals := h.vals

/-- Merging class `j` (of `b`) into class `i` (of `a`), from a memory `L` with `sm`'s cells and
classes. -/
theorem of_merge {sm L : Exec.Mem} (hw : SpecMem.WF sm) {a b i j : Nat} (hij : i ≠ j)
    (hLc : L.cells = sm.cells) (hLv : L.vals = sm.vals) (hLm : L.members = sm.members)
    (hLu : L.used = max sm.used (max a b + 1))
    (ha : sm.get a = none) (hca : sm.clsOf a = some i) (hb : sm.get b = none)
    (hcb : sm.clsOf b = some j) : LinkResult sm (L.merge i j) a b i := by
  obtain ⟨hiv, his⟩ := pending_of_cls hw hca ha
  obtain ⟨hjv, _⟩ := pending_of_cls hw hcb hb
  have hLcls : ∀ x, L.clsOf x = sm.clsOf x := fun x ↦ by unfold clsOf cellD; rw [hLc]
  have hLcd : ∀ x, L.cellD x = sm.cellD x := fun x ↦ by unfold cellD; rw [hLc]
  have hw0 : SpecMem.WF L := {
    size := by rw [hLm, hLv]; exact hw.size
    cls := fun x k hk ↦ by rw [hLcls] at hk; rw [hLv, hLm]; exact hw.cls x k hk
    mem := fun k x hx ↦ by rw [hLm] at hx; rw [hLcls]; exact hw.mem k x hx }
  have hcls : ∀ x, (L.merge i j).clsOf x = if sm.clsOf x = some j then some i else sm.clsOf x :=
    fun x ↦ by rw [clsOf_merge hw0 hij, hLcls]
  have hvals : (L.merge i j).vals = sm.vals := by rw [merge_vals, hLv]
  refine {
    used := by rw [merge_used, hLu]
    get := fun x ↦ ?_
    wf := hw0.merge hij (by rw [hLv]; exact his)
    inG := fun x hx ↦ ?_
    outG := fun x hx ↦ ?_
    outNe := fun x hx ↦ ?_
    val := by rw [hvals]; exact hiv
    vals := fun k _ ↦ by rw [hvals] }
  · by_cases hxj : sm.clsOf x = some j
    · refine get_of_cls ((hcls x).trans (ite_eq_left hxj)) (by rw [hvals]; exact hiv) ?_
      rw [get_of_clsOf hxj, hjv]
    · refine get_of_cellD hw (fun k _ ↦ by rw [hvals]) ?_
      exact (cellD_merge_of_ne _ hij (by rw [hLcls]; exact hxj)).trans (hLcd x)
  · rw [hcls]
    rcases hx with rfl | rfl | ⟨hs, h | h⟩
    · rw [hca, ite_eq_right fun e ↦ hij (Option.some.inj e)]
    · rw [hcb, ite_eq_left rfl]
    · rw [h, hca, ite_eq_right fun e ↦ hij (Option.some.inj e)]
    · rw [h, hcb, ite_eq_left rfl]
  · rw [hcls, ite_eq_right fun e ↦ (not_group_cls hx e).2 hcb]
  · rw [hcls]
    intro e
    split_ifs at e with hxj
    · exact (not_group_cls hx hxj).2 hcb
    · exact (not_group_cls hx e).1 hca

/-- The statement's link, case by case. -/
theorem of_link (hw : SpecMem.WF sm) (ha : sm.get a = none) (hb : sm.get b = none) :
    ∃ kk, LinkResult sm (sm.link a b) a b kk := by
  rw [link_eq]
  rcases hca : sm.clsOf a with _ | i <;> rcases hcb : sm.clsOf b with _ | j <;> dsimp only
  · -- two free cells: a fresh class
    show ∃ kk, LinkResult sm (((fresh sm a b).join a sm.vals.size).join b sm.vals.size) a b kk
    have hfr : ∀ x, (fresh sm a b).clsOf x = sm.clsOf x := fun _ ↦ rfl
    have hfv : ∀ k, (fresh sm a b).vals[k]? =
        if k = sm.vals.size then some none else sm.vals[k]? := by
      intro k; simp only [fresh, Array.getElem?_push]
    have hfm : ∀ k, (fresh sm a b).members[k]?.getD #[] =
        if k = sm.vals.size then #[] else sm.members[k]?.getD #[] := by
      intro k; simp only [fresh, Array.getElem?_push, ← hw.size]; split_ifs <;> rfl
    have hwM : SpecMem.WF (fresh sm a b) := {
      size := by simp [fresh, hw.size]
      cls := fun x k hk ↦ by
        rw [hfr] at hk
        obtain ⟨hk1, hk2⟩ := hw.cls x k hk
        refine ⟨by simp [fresh]; omega, ?_⟩
        rw [hfm, ite_eq_right (by omega)]; exact hk2
      mem := fun k x hx ↦ by
        rw [hfm] at hx
        split_ifs at hx
        · simp at hx
        · exact hw.mem k x hx }
    have hk : sm.vals.size < (fresh sm a b).vals.size := by simp [fresh]
    have hwA : SpecMem.WF ((fresh sm a b).join a sm.vals.size) :=
      hwM.join hk (fun k hk' ↦ by rw [hfr, hca] at hk'; cases hk')
    have hwB : SpecMem.WF (((fresh sm a b).join a sm.vals.size).join b sm.vals.size) :=
      hwA.join (by rw [join_vals]; exact hk) (fun k hk' ↦ by
        rw [clsOf_join, hfr] at hk'
        split_ifs at hk' with hba
        · exact (Option.some.inj hk').symm
        · rw [hcb] at hk'; cases hk')
    have hcls : ∀ x, (((fresh sm a b).join a sm.vals.size).join b sm.vals.size).clsOf x =
        if x = b ∨ x = a then some sm.vals.size else sm.clsOf x := by
      intro x; rw [clsOf_join, clsOf_join, hfr]
      by_cases hxb : x = b
      · simp [hxb]
      · by_cases hxa : x = a <;> simp [hxa, hxb]
    have hvals : ∀ k, ((((fresh sm a b).join a sm.vals.size).join b sm.vals.size).vals[k]?) =
        if k = sm.vals.size then some none else sm.vals[k]? := by
      intro k; rw [join_vals, join_vals, hfv]
    refine ⟨sm.vals.size, {
      used := by rw [join_used, join_used]; rfl
      get := fun x ↦ ?_
      wf := hwB
      inG := fun x hx ↦ ?_
      outG := fun x hx ↦ ?_
      outNe := fun x hx ↦ ?_
      val := by rw [hvals, ite_eq_left rfl]; rfl
      vals := fun j hj ↦ by rw [hvals, ite_eq_right hj] }⟩
    · by_cases hx : x = b ∨ x = a
      · refine get_of_cls ((hcls x).trans (ite_eq_left hx)) (by rw [hvals, ite_eq_left rfl]; rfl) ?_
        rcases hx with rfl | rfl <;> assumption
      · refine get_of_cellD hw (fun k hk ↦ by rw [hvals, ite_eq_right (by omega)]) ?_
        rw [cellD_join, cellD_join, ite_eq_right fun e ↦ hx (.inl e),
          ite_eq_right fun e ↦ hx (.inr e)]; rfl
    · rw [hcls]
      rcases hx with rfl | rfl | ⟨hs, h | h⟩
      · rw [ite_eq_left (.inr rfl)]
      · rw [ite_eq_left (.inl rfl)]
      · rw [h, hca] at hs; cases hs
      · rw [h, hcb] at hs; cases hs
    · rw [hcls, ite_eq_right fun e ↦ e.elim (fun e ↦ hx (.inr (.inl e))) (fun e ↦ hx (.inl e))]
    · rw [hcls, ite_eq_right fun e ↦ e.elim (fun e ↦ hx (.inr (.inl e))) (fun e ↦ hx (.inl e))]
      intro e
      have := (hw.cls x _ e).1
      omega
  · exact ⟨j, of_join hw ha hca hb hcb⟩
  · exact ⟨i, of_join' hw ha hca hb hcb⟩
  · split_ifs with hij hsz
    · subst hij
      refine ⟨i, {
        used := linked0_used sm a b
        get := fun _ ↦ rfl
        wf := hw.linked0 a b
        inG := fun x hx ↦ ?_
        outG := fun _ _ ↦ rfl
        outNe := fun x hx e ↦ (not_group_cls hx e).1 hca
        val := (pending_of_cls hw hca ha).1
        vals := fun _ _ ↦ rfl }⟩
      rw [linked0_clsOf]
      rcases hx with rfl | rfl | ⟨hs, h | h⟩
      · exact hca
      · exact hcb
      · rw [h, hca]
      · rw [h, hcb]
    · exact ⟨i, of_merge hw hij rfl rfl rfl rfl ha hca hb hcb⟩
    · exact ⟨j, symm (of_merge (a := b) (b := a) hw (Ne.symm hij) rfl rfl rfl
        (by rw [linked0_used, Nat.max_comm a b]) hb hcb ha hca)⟩

end LinkResult

/-! ## The Rust's link -/

namespace Mem

variable {T : Type} {m : Mem T}

@[simp] theorem linkTo_cells (x y i : Nat) : (m.linkTo x y).cells i =
    if i = x ∧ (m.cells x).state = .unwritten then { m.cells x with state := .linked } else m.cells i := by
  unfold Mem.linkTo
  dsimp only
  simp only [cells_ensure]
  split_ifs with h1 h2 h2 <;> simp_all

@[simp] theorem linkTo_links (x y i : Nat) : (m.linkTo x y).links i =
    if i = x then m.links x ++ [y] else m.links i := by
  unfold Mem.linkTo; dsimp only; split_ifs <;> simp_all

@[simp] theorem linkTo_used (x y : Nat) : (m.linkTo x y).used = (m.ensure x).used := by
  unfold Mem.linkTo; dsimp only; split_ifs <;> simp
@[simp] theorem linkTo_pages (x y : Nat) : (m.linkTo x y).pages = (m.ensure x).pages := by
  unfold Mem.linkTo; dsimp only; split_ifs <;> simp
@[simp] theorem linkTo_g (x y : Nat) : (m.linkTo x y).g = m.g := by
  unfold Mem.linkTo; dsimp only; split_ifs <;> simp
@[simp] theorem linkTo_reads (x y : Nat) : (m.linkTo x y).unwrittenReads = m.unwrittenReads := by
  unfold Mem.linkTo; dsimp only; split_ifs <;> simp

theorem mem_link_links {a b x y : Nat} :
    y ∈ (m.link a b).links x ↔ y ∈ m.links x ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  unfold Mem.link
  simp only [linkTo_links]
  by_cases hxb : x = b <;> by_cases hxa : x = a <;> simp_all

theorem link_state {a b i : Nat} : ((m.link a b).cells i).state =
    if (i = a ∨ i = b) ∧ (m.cells i).state = .unwritten then .linked else (m.cells i).state := by
  unfold Mem.link
  simp only [linkTo_cells]
  by_cases hib : i = b
  · subst hib
    by_cases hia : i = a
    · subst hia; by_cases hs : (m.cells i).state = .unwritten <;> simp [hs]
    · by_cases hs : (m.cells i).state = .unwritten <;> simp [hs, hia]
  · by_cases hia : i = a
    · subst hia; by_cases hs : (m.cells i).state = .unwritten <;> simp [hs, hib]
    · simp [hia, hib]

theorem link_word {a b i : Nat} : ((m.link a b).cells i).word = (m.cells i).word := by
  unfold Mem.link
  simp only [linkTo_cells]
  by_cases hib : i = b
  · subst hib
    by_cases hia : i = a
    · subst hia; by_cases hs : (m.cells i).state = .unwritten <;> simp [hs]
    · by_cases hs : (m.cells i).state = .unwritten <;> simp [hs, hia]
  · by_cases hia : i = a
    · subst hia; by_cases hs : (m.cells i).state = .unwritten <;> simp [hs, hib]
    · simp [hia, hib]

end Mem

namespace MemRel

open Exec.Mem ProverAsm.SpecMem

variable {T : Type} {rm : Mem T} {sm : Exec.Mem}

theorem link_rel (h : MemRel rm sm) {a b : Nat} (ha : sm.get a = none) (hb : sm.get b = none) :
    MemRel (rm.link a b) (sm.link a b) := by
  obtain ⟨kk, R⟩ := LinkResult.of_link h.wf ha hb
  have hG : ∀ x y j, sm.clsOf x = some j → sm.clsOf y = some j →
      (LinkGroup sm a b x ↔ LinkGroup sm a b y) := by
    intro x y j hx hy
    have key : ∀ x y, sm.clsOf x = some j → sm.clsOf y = some j → LinkGroup sm a b x →
        LinkGroup sm a b y := by
      intro x y hx hy hgx
      refine .inr (.inr ⟨by simp [hy], ?_⟩)
      rcases hgx with rfl | rfl | ⟨_, e | e⟩
      · exact .inl (hy.trans hx.symm)
      · exact .inr (hy.trans hx.symm)
      · exact .inl (hy.trans (hx.symm.trans e))
      · exact .inr (hy.trans (hx.symm.trans e))
    exact ⟨key x y hx hy, key y x hy hx⟩
  have hsab : ∀ x, sm.get x = none → (rm.cells x).state ≠ .written := fun x hx ↦ by
    rw [h.state, sstate_of_get_none hx]; split_ifs <;> simp
  have hLmono : ∀ {x y}, ReflTransGen (fun a b ↦ b ∈ rm.links a) x y →
      ReflTransGen (fun a' b' ↦ b' ∈ (rm.link a b).links a') x y :=
    fun hp ↦ by
      induction hp with
      | refl => exact .refl
      | tail _ e ih => exact ih.tail (Mem.mem_link_links.2 (.inl e))
  have hpend : ∀ x i, sm.clsOf x = some i → sm.get x = none → (sm.vals[i]?).join = none :=
    fun x i hx hg ↦ by rw [← get_of_clsOf hx, hg]
  -- every cell of the gathered class reaches `a` and is reached from it
  have hreach : ∀ z, LinkGroup sm a b z →
      ReflTransGen (fun a' b' ↦ b' ∈ (rm.link a b).links a') z a ∧
      ReflTransGen (fun a' b' ↦ b' ∈ (rm.link a b).links a') a z := by
    have eab : ReflTransGen (fun a' b' ↦ b' ∈ (rm.link a b).links a') a b :=
      .single (Mem.mem_link_links.2 (.inr (.inl ⟨rfl, rfl⟩)))
    have eba : ReflTransGen (fun a' b' ↦ b' ∈ (rm.link a b).links a') b a :=
      .single (Mem.mem_link_links.2 (.inr (.inr ⟨rfl, rfl⟩)))
    intro z hz
    rcases hz with rfl | rfl | ⟨hs, e | e⟩
    · exact ⟨.refl, .refl⟩
    · exact ⟨eba, eab⟩
    · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hs
      have hai : sm.clsOf a = some i := e ▸ hi
      have hv := hpend a i hai ha
      exact ⟨hLmono (h.conn z a i hi hai hv), hLmono (h.conn a z i hai hi hv)⟩
    · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hs
      have hbi : sm.clsOf b = some i := e ▸ hi
      have hv := hpend b i hbi hb
      exact ⟨(hLmono (h.conn z b i hi hbi hv)).trans eba, eab.trans (hLmono (h.conn b z i hbi hi hv))⟩
  exact {
    used := by
      unfold Mem.link
      rw [Mem.linkTo_used, Mem.used_ensure, Mem.linkTo_used, Mem.used_ensure, R.used, h.used]
      omega
    pages := by
      unfold Mem.link
      rw [Mem.linkTo_used, Mem.linkTo_pages]
      refine Mem.pages_ensure ?_ b
      rw [Mem.linkTo_used, Mem.linkTo_pages]
      exact Mem.pages_ensure h.pages a
    wf := R.wf
    state := fun i ↦ by
      rw [Mem.link_state]
      unfold sstate
      rw [R.get]
      rcases hgi : sm.get i with _ | w
      · dsimp only
        by_cases hab : i = a ∨ i = b
        · have hGi : LinkGroup sm a b i := hab.elim .inl (fun e ↦ .inr (.inl e))
          rw [R.inG i hGi]
          have hs := hsab i hgi
          rw [h.state, sstate_of_get_none hgi] at hs ⊢
          split_ifs at hs ⊢ <;> simp_all
        · rw [ite_eq_right fun e ↦ hab e.1, h.state, sstate_of_get_none hgi]
          by_cases hGi : LinkGroup sm a b i
          · rw [R.inG i hGi]
            rcases hGi with e | e | ⟨hs, _⟩
            · exact absurd (.inl e) hab
            · exact absurd (.inr e) hab
            · rw [ite_eq_left hs]; rfl
          · rw [R.outG i hGi]
      · dsimp only
        have := (h.state_of_get_some hgi).1
        rw [this, ite_eq_right (fun hc ↦ by simp at hc)]
    word := fun i ↦ by rw [Mem.link_word, h.word, peek_eq, peek_eq, R.get]
    above := fun i hi ↦ by
      rw [R.used] at hi
      have := h.above i (by omega)
      refine ⟨by rw [R.get]; exact this.1, ?_⟩
      have hGi : ¬ LinkGroup sm a b i := by
        rintro (rfl | rfl | ⟨hs, _⟩)
        · omega
        · omega
        · rw [this.2] at hs; cases hs
      rw [R.outG i hGi]; exact this.2
    links := fun x y hy ↦ by
      rcases Mem.mem_link_links.1 hy with hy | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨⟨j, hj, hjv⟩, hxy⟩ := h.links x y hy
        have hyj : sm.clsOf y = some j := hxy.trans hj
        by_cases hGx : LinkGroup sm a b x
        · have hGy := (hG x y j hj hyj).1 hGx
          exact ⟨⟨kk, R.inG x hGx, R.val⟩, by rw [R.inG x hGx, R.inG y hGy]⟩
        · have hGy : ¬ LinkGroup sm a b y := fun e ↦ hGx ((hG x y j hj hyj).2 e)
          have hne : j ≠ kk := fun e ↦ R.outNe x hGx (by rw [R.outG x hGx, hj, e])
          refine ⟨⟨j, by rw [R.outG x hGx, hj], by rw [R.vals j hne]; exact hjv⟩, ?_⟩
          rw [R.outG x hGx, R.outG y hGy]; exact hxy
      · exact ⟨⟨kk, R.inG _ (.inl rfl), R.val⟩, by
          rw [R.inG _ (.inl rfl), R.inG _ (.inr (.inl rfl))]⟩
      · exact ⟨⟨kk, R.inG _ (.inr (.inl rfl)), R.val⟩, by
          rw [R.inG _ (.inl rfl), R.inG _ (.inr (.inl rfl))]⟩
    conn := fun x y j hx hy hj ↦ by
      by_cases hjk : j = kk
      · subst hjk
        have hGx : LinkGroup sm a b x := by
          by_contra hn; exact R.outNe x hn hx
        have hGy : LinkGroup sm a b y := by
          by_contra hn; exact R.outNe y hn hy
        exact (hreach x hGx).1.trans (hreach y hGy).2
      · have hGx : ¬ LinkGroup sm a b x := fun e ↦ hjk (Option.some.inj ((R.inG x e).symm.trans hx)).symm
        have hGy : ¬ LinkGroup sm a b y := fun e ↦ hjk (Option.some.inj ((R.inG y e).symm.trans hy)).symm
        rw [R.outG x hGx] at hx
        rw [R.outG y hGy] at hy
        rw [R.vals j hjk] at hj
        exact hLmono (h.conn x y j hx hy hj)
    reads := by unfold Mem.link; simp [h.reads] }

/-- `DEREF`'s cell mode. -/
theorem derefCell_rel (h : MemRel rm sm) (a2 a3 : Nat) :
    Sim (fun _ ↦ False) (fun rm' sm' ↦ MemRel rm' sm' ∧ rm'.g = rm.g) (rm.derefCell a2 a3)
      (specDerefCell sm a2 a3) := by
  unfold Mem.derefCell specDerefCell
  rw [h.isWritten_eq, h.isWritten_eq, h.word_eq, h.word_eq]
  split_ifs with h2 h3
  · exact put_rel h a3 _
  · exact put_rel h a2 _
  · refine ⟨_, rfl, h.link_rel ?_ ?_, by unfold Mem.link; simp⟩
    · rw [written_eq] at h2; simpa using h2
    · rw [written_eq] at h3; simpa using h3

end MemRel

/-- **The memory facts.** -/
theorem memFacts (T : Type) : MemFacts T where
  word h := h.word_eq _
  isWritten h := h.isWritten_eq _
  ensure h := h.ensure _
  put h := put_rel h _ _
  read h := read_rel h _
  bump h := bump_rel h _
  derefCell h := h.derefCell_rel _ _

end

end ProverAsm.Model.Execute
