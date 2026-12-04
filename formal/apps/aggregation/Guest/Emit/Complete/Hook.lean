/-
  Guest.Emit.Complete.Hook

  The completeness hooks' companion along the walk: its verdict only falls and its counts only
  grow.
-/

module

public import Guest.Emit.Complete.Plumbs

/-!
# The companion along the walk

The completeness hooks (`CplK.hooks`) update the companion `CS` at each step. Its verdict `ok` is
a conjunction threaded through every step in the code's order, so the final verdict implies every
earlier one. Its counts `cnt` reach its state `base`; at a state `st` past it, the path's count is
`Eff c st`, `cnt` and what was emitted from `base` to `st`. It only grows along the walk, a join taking
the larger of its branches' (`Mono`, `mono_walkLH`).
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
open LeanVM.Guest.BytecodeLevel LeanVM.Guest.Emit.CplK

@[expose] public section

namespace CplK

theorem forceC_eq (c : CS) : forceC c = c := by
  obtain ⟨⟨a, b, d, e, f, g⟩, base, nm, ok, ac, pend⟩ := c
  simp only [forceC, nseqK_eq, bseqK_eq]

/-- The path's count at `st` past the companion's base. -/
def Eff (c : CS) (st : St) (op : Opcode) : ℕ := c.cnt.f op + spanC c.base st op

theorem eff_le {c : CS} {st st' : St} (hb : Grows c.base st) (h : Grows st st') (op : Opcode) :
    Eff c st op ≤ Eff c st' op := by
  unfold Eff; rw [spanC_trans hb h]; omega

theorem spanC_pc {a b : St} (h : b.pc ≤ a.pc) (op : Opcode) : spanC a b op = 0 := by
  unfold spanC spanAdd; simp only [Nat.sub_eq]; rw [Nat.sub_eq_zero_of_le h, outCnt_zero, C6.zero_f]

section

variable (X : Ctx) (cl : Core.V → ℕ) (np : ℕ) (q : Q)

theorem hooks_stmt (t : Core.Stmt) (st st' : St) (c : CS) : (hooks X cl np q).stmt t st st' c =
    ⟨spanAdd c.base st' c.cnt, st', (stmtStep X cl np q (pop st).1 c.nm st' t).2,
      c.ok && plumbsOk X q (pop st).1.pre && (stmtStep X cl np q (pop st).1 c.nm st' t).1, c.ac, 0⟩ := rfl

/-- The companion's verdict falls and its count grows from `c` at `st` to `c'` at `st'`, `c'`'s base
before `st'`. -/
structure Mono (c : CS) (st : St) (c' : CS) (st' : St) : Prop where
  ok : c'.ok = true → c.ok = true
  cnt : ∀ op, Eff c st op ≤ Eff c' st' op
  base : Grows c'.base st'

theorem Mono.trans {a b c : CS} {sa sb sc : St} (h₁ : Mono a sa b sb) (h₂ : Mono b sb c sc) : Mono a sa c sc :=
  ⟨fun h ↦ h₁.ok (h₂.ok h), fun op ↦ (h₁.cnt op).trans (h₂.cnt op), h₂.base⟩

/-- Past more output, the same companion. -/
theorem Mono.grow {c : CS} {st st' : St} (hb : Grows c.base st) (h : Grows st st') : Mono c st c st' :=
  ⟨id, eff_le hb h, hb.trans h⟩

/-- Past more output, a companion of the same counts, base and verdict. -/
theorem Mono.grow' {c c' : CS} {st st' : St} (hb : Grows c.base st) (h : Grows st st') (hc : c'.cnt = c.cnt)
    (hb' : c'.base = c.base) (ho : c'.ok = c.ok) : Mono c st c' st' :=
  ⟨fun h ↦ ho ▸ h, fun op ↦ by unfold Eff; rw [hc, hb']; exact eff_le hb h op, hb' ▸ hb.trans h⟩

theorem eff_base {c : CS} {st : St} (h : st.pc ≤ c.base.pc) (op : Opcode) : Eff c st op = c.cnt.f op := by
  unfold Eff; rw [spanC_pc h, Nat.add_zero]

theorem cnt_le_eff (c : CS) (st : St) (op : Opcode) : c.cnt.f op ≤ Eff c st op := Nat.le_add_right _ _

/-- A rebase onto `s` past `c`'s state. -/
theorem mono_rebase {c : CS} {st s s' : St} (hb : Grows c.base st) (h : Grows st s) (hs' : Grows s s')
    (nm : ℕ) (ok : Bool) (hok : ok = true → c.ok = true) {ac : List (List ℕ)} {pend : ℕ} :
    Mono c st ⟨spanAdd c.base s c.cnt, s, nm, ok, ac, pend⟩ s' := by
  refine ⟨hok, fun op ↦ ?_, hs'⟩
  have := eff_le hb h op
  unfold Eff at this ⊢
  rw [spanAdd_f]
  omega

theorem mono_stmt (t : Core.Stmt) {st st' : St} (c : CS) (hb : Grows c.base st) (h : Grows st st') :
    Mono c st ((hooks X cl np q).stmt t st st' c) st' := by
  rw [hooks_stmt]
  exact mono_rebase hb h (Grows.refl st') _ _ fun h ↦ by simp only [Bool.and_eq_true] at h; exact h.1.1

theorem mono_nil (c : CS) {st : St} (hb : Grows c.base st) : Mono c st ((hooks X cl np q).nil st c) (lNil st) :=
  mono_rebase hb (Grows.refl st) (adv_lNil st).gr c.nm c.ok id

variable (fs : ℕ)

local notation "H" => hooks X cl np q

/-- What a block's walk on pairs gives the companion. -/
def MonoW (r : St × CS → St × CS) : Prop :=
  ∀ st c, Grows c.base st → Mono c st (r (st, c)).2 (r (st, c)).1 ∧ Adv st (r (st, c)).1

theorem mono_sIteH (cv : Core.V) (z n : List Core.Stmt) (rz rn : St × CS → St × CS) (hz : MonoW rz) (hn : MonoW rn)
    (st : St) (c : CS) (hb : Grows c.base st) :
    Mono c st (sIteH H X cl fs np cv z n rz rn (st, c)).2 (sIteH H X cl fs np cv z n rz rn (st, c)).1 := by
  unfold sIteH
  rcases hp : pop st with ⟨s, st0⟩
  have h0 := adv_pop' hp
  dsimp only
  have h1 : Adv st (plumbsS X s.pre st0) := h0.trans (adv_plumbsS _ _ _)
  generalize plumbsS X s.pre st0 = st1 at h1 ⊢
  rcases s.cells with _ | ⟨bd, _ | ⟨fp, cs⟩⟩ <;> rcases s.tgts with _ | ⟨tB, ts⟩ <;> dsimp only <;>
    try exact Mono.grow hb (h1.trans (adv_push _ _)).gr
  have h2 := ((h1.trans (adv_need (fpOk X st1.sc fp) 30 _)).trans (adv_put (.set bd (.pc tB)) _)).trans
    (adv_put (.jump (cl cv) bd fp) _)
  generalize put (.jump (cl cv) bd fp) (put (.set bd (.pc tB)) (need (fpOk X st1.sc fp) 30 st1)) = st2 at h2 ⊢
  have hc2 : Mono c st ((H).iteIn cv st st2 c) (open1 st2) :=
    mono_rebase hb h2.gr (adv_open1 _).gr _ _ fun h ↦ by simp only [Bool.and_eq_true] at h; exact h.1
  obtain ⟨hA, aA⟩ := hz (open1 st2) ((H).iteIn cv st st2 c) hc2.base
  generalize rz (open1 st2, (H).iteIn cv st st2 c) = qA at hA aA ⊢
  have hcA := hc2.trans hA
  rcases n with _ | ⟨n0, n⟩
  · dsimp only [List.isEmpty, Bool.cond_true]
    have g : Grows qA.1 (join2 st1.sc st2 (need (Nat.beq (nest st2 qA.1).pc tB) 31 (nest st2 qA.1))) :=
      ((adv_nest _ _).trans (adv_need _ _ _)).gr.trans (Keeps.grows ⟨rfl, rfl⟩)
    exact hcA.trans (Mono.grow' hA.base g (by rfl) (by rfl) (by rfl))
  · rcases cs with _ | ⟨ed, _ | ⟨one, cs⟩⟩ <;> rcases ts with _ | ⟨tJ, ts⟩ <;>
      dsimp only [List.isEmpty, Bool.cond_false] <;>
      try exact hcA.trans (Mono.grow hA.base ((adv_nest _ _).trans (adv_push _ _)).gr)
    have aA' := ((adv_nest st2 qA.1).trans (adv_need (holds st1.sc one 1) 35 _)).trans
      ((adv_put (.set ed (.pc tJ)) _).trans (adv_put (.jump one ed fp) _))
    generalize put (.jump one ed fp) (put (.set ed (.pc tJ)) (need (holds st1.sc one 1) 35 (nest st2 qA.1))) = sA'
      at aA' ⊢
    have gF : Grows sA' (open1 (fork st1.sc st2 (need (Nat.beq sA'.pc tB) 31 sA'))) :=
      ((adv_need _ _ _).gr.trans (Keeps.grows ⟨rfl, rfl⟩)).trans (adv_open1 _).gr
    have hcE : Mono c st ((H).iteElse (nest st2 qA.1) sA' ((H).iteIn cv st st2 c) qA.2)
        (open1 (fork st1.sc st2 (need (Nat.beq sA'.pc tB) 31 sA'))) := by
      refine ⟨fun h ↦ hcA.ok h, fun op ↦ ?_, gF⟩
      have := hc2.cnt op
      rw [eff_base (c := (H).iteIn cv st st2 c) (st := open1 st2) (le_refl _)] at this
      exact this.trans (cnt_le_eff ((H).iteElse (nest st2 qA.1) sA' ((H).iteIn cv st st2 c) qA.2) _ op)
    obtain ⟨hB, aB⟩ := hn _ _ hcE.base
    generalize rn (open1 (fork st1.sc st2 (need (Nat.beq sA'.pc tB) 31 sA')),
      (H).iteElse (nest st2 qA.1) sA' ((H).iteIn cv st st2 c) qA.2) = qB at hB aB ⊢
    have hcB := hcE.trans hB
    have g : Grows qB.1 (join2 st1.sc sA' (need (Nat.beq (nest (fork st1.sc st2 (need (Nat.beq sA'.pc tB) 31 sA'))
        qB.1).pc tJ) 32 (nest (fork st1.sc st2 (need (Nat.beq sA'.pc tB) 31 sA')) qB.1))) :=
      ((adv_nest _ _).trans (adv_need _ _ _)).gr.trans (Keeps.grows ⟨rfl, rfl⟩)
    refine ⟨fun h ↦ hcB.ok h, fun op ↦ (hcB.cnt op).trans ?_, hB.base.trans g⟩
    unfold Eff
    dsimp only [hooks]
    rw [spanC_trans hB.base g]
    have := C6.le_max_right (spanAdd (nest st2 qA.1) sA' qA.2.cnt) qB.2.cnt op
    omega

/-- Past an arm: the running companion's base is past the arm, its verdict the arm's and more, its
counts at least the running ones. -/
theorem armOut_spec (sA sJ : St) (c0 r a : CS) :
    ((H).armOut sA sJ c0 r a).base = sJ ∧ (((H).armOut sA sJ c0 r a).ok = true → a.ok = true) ∧
      ∀ op, r.cnt.f op ≤ ((H).armOut sA sJ c0 r a).cnt.f op := by
  simp only [hooks]
  rcases r.ac with _ | ⟨b, bs⟩
  · exact ⟨rfl, fun h ↦ by simp only [Bool.and_eq_true] at h; exact h.1, fun op ↦ C6.le_max_left _ _ op⟩
  · exact ⟨rfl, fun h ↦ by simp only [Bool.and_eq_true] at h; exact h.1.1, fun _ ↦ le_refl _⟩

/-- Past an arm, the counts of the arms to come. -/
theorem armOut_ac (sA sJ : St) (c0 r a : CS) : ((H).armOut sA sJ c0 r a).ac = r.ac.tail := by
  simp only [hooks]
  rcases r.ac with _ | ⟨b, bs⟩ <;> rfl

/-- Past an arm, from the running counts `r` at least the header's `c0`: the header's counts, the arm's
from its entry companion's (`armIn`) and its closing span are at most the running counts past it and the
arm's own counts if counted separately (the head of `ac`). -/
theorem armOut_le (sA sJ : St) (c0 r a : CS) (hok : ((H).armOut sA sJ c0 r a).ok = true)
    (h0 : ∀ op, c0.cnt.f op ≤ r.cnt.f op) (op : Opcode) :
    c0.cnt.f op + (spanAdd sA sJ a.cnt).f op ≤
      ((H).armOut sA sJ c0 r a).cnt.f op + ((H).armIn c0 r).cnt.f op + (r.ac.headD []).getD (opIdx op) 0 := by
  revert hok
  simp only [hooks]
  rcases r.ac with _ | ⟨b, bs⟩
  · intro _
    have := C6.le_max_right r.cnt (spanAdd sA sJ a.cnt) op
    simp only [List.isEmpty_nil, Bool.cond_true, List.headD_nil, List.getD_nil]
    omega
  · intro hok
    simp only [Bool.and_eq_true] at hok
    have := C6.le_sound hok.2 op
    have := h0 op
    simp only [List.isEmpty_cons, Bool.cond_false, List.headD_cons, C6.zero_f]
    omega

/-- What a `match`'s arms' walk on pairs gives the running companion, at its base. -/
def MonoA (ra : ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → CS → ℕ → St × CS → St × CS) : Prop :=
  ∀ first jn one fpc nx sc0 ent c0 j st c, Grows c.base st → st.pc ≤ c.base.pc →
    Mono c st (ra first jn one fpc nx sc0 ent c0 j (st, c)).2 (ra first jn one fpc nx sc0 ent c0 j (st, c)).1 ∧
      (ra first jn one fpc nx sc0 ent c0 j (st, c)).1.pc ≤ (ra first jn one fpc nx sc0 ent c0 j (st, c)).2.base.pc

theorem mono_sMatchH (x : Core.V) (arms : List (List Core.Stmt))
    (ra : ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → CS → ℕ → St × CS → St × CS) (ha : MonoA ra)
    (st : St) (c : CS) (hb : Grows c.base st) :
    Mono c st (sMatchH H X cl fs np x arms ra (st, c)).2 (sMatchH H X cl fs np x arms ra (st, c)).1 := by
  unfold sMatchH
  rcases hp : pop st with ⟨s, st0⟩
  have h0 := adv_pop' hp
  dsimp only
  have h1 : Adv st (plumbsS X s.pre st0) := h0.trans (adv_plumbsS _ _ _)
  generalize plumbsS X s.pre st0 = st1 at h1 ⊢
  rcases hm : matchHead X cl x arms s st1 with _ | ⟨jn, fp, one, tJ, st2⟩
  · exact Mono.grow hb (h1.trans (adv_push _ _)).gr
  · dsimp only
    have h2 := h1.trans (adv_matchHead X cl hm)
    have hc2 : Mono c st ((H).matchIn x st st2 c) st2 :=
      mono_rebase hb h2.gr (Grows.refl _) _ _ fun h ↦ by simp only [Bool.and_eq_true] at h; exact h.1.1
    have key : ∀ nx, Mono c st ((H).matchIn x st st2 c)
        st2 ∧ Mono ((H).matchIn x st st2 c) st2 (ra s.tbl jn one fp nx st1.sc st2 ((H).matchIn x st st2 c) 0
          (st2, (H).matchIn x st st2 c)).2 (ra s.tbl jn one fp nx st1.sc st2 ((H).matchIn x st st2 c) 0
          (st2, (H).matchIn x st st2 c)).1 :=
      fun nx ↦ ⟨hc2, (ha _ _ _ _ _ _ _ _ _ _ _ (Grows.refl _) (le_refl _)).1⟩
    cases Nat.beq (Nat.land s.form 1) 1 with
    | false =>
      obtain ⟨k1, k2⟩ := key []
      exact (k1.trans k2).trans (Mono.grow' k2.base ((Keeps.grows ⟨rfl, rfl⟩).trans (adv_need _ _ _).gr)
        (by rfl) (by rfl) (by rfl))
    | true =>
      rcases s.chain with _ | ⟨a0, _ | ⟨xn, _ | ⟨nf, nx⟩⟩⟩ <;> dsimp only <;>
        try exact Mono.grow hb (h2.trans (adv_push _ _)).gr
      obtain ⟨k1, k2⟩ := key (a0 :: xn :: nf :: nx)
      exact (k1.trans k2).trans (Mono.grow' k2.base (Keeps.grows ⟨rfl, rfl⟩) (by rfl) (by rfl) (by rfl))

theorem mono_aConsH (first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope) (ent : St) (c0 : CS) (j : ℕ)
    (a : List Core.Stmt) (as : List (List Core.Stmt)) (ra : St × CS → St × CS) (ras : ℕ → St × CS → St × CS)
    (hr : MonoW ra) (hs : ∀ st c, Grows c.base st → st.pc ≤ c.base.pc →
      Mono c st (ras (j + 1) (st, c)).2 (ras (j + 1) (st, c)).1 ∧ (ras (j + 1) (st, c)).1.pc ≤ (ras (j + 1) (st, c)).2.base.pc)
    (st : St) (c : CS) (hb : Grows c.base st) (hpc : st.pc ≤ c.base.pc) :
    Mono c st (aConsH H X cl fs np first jn one fpc nx sc0 ent c0 j a as ra ras (st, c)).2
      (aConsH H X cl fs np first jn one fpc nx sc0 ent c0 j a as ra ras (st, c)).1 ∧
      (aConsH H X cl fs np first jn one fpc nx sc0 ent c0 j a as ra ras (st, c)).1.pc ≤
        (aConsH H X cl fs np first jn one fpc nx sc0 ent c0 j a as ra ras (st, c)).2.base.pc := by
  unfold aConsH
  dsimp only
  generalize hF : ({ fork sc0 ent st with tbl := (Nat.add first j, .pc st.pc) :: st.tbl } : St) = sF
  have gF : Grows c.base (open1 sF) := hF ▸ hb.trans (Keeps.grows ⟨rfl, rfl⟩)
  obtain ⟨hA, aA⟩ := hr (open1 sF) ((H).armIn c0 c) gF
  generalize ra (open1 sF, (H).armIn c0 c) = qA at hA aA ⊢
  have key : ∀ sJ, Mono c st ((H).armOut (nest sF qA.1) sJ c0 c qA.2) sJ := fun sJ ↦ by
    obtain ⟨hb', hok', hcnt⟩ := armOut_spec X cl np q (nest sF qA.1) sJ c0 c qA.2
    refine ⟨fun h ↦ hA.ok (hok' h), fun op ↦ ?_, by rw [hb']; exact Grows.refl _⟩
    rw [eff_base hpc, eff_base (c := (H).armOut (nest sF qA.1) sJ c0 c qA.2) (st := sJ) (by rw [hb'])]
    exact hcnt op
  have key2 : ∀ sJ, Mono c st (ras (j + 1) (sJ, (H).armOut (nest sF qA.1) sJ c0 c qA.2)).2
      (ras (j + 1) (sJ, (H).armOut (nest sF qA.1) sJ c0 c qA.2)).1 ∧
      (ras (j + 1) (sJ, (H).armOut (nest sF qA.1) sJ c0 c qA.2)).1.pc ≤
        (ras (j + 1) (sJ, (H).armOut (nest sF qA.1) sJ c0 c qA.2)).2.base.pc := fun sJ ↦ by
    have hb' := (armOut_spec X cl np q (nest sF qA.1) sJ c0 c qA.2).1
    obtain ⟨h1, h2⟩ := hs sJ ((H).armOut (nest sF qA.1) sJ c0 c qA.2) (by rw [hb']; exact Grows.refl _) (by rw [hb'])
    exact ⟨(key sJ).trans h1, h2⟩
  cases as.isEmpty with
  | true =>
    have key3 : ∀ sJ, sJ.pc ≤ ((H).armOut (nest sF qA.1) sJ c0 c qA.2).base.pc := fun sJ ↦ by
      rw [(armOut_spec X cl np q (nest sF qA.1) sJ c0 c qA.2).1]
    exact ⟨key _, key3 _⟩
  | false =>
    dsimp only [Bool.cond_false]
    obtain ⟨h1, h2⟩ := key2 _
    exact ⟨h1.trans (Mono.grow' h1.base (Keeps.grows ⟨rfl, rfl⟩) (by rfl) (by rfl) (by rfl)), h2⟩

mutual
theorem mono_walkLH : ∀ (ss : List Core.Stmt), MonoW (walkLH H X cl fs np ss)
  | [], st, c, hb => ⟨mono_nil X cl np q c hb, adv_lNil st⟩
  | s :: ss, st, c, hb => by
      show Mono c st (walkLH H X cl fs np ss (walkSH H X cl fs np s (chainOk s (forceS st), (H).force c))).2
        (walkLH H X cl fs np ss (walkSH H X cl fs np s (chainOk s (forceS st), (H).force c))).1 ∧
        Adv st (walkLH H X cl fs np ss (walkSH H X cl fs np s (chainOk s (forceS st), (H).force c))).1
      rw [show (H).force c = c from forceC_eq c, forceS_eq]
      have h0 := Mono.grow hb (adv_chainOk s st).gr
      obtain ⟨h1, a1⟩ := mono_walkSH s (chainOk s st) c h0.base
      obtain ⟨h2, a2⟩ := mono_walkLH ss _ _ h1.base
      exact ⟨(h0.trans h1).trans h2, ((adv_chainOk s st).trans a1).trans a2⟩

theorem mono_walkSH : ∀ (s : Core.Stmt), MonoW (walkSH H X cl fs np s)
  | .atom a, st, c, hb => ⟨mono_stmt X cl np q (.atom a) c hb (adv_sAtom X cl fs np a st).gr, adv_sAtom X cl fs np a st⟩
  | .ite cv z n, st, c, hb => ⟨mono_sIteH X cl np q fs cv z n _ _ (mono_walkLH z) (mono_walkLH n) st c hb, by
      rw [walkSH_fst]; exact adv_walkS X cl fs np (.ite cv z n) st⟩
  | .match_ x arms, st, c, hb => ⟨mono_sMatchH X cl np q fs x arms _ (mono_walkAH arms) st c hb, by
      rw [walkSH_fst]; exact adv_walkS X cl fs np (.match_ x arms) st⟩
  | .call f args rets, st, c, hb =>
      ⟨mono_stmt X cl np q (.call f args rets) c hb (adv_sCall X cl fs np f args rets st).gr, adv_sCall X cl fs np f args rets st⟩
  | .callIf cv f args, st, c, hb =>
      ⟨mono_stmt X cl np q (.callIf cv f args) c hb (adv_sCallIf X cl fs np cv f args st).gr,
        adv_sCallIf X cl fs np cv f args st⟩
  | .dispatch x fs' args rets, st, c, hb =>
      ⟨mono_stmt X cl np q (.dispatch x fs' args rets) c hb (adv_sDispatch X cl fs np x fs' args rets st).gr,
        adv_sDispatch X cl fs np x fs' args rets st⟩
  | .ret vs, st, c, hb => ⟨mono_stmt X cl np q (.ret vs) c hb (adv_sRet X cl fs np vs st).gr, adv_sRet X cl fs np vs st⟩

theorem mono_walkAH : ∀ (as : List (List Core.Stmt)), MonoA (walkAH H X cl fs np as)
  | [], _, _, _, _, _, _, _, _, _, st, _, hb, hpc => ⟨Mono.grow hb (Grows.refl st), hpc⟩
  | a :: as, first, jn, one, fpc, nx, sc0, ent, c0, j, st, c, hb, hpc =>
      mono_aConsH X cl np q fs first jn one fpc nx sc0 ent c0 j a as _ _ (mono_walkLH a)
        (fun st c hb hpc ↦ mono_walkAH as first jn one fpc nx sc0 ent c0 (j + 1) st c hb hpc) st c hb hpc
end

end

end CplK

end
end LeanVM.Guest.Emit
