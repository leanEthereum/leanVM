module

public import ProverAsm.Model.Execute.EmitRun

/-!
# The read counts `walk` keeps

`walk_cnt`: a cell's access count after `walk` is its count before plus the times it appears among
the cells the steps hand the trace (`walkEmits`). A hint keeps every count (`runHint_cnt`); an
instruction adds one for each cell `emitOf` names (`runOp_cnt`), through its reads, `bump`s and
counted writes; the rest of the memory's operations keep the counts.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

variable {T : Type}

/-- The cells' access counts. -/
def Mem.cnt (m : Mem T) (c : Nat) : Nat := (m.cells c).count

namespace Mem

variable {m m' : Mem T}

@[simp] theorem cnt_ensure (c : Nat) : (m.ensure c).cnt = m.cnt := by
  unfold cnt; rw [cells_ensure]

@[simp] theorem cnt_setLinks (c : Nat) (l : List Nat) : (m.setLinks c l).cnt = m.cnt := rfl

theorem cnt_store {c : Nat} {v : E} {p : Bool × Mem T} (h : m.store c v = .ok p) :
    p.2.cnt = m.cnt := by
  simp only [Mem.store] at h
  split_ifs at h
  cases h
  funext i
  unfold cnt
  simp only [cells_setCell, cells_ensure]
  split_ifs with hi
  · subst hi; rfl
  · rfl

theorem cnt_spreadTo {v : E} : ∀ {ps : List Nat} {a b : List Nat × Mem T},
    spreadTo v ps a = .ok b → b.2.cnt = a.2.cnt
  | [], a, b, h => by cases h; rfl
  | p :: ps, (todo, m), b, h => by
    simp only [spreadTo, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i q hq
      rw [cnt_spreadTo h, cnt_store hq]

theorem cnt_spreadLoop {v : E} : ∀ {n : Nat} {todo : List Nat} {m m' : Mem T},
    spreadLoop v n todo m = .ok m' → m'.cnt = m.cnt
  | 0, _, _, _, h => by cases h; rfl
  | _ + 1, [], _, _, h => by cases h; rfl
  | n + 1, c :: todo, m, m', h => by
    simp only [spreadLoop, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i q hq
      rw [cnt_spreadLoop h, cnt_spreadTo hq]; rfl

theorem cnt_put {c : Nat} {v : E} (h : m.put c v = .ok m') : m'.cnt = m.cnt := by
  simp only [Mem.put, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i q hq
    split at h
    · rw [cnt_spreadLoop h, cnt_store hq]
    · cases h; exact cnt_store hq

theorem cnt_linkTo (x y : Nat) : (m.linkTo x y).cnt = m.cnt := by
  unfold linkTo
  dsimp only
  funext i
  unfold cnt
  split_ifs
  · simp only [cells_setLinks, cells_setCell, cells_ensure]
    split_ifs with hi
    · subst hi; rfl
    · rfl
  · simp

theorem cnt_link (a b : Nat) : (m.link a b).cnt = m.cnt := by
  unfold link; rw [cnt_linkTo, cnt_linkTo]

theorem cnt_derefCell {a2 a3 : Nat} (h : m.derefCell a2 a3 = .ok m') : m'.cnt = m.cnt := by
  unfold derefCell at h
  split_ifs at h
  · exact cnt_put h
  · exact cnt_put h
  · cases h; exact cnt_link _ _

/-- A read adds one to its cell's count. -/
theorem cnt_read (c : Nat) :
    (m.read c).2.2.cnt = fun i ↦ m.cnt i + if i = c then 1 else 0 := by
  unfold read cnt
  funext i
  dsimp only
  split_ifs <;> simp_all

/-- A `bump` adds one to its cell's count. -/
theorem cnt_bump (c : Nat) :
    (m.bump c).2.cnt = fun i ↦ m.cnt i + if i = c then 1 else 0 := by
  unfold bump cnt
  funext i
  dsimp only
  split_ifs <;> simp_all

theorem cnt_putCounted {c : Nat} {v : E} {x : Nat × Mem T} (h : m.putCounted c v = .ok x) :
    x.2.cnt = fun i ↦ m.cnt i + if i = c then 1 else 0 := by
  unfold putCounted at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i m1 h1
    cases h
    rw [cnt_bump, cnt_put h1]

variable [GPowTable T]

@[simp] theorem cnt_gNote (k : Nat) : (m.gNote k).cnt = m.cnt := rfl
@[simp] theorem cnt_gGrow (k : Nat) : (m.gGrow k).cnt = m.cnt := rfl
@[simp] theorem cnt_gLogBelow (x : K) (b : Nat) : (m.gLogBelow x b).2.cnt = m.cnt := rfl

end Mem

/-! ## The hints keep the counts -/

section Hints

variable [GPowTable T]

omit [GPowTable T] in
theorem okP_cnt_put (m : Mem T) (c : Nat) (v : E) :
    OkP (fun m' : Mem T ↦ m'.cnt = m.cnt) (m.put c v) :=
  fun _ h ↦ Mem.cnt_put h

omit [GPowTable T] in
theorem okP_cnt_putFold {ι : Type} (p : ι → Nat) (q : ι → E) :
    ∀ (l : List ι) (m : Mem T), OkP (fun m' : Mem T ↦ m'.cnt = m.cnt)
      (l.foldlM (fun m x ↦ m.put (p x) (q x)) m)
  | [], _ => okP_pure rfl
  | x :: l, m => by
    simp only [List.foldlM_cons]
    exact okP_bind (okP_cnt_put m _ _) fun m' h ↦ (okP_cnt_putFold p q l m').mono fun _ h' ↦ h'.trans h

omit [GPowTable T] in
theorem okP_cnt_putRun (m : Mem T) (b : Nat) (vs : List E) :
    OkP (fun m' : Mem T ↦ m'.cnt = m.cnt) (putRun m b vs) := by
  unfold putRun
  exact okP_cnt_putFold (fun x : E × Nat ↦ b + x.2) (fun x ↦ x.1) _ m

omit [GPowTable T] in
theorem okP_cnt_putEach (m : Mem T) (b n : Nat) (f : Nat → E) :
    OkP (fun m' : Mem T ↦ m'.cnt = m.cnt) (putEach m b n f) := by
  unfold putEach
  exact okP_cnt_putFold (fun j ↦ b + j) f _ m

theorem okP_cnt_gLogOr (m : Mem T) (x : K) (b : Nat) (f : Fault) :
    OkP (fun y : Nat × Mem T ↦ y.2.cnt = m.cnt) (m.gLogOr x b f) := by
  unfold Mem.gLogOr Mem.gLogBelow
  generalize GPowTable.logBelow m.g x b = q
  obtain ⟨k, t⟩ := q
  cases k
  · exact okP_throw _
  · exact okP_pure rfl

theorem okP_cnt_heapBase (m : Mem T) (c : Nat) :
    OkP (fun y : Nat × Mem T ↦ y.2.cnt = m.cnt) (heapBase m c) := by
  unfold heapBase
  exact okP_bind (okP_any _) fun _ _ ↦ okP_cnt_gLogOr m _ _ _

theorem okP_cnt_bitsBase (m : Mem T) (fp : Nat) (d : Exec.BitsDest) (len : Nat) :
    OkP (fun y : Nat × Mem T ↦ y.2.cnt = m.cnt) (bitsBase m fp d len) := by
  unfold bitsBase
  cases d with
  | stack base => exact okP_bind (okP_any _) fun _ _ ↦ okP_pure rfl
  | heap ptr =>
    refine okP_bind (okP_any _) fun c _ ↦ okP_bind (okP_cnt_heapBase m c) ?_
    rintro ⟨b, m'⟩ h
    exact okP_bind (okP_any _) fun _ _ ↦ okP_pure h

theorem okP_cnt_allocate (m : Mem T) (r : Run) (ptr size : Nat) :
    OkP (fun y : Mem T × Run ↦ y.1.cnt = m.cnt) (allocate m r ptr size) := by
  unfold allocate
  refine okP_bind (okP_any _) fun c _ ↦ ?_
  intro y hy
  unfold runAt at hy
  dsimp only at hy
  split at hy
  · simp only [pure_bind] at hy
    revert hy
    generalize hp : Mem.put _ c _ = e
    cases e with
    | error => rintro ⟨⟩
    | ok m' =>
      rintro ⟨⟩
      rw [Mem.cnt_put hp]
      split <;> simp
  · cases hy

/-- **A hint keeps every count.** -/
theorem runHint_cnt {m : Mem T} {r : Run} {h : RHint} {sid : Nat} {m' : Mem T} {r' : Run}
    (hr : runHint m r h sid = .ok (m', r')) : m'.cnt = m.cnt := by
  revert hr
  suffices OkP (fun y : Mem T × Run ↦ y.1.cnt = m.cnt) (runHint m r h sid) from this (m', r')
  cases h <;> simp only [runHint] <;>
    repeat' (first
      | exact okP_throw _
      | exact okP_cnt_allocate _ _ _ _ |>.mono fun y h ↦ by simp_all
      | refine okP_bind (okP_cnt_put _ _ _) fun _ _ ↦ ?_
      | refine okP_bind (okP_cnt_putRun _ _ _) fun _ _ ↦ ?_
      | refine okP_bind (okP_cnt_putEach _ _ _ _) fun _ _ ↦ ?_
      | refine okP_bind (okP_cnt_gLogOr _ _ _ _) fun ⟨_, _⟩ _ ↦ ?_
      | refine okP_bind (okP_cnt_heapBase _ _) fun ⟨_, _⟩ _ ↦ ?_
      | refine okP_bind (okP_cnt_bitsBase _ _ _ _) fun ⟨_, _⟩ _ ↦ ?_
      | refine okP_bind (okP_any _) fun ⟨_, _⟩ _ ↦ ?_
      | refine okP_bind (okP_any _) fun _ _ ↦ ?_
      | (refine okP_pure ?_; simp_all)
      | split)

/-- The hints at a `pc` keep every count. -/
theorem hintsFold_cnt : ∀ {hs : List (RHint × Nat)} {m : Mem T} {r : Run} {m' : Mem T} {r' : Run},
    hs.foldlM (fun (m, r) (h, sid) ↦ runHint m r h sid) (m, r) = .ok (m', r') → m'.cnt = m.cnt
  | [], m, r, m', r', h => by cases h; rfl
  | (h, sid) :: hs, m, r, m', r', hf => by
    rw [List.foldlM_cons] at hf
    simp only [bind, Except.bind] at hf
    split at hf
    · cases hf
    · rename_i q hq
      obtain ⟨m1, r1⟩ := q
      rw [hintsFold_cnt hf, runHint_cnt hq]

end Hints

/-! ## An instruction adds its cells' counts -/

section Ops

variable [GPowTable T]

omit [GPowTable T] in
theorem cellAt_ok' {b o c : Nat} (h : cellAt b o = .ok c) : c = b + o := by
  unfold cellAt runAt at h
  split_ifs at h
  cases h; rfl

theorem okP_cellAt (b o : Nat) : OkP (fun c ↦ c = b + o) (cellAt b o) := fun _ h ↦ cellAt_ok' h

/-- What an instruction does to the counts: one more for each cell of `l`. -/
def Adds (m m' : Mem T) (l : List Nat) : Prop := ∀ i, m'.cnt i = m.cnt i + l.count i

omit [GPowTable T] in
theorem adds_nil {m m' : Mem T} (h : m'.cnt = m.cnt) : Adds m m' [] := fun i ↦ by simp [h]

omit [GPowTable T] in
theorem Adds.trans {m1 m2 m3 : Mem T} {l1 l2 : List Nat} (h1 : Adds m1 m2 l1) (h2 : Adds m2 m3 l2) :
    Adds m1 m3 (l1 ++ l2) := fun i ↦ by rw [h2, h1, List.count_append]; omega

omit [GPowTable T] in
theorem Adds.keep {m1 m2 m3 : Mem T} {l : List Nat} (h1 : Adds m1 m2 l) (h2 : m3.cnt = m2.cnt) :
    Adds m1 m3 l := fun i ↦ by rw [h2, h1]

omit [GPowTable T] in
theorem Adds.keep_left {m1 m2 m3 : Mem T} {l : List Nat} (h1 : m2.cnt = m1.cnt) (h2 : Adds m2 m3 l) :
    Adds m1 m3 l := fun i ↦ by rw [h2, h1]

omit [GPowTable T] in
theorem adds_read (m : Mem T) (c : Nat) : Adds m (m.read c).2.2 [c] := fun i ↦ by
  rw [Mem.cnt_read]; simp only [List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega

omit [GPowTable T] in
theorem adds_bump (m : Mem T) (c : Nat) : Adds m (m.bump c).2 [c] := fun i ↦ by
  rw [Mem.cnt_bump]; simp only [List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega

omit [GPowTable T] in
theorem okP_adds_putCounted (m : Mem T) (c : Nat) (v : E) :
    OkP (fun x : Nat × Mem T ↦ Adds m x.2 [c]) (m.putCounted c v) := fun x h i ↦ by
  rw [Mem.cnt_putCounted h]; simp only [List.count_cons, List.count_nil, beq_iff_eq]
  split_ifs <;> omega

omit [GPowTable T] in
theorem runArith_cnt (isXor : Bool) (m : Mem T) (r : Run) (a b c : Nat) :
    OkP (fun y : Mem T × Run ↦ Adds m y.1 [r.fp + a, r.fp + b, r.fp + c])
      (runArith isXor m r a b c) := by
  unfold runArith
  refine okP_bind (okP_cellAt _ _) fun aa haa ↦ okP_bind (okP_cellAt _ _) fun ab hab ↦
    okP_bind (okP_cellAt _ _) fun ac hac ↦ ?_
  subst haa hab hac
  extract_lets jp
  have hjp : ∀ m0 : Mem T, m0.cnt = m.cnt →
      OkP (fun y : Mem T × Run ↦ Adds m y.1 [r.fp + a, r.fp + b, r.fp + c]) (jp m0) := by
    intro m0 h0
    simp only [jp]
    have h1 := adds_read m0 (r.fp + a)
    rcases hr1 : m0.read (r.fp + a) with ⟨va, n1, m1⟩
    rw [hr1] at h1
    have h2 := adds_read m1 (r.fp + b)
    rcases hr2 : m1.read (r.fp + b) with ⟨vb, n2, m2⟩
    rw [hr2] at h2
    dsimp only at h1 h2 ⊢
    refine okP_bind (okP_adds_putCounted _ _ _) fun x hx ↦ okP_pure ?_
    exact ((h1.trans h2).trans hx).keep_left h0
  split
  · split
    · split
      · exact okP_throw _
      · exact okP_bind (okP_cnt_put _ _ _) hjp
    · exact hjp m rfl
  · exact hjp m rfl

theorem okP_cnt_gLogOr' (m : Mem T) (x : K) (b : Nat) (f : Fault) :
    OkP (fun y : Nat × Mem T ↦ y.1 = ((m.gLogBelow x b).1).getD 0 ∧ y.2.cnt = m.cnt)
      (m.gLogOr x b f) := by
  unfold Mem.gLogOr Mem.gLogBelow
  generalize GPowTable.logBelow m.g x b = q
  obtain ⟨k, t⟩ := q
  cases k
  · exact okP_throw _
  · exact okP_pure ⟨rfl, rfl⟩

theorem set_cnt (plan : Plan) (ks : Array KeccakState) (m : Mem T) (r : Run) (o : Nat) (k : E) :
    OkP (fun y : Mem T × Run × Array KeccakState ↦ Adds m y.1 [r.fp + o])
      (runOp plan ks m r (.set o k)) := by
  simp only [runOp]
  refine okP_bind (okP_cellAt _ _) fun c hc ↦ ?_
  subst hc
  exact okP_bind (okP_adds_putCounted _ _ _) fun x hx ↦ okP_pure hx

theorem jump_cnt (plan : Plan) (ks : Array KeccakState) (m : Mem T) (r : Run) (oc od of : Nat) :
    OkP (fun y : Mem T × Run × Array KeccakState ↦ Adds m y.1 [r.fp + oc, r.fp + od, r.fp + of])
      (runOp plan ks m r (.jump oc od of)) := by
  simp only [runOp]
  refine okP_bind (okP_cellAt _ _) fun ac hac ↦ okP_bind (okP_cellAt _ _) fun ad had ↦
    okP_bind (okP_cellAt _ _) fun af haf ↦ ?_
  subst hac had haf
  have h1 := adds_read m (r.fp + oc)
  rcases hr1 : m.read (r.fp + oc) with ⟨vc, n1, m1⟩
  rw [hr1] at h1
  dsimp only at h1 ⊢
  refine okP_bind (okP_any _) fun c _ ↦ ?_
  have h2 := adds_read m1 (r.fp + od)
  rcases hr2 : m1.read (r.fp + od) with ⟨vd, n2, m2⟩
  rw [hr2] at h2
  dsimp only at h2 ⊢
  refine okP_bind (okP_any _) fun d _ ↦ ?_
  have h3 := adds_read m2 (r.fp + of)
  rcases hr3 : m2.read (r.fp + of) with ⟨vf, n3, m3⟩
  rw [hr3] at h3
  dsimp only at h3 ⊢
  refine okP_bind (okP_any _) fun f _ ↦ ?_
  have h123 : Adds m m3 [r.fp + oc, r.fp + od, r.fp + of] := (h1.trans h2).trans h3
  split
  · refine okP_bind (okP_cnt_gLogOr _ _ _ _) fun ⟨pc, m4⟩ h4 ↦ ?_
    refine okP_bind (okP_cnt_gLogOr _ _ _ _) fun ⟨fp, m5⟩ h5 ↦ okP_pure ?_
    exact (h123.keep h4).keep h5
  · exact okP_pure h123

end Ops

end

end ProverAsm.Model.Execute
