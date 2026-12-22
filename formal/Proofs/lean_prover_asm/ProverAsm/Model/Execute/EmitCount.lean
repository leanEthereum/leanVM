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

theorem okP_cnt_derefA2 (m : Mem T) (p : E) (pAddr : K) (o2 : Nat) (hb : asBase p = some pAddr) :
    OkP (fun y : Nat × Mem T ↦ y.1 = derefFrom m p o2 ∧ y.2.cnt = m.cnt) (derefA2 m p pAddr o2) := by
  rcases hg : m.gLogBelow pAddr maxCells with ⟨ob, m'⟩
  have hc : m'.cnt = m.cnt := by
    have := Mem.cnt_gLogBelow (m := m) pAddr maxCells
    rw [hg] at this; exact this
  have hor := okP_cnt_gLogOr' m' (pAddr * g ^ o2) maxCells (.wildPointer p)
  have hor' : OkP (fun y : Nat × Mem T ↦ y.1 = ((m'.gLogBelow (pAddr * g ^ o2) maxCells).1).getD 0 ∧
      y.2.cnt = m.cnt) (m'.gLogOr (pAddr * g ^ o2) maxCells (.wildPointer p)) :=
    hor.mono fun _ h ↦ ⟨h.1, h.2.trans hc⟩
  simp only [derefA2, derefFrom, hb, hg]
  cases ob with
  | none => exact hor'
  | some b =>
    dsimp only
    split
    · exact okP_pure ⟨rfl, hc⟩
    · exact hor'

theorem okP_cnt_derefMode (m : Mem T) (r : Run) (a2 a3 : Nat) (mode : DerefMode) :
    OkP (fun m' : Mem T ↦ m'.cnt = m.cnt) (derefMode m r a2 a3 mode) := by
  cases mode with
  | cell => exact fun _ h ↦ Mem.cnt_derefCell h
  | pc => exact fun _ h ↦ (Mem.cnt_put h).trans (Mem.cnt_gNote _)
  | fp => exact fun _ h ↦ (Mem.cnt_put h).trans (Mem.cnt_gNote _)

theorem deref_cnt (plan : Plan) (ks : Array KeccakState) (m : Mem T) (r : Run) (o1 o2 o3 : Nat)
    (mode : DerefMode) :
    OkP (fun y : Mem T × Run × Array KeccakState ↦
        Adds m y.1 [r.fp + o1, derefTarget m (r.fp + o1) o2, r.fp + o3])
      (runOp plan ks m r (.deref o1 o2 o3 mode)) := by
  rw [runOp_deref]
  refine okP_bind (okP_cellAt _ _) fun a1 ha1 ↦ ?_
  subst ha1
  have h1 := adds_read m (r.fp + o1)
  have hT : derefTarget m (r.fp + o1) o2 = derefFrom (m.read (r.fp + o1)).2.2 (m.read (r.fp + o1)).1 o2 := rfl
  rcases hr : m.read (r.fp + o1) with ⟨p, n1, m1⟩
  rw [hr] at h1 hT
  dsimp only at h1 hT ⊢
  rw [hT]
  cases hb : asBase p with
  | none => exact okP_throw _
  | some pAddr =>
    dsimp only
    refine okP_bind (okP_cnt_derefA2 m1 p pAddr o2 hb) fun ⟨a2, m3⟩ ⟨ha2, hm3⟩ ↦ ?_
    dsimp only at ha2 hm3
    subst ha2
    refine okP_bind (okP_cellAt _ _) fun a3 ha3 ↦ ?_
    subst ha3
    refine okP_bind (okP_cnt_derefMode _ _ _ _ _) fun m4 h4 ↦ ?_
    refine okP_pure ?_
    exact (((h1.keep hm3).keep h4).trans (adds_bump _ _)).trans (adds_bump _ _)

omit [GPowTable T] in
/-- A fold of steps each adding one cell adds the cells. -/
theorem okP_adds_foldlM {α : Type} (cell : α → Nat) {f : Mem T → α → Except Fault (Mem T)}
    (hf : ∀ (m : Mem T) a, OkP (fun m' ↦ Adds m m' [cell a]) (f m a)) :
    ∀ (l : List α) (m : Mem T), OkP (fun m' ↦ Adds m m' (l.map cell)) (l.foldlM f m)
  | [], m => by
    simp only [List.foldlM_nil]
    exact okP_pure (adds_nil rfl)
  | a :: l, m => by
    simp only [List.foldlM_cons]
    exact okP_bind (hf m a) fun m1 h1 ↦ (okP_adds_foldlM cell hf l m1).mono fun _ h2 ↦ h1.trans h2

omit [GPowTable T] in
theorem okP_adds_keccakReads : ∀ (cs : List Nat) (m : Mem T),
    OkP (fun x : List (K × K) × Mem T ↦ Adds m x.2 cs) (keccakReads m cs)
  | [], m => by
    simp only [keccakReads]
    exact okP_pure (adds_nil rfl)
  | c :: cs, m => by
    have h1 := adds_read m c
    rcases hr : m.read c with ⟨w, n1, m1⟩
    rw [hr] at h1
    simp only [keccakReads, hr]
    split
    · exact okP_throw _
    · exact okP_bind (okP_adds_keccakReads cs m1) fun ⟨ws, m2⟩ h2 ↦ okP_pure (h1.trans h2)

omit [GPowTable T] in
theorem okP_adds_keccakWrite (m : Mem T) (base : Nat) (flags : KeccakFlags) (output : KeccakState) :
    OkP (fun m' : Mem T ↦ Adds m m' ((List.range flags.written).map (base + ·)))
      (keccakWrite m base flags output) := by
  unfold keccakWrite
  split
  · rename_i c hc
    refine okP_bind (Q := fun outs ↦ outs = (List.range flags.written).map (base + ·))
      (fun _ h ↦ except_mapM_map (fun _ _ hb ↦ cellAt_ok' hb) h) fun outs ho ↦ ?_
    subst ho
    dsimp only
    refine (okP_adds_foldlM Prod.fst (f := fun m (x : Nat × (K × K)) ↦ do
      let (_, m) ← m.putCounted x.1 (E.ofLimbs x.2.1 x.2.2 0); pure m) ?_ _ m).mono fun m' h ↦ ?_
    · intro m a
      exact okP_bind (okP_adds_putCounted _ _ _) fun x hx ↦ okP_pure hx
    · rwa [List.map_fst_zip] at h
      simp [placeValue]
  · refine (okP_adds_foldlM (fun j ↦ base + j) ?_ _ m)
    intro m j
    exact okP_bind (okP_cellAt _ _) fun c hc ↦ by
      subst hc
      exact okP_bind (okP_adds_putCounted _ _ _) fun x hx ↦ okP_pure hx

theorem keccak_cnt (plan : Plan) (ks : Array KeccakState) (m : Mem T) (r : Run)
    (mo : Vector Nat 4) (tail b8 cap out : Nat) (x : Vector Nat 2) (flags : KeccakFlags) :
    OkP (fun y : Mem T × Run × Array KeccakState ↦ Adds m y.1
        (((List.range 17).map fun c ↦
            let (o, s) := cellParts (keccakOffsets mo tail b8 cap out x) c; r.fp + o + s) ++
          (List.range flags.written).map fun j ↦ r.fp + out + j))
      (runOp plan ks m r (.keccak mo tail b8 cap out x flags)) := by
  simp only [runOp]
  refine okP_bind (Q := fun cs ↦ cs = (List.range 17).map fun c ↦
      let (o, s) := cellParts (keccakOffsets mo tail b8 cap out x) c; r.fp + o + s)
    (fun _ h ↦ except_mapM_map (fun c b hb ↦ ?_) h) fun cells hc ↦ ?_
  · have e := cellAt_cellAt r.fp (cellParts (keccakOffsets mo tail b8 cap out x) c).1
      (cellParts (keccakOffsets mo tail b8 cap out x) c).2
    change (cellAt r.fp (cellParts (keccakOffsets mo tail b8 cap out x) c).1 >>= fun a ↦
      cellAt a (cellParts (keccakOffsets mo tail b8 cap out x) c).2) = _ at hb
    rw [e] at hb
    rw [cellAt_ok' hb]
    exact (Nat.add_assoc _ _ _).symm
  subst hc
  refine okP_bind (okP_adds_keccakReads _ m) fun ⟨reads, m1⟩ h1 ↦ ?_
  cases hk : keccakInputOf flags reads with
  | none => exact okP_throw _
  | some lanes =>
    dsimp only
    refine okP_bind (okP_cellAt _ _) fun base hb ↦ ?_
    subst hb
    refine okP_bind (okP_adds_keccakWrite m1 _ flags _) fun m2 h2 ↦ okP_pure ?_
    exact h1.trans h2

/-- **An instruction adds the cells `emitOf` names.** -/
theorem runOp_cnt (plan : Plan) (prog : LeanIsaProgram) (ks : Array KeccakState) (m : Mem T)
    (r : Run) (op : Op) :
    OkP (fun y : Mem T × Run × Array KeccakState ↦ Adds m y.1 (emitOf prog m r op).cells)
      (runOp plan ks m r op) := by
  cases op with
  | xor a b c =>
    simp only [runOp]
    exact okP_bind (runArith_cnt true m r a b c) fun y hy ↦ okP_pure hy
  | mul a b c =>
    simp only [runOp]
    exact okP_bind (runArith_cnt false m r a b c) fun y hy ↦ okP_pure hy
  | set o k => exact (set_cnt plan ks m r o k).mono fun _ h ↦ h
  | deref o1 o2 o3 mode => exact (deref_cnt plan ks m r o1 o2 o3 mode).mono fun _ h ↦ h
  | jump oc od of => exact (jump_cnt plan ks m r oc od of).mono fun _ h ↦ h
  | keccak mo tail b8 cap out x flags =>
    exact (keccak_cnt plan ks m r mo tail b8 cap out x flags).mono fun _ h ↦ h

/-- **A step adds the cells it hands the trace**: `stepAt` past its hints and cover. -/
theorem stepAt_cnt (plan : Plan) (prog : LeanIsaProgram) {ks : Array KeccakState} {m : Mem T} {r : Run}
    {m' : Mem T} {r' : Run} {ks' : Array KeccakState}
    (h : stepAt plan ks m r = .ok (m', r', ks')) :
    Adds m m' (stepEmit plan prog m r).cells := by
  rw [stepAt_eq] at h
  simp only [bind, Except.bind] at h
  rcases he : (plan.hintsAt r.pc).foldlM hintStep (m, r) with e | ⟨m1, r1⟩
  · rw [he] at h; cases h
  rw [he] at h
  have hc : m1.cnt = m.cnt := hintsFold_cnt he
  have hfrom : stepFrom plan m r = some (m1.gGrow (max (r1.pc + 2) r1.fp),
      { r1 with bytecodeCount := fun i ↦
        (if i = r1.pc then r1.bytecodeCount i + 1 else r1.bytecodeCount i) }) := by
    unfold stepFrom; rw [he]
  have hs : stepEmit plan prog m r = emitOf prog (m1.gGrow (max (r1.pc + 2) r1.fp))
      { r1 with bytecodeCount := fun i ↦
        (if i = r1.pc then r1.bytecodeCount i + 1 else r1.bytecodeCount i) } (plan.prog[r1.pc]!) := by
    unfold stepEmit; rw [hfrom]
  rw [hs]
  exact (runOp_cnt plan prog ks _ _ _ _ h).keep_left hc

/-- **`walkStep` adds the cells it hands the trace.** -/
theorem walkStep_cnt (plan : Plan) (prog : LeanIsaProgram) {ks : Array KeccakState} {m : Mem T}
    {r : Run} {m' : Mem T} {r' : Run} {ks' : Array KeccakState}
    (h : walkStep plan ks m r = .ok (m', r', ks')) : Adds m m' (stepEmit plan prog m r).cells := by
  unfold walkStep at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i x hx
      cases h
      exact stepAt_cnt plan prog hx

/-- **`walk`'s final counts**: each cell's count is its count before plus the times it appears among
the cells of the steps handed the trace (`walkEmits`). -/
theorem walk_cnt (plan : Plan) (prog : LeanIsaProgram) (stop : Stop) (ks : Array KeccakState)
    (m : Mem T) (r : Run) :
    ∀ {b : Bool} {m' : Mem T} {r' : Run} {ks' : Array KeccakState},
      walk plan stop ks m r = .ok (b, m', r', ks') →
      Adds m m' ((walkEmits plan prog stop ks m r).flatMap (·.cells)) := by
  intro b m' r' ks' h
  rcases hh : walkHead plan r with e | hd
  · rw [walk, hh] at h; cases h
  cases hd
  · cases hs : plan.reached stop r
    · rcases hw : walkStep plan ks m r with e | ⟨m1, r1, ks1⟩
      · rw [walk] at h
        simp only [hh, hs, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · cases h
        · rename_i x hx; rw [hw] at hx; cases hx
      · have := walkStep_steps hw
        rw [walk_eq_step hh hs, hw] at h
        rw [walkEmits_eq_step hh hs hw]
        simp only [List.flatMap_cons]
        exact (walkStep_cnt plan prog hw).trans (walk_cnt plan prog stop _ _ _ (by simpa [Except.bind] using h))
    · rw [walk] at h
      simp only [hh, hs, ↓reduceIte] at h
      cases h
      rw [walkEmits]
      simp only [hh, hs, ↓reduceIte, List.flatMap_nil]
      exact adds_nil rfl
  · rw [walk] at h
    simp only [hh] at h
    cases h
    rw [walkEmits]
    simp only [hh, List.flatMap_nil]
    exact adds_nil rfl
termination_by maxSteps - r.steps
decreasing_by have := walkStep_steps hw; omega

end Ops

end

end ProverAsm.Model.Execute
