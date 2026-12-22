module

public import ProverAsm.Model.Execute.Hints

/-!
# The model's `KECCAK` against the statement's

The `KECCAK` arm of the model's `runOp` (`ProverAsm.Model.Execute.Model`) simulates the
statement's (`Exec.runOp`, `formal/Spec/Prover/Execute.lean`) under `StRelG` and `OpRel`
(`runOp_keccakE`, failing alike; `runOp_keccak` forgets the faults):

* the cells: the model's `cellAt` is the statement's, its fault `outOfMemory` (`cellAt_eq`); the
  seventeen read cells `cellAt (cellAt fp o) s` are `cellAt fp (o + s)` (`cellAt_cellAt`), the
  statement's offsets by `OpRel`;
* the reads: `keccakReads`, which reads a cell and then checks its top limb, against the
  statement's reads of all seventeen cells and `keccakInput`'s check of their top limbs
  (`keccakReads_sim`); an unwritten read leaves the model in a `Mem.Bad` state;
* the input: `keccakInputOf` on the reads' two low limbs is `keccakInput` on the words read
  (`keccakInputOf_eq`);
* the writes: a placed write's `placeValue`, zipped with its cells, is the statement's words
  (`zip_placeValue`); `putCounted` is the statement's `put` (`putCounted_mem_sim`), so the two folds of
  writes agree (`foldlM_sim`); the statement covers the read cells after its writes, the model
  before, which commute (`foldlM_ensure`).

`runOp_keccak_reads`: a `KECCAK` keeps the step count and the next free cell, and only appends to the unwritten reads.
-/

namespace ProverAsm.Model.Execute

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

variable {T : Type}

/-! ## The cells -/

/-- The model's `cellAt` is the statement's: both fail with `outOfMemory` past `maxCells`. -/
theorem cellAt_eq (b o : Nat) : cellAt b o = (Exec.cellAt b o).mapError fun _ ↦ .outOfMemory := by
  unfold cellAt runAt Exec.cellAt
  by_cases h : b + o < Exec.maxCells
  · rw [ite_eq_left h, ite_eq_left (by unfold maxCells; unfold Exec.maxCells at h; omega)]; rfl
  · rw [ite_eq_right h, ite_eq_right (by unfold maxCells; unfold Exec.maxCells at h; omega)]; rfl

/-- A read cell of `KECCAK`, `cellAt (cellAt b o) s`, is `cellAt b (o + s)`. -/
theorem cellAt_cellAt (b o s : Nat) : (do cellAt (← cellAt b o) s) = cellAt b (o + s) := by
  unfold cellAt runAt
  by_cases h : b + (o + s) + 1 ≤ maxCells
  · rw [ite_eq_left (by omega), ite_eq_left h]
    show (if b + o + s + 1 ≤ maxCells then pure (b + o + s) else throw Fault.outOfMemory) = _
    rw [ite_eq_left (by omega), Nat.add_assoc]
  · rw [ite_eq_right h]
    by_cases h' : b + o + 1 ≤ maxCells
    · rw [ite_eq_left h']
      show (if b + o + s + 1 ≤ maxCells then pure (b + o + s) else throw Fault.outOfMemory) = _
      rw [ite_eq_right (by omega)]
    · rw [ite_eq_right h']; rfl

/-- `mapM` of a function that is another's with its faults mapped. -/
private theorem mapM_mapError {α β ε ε' : Type} {f : α → Except ε β} {f' : α → Except ε' β}
    (φ : ε' → ε) (hf : ∀ a, f a = (f' a).mapError φ) :
    ∀ l : List α, l.mapM f = (l.mapM f').mapError φ
  | [] => rfl
  | a :: l => by
    rw [List.mapM_cons, List.mapM_cons, hf, mapM_mapError φ hf l]
    cases f' a <;> [rfl; cases l.mapM f' <;> rfl]

/-! ## The reads -/

private theorem read_ensure (sm : Exec.Mem) (c : Nat) : (sm.ensure c).read = sm.read := rfl

private theorem peek_foldl_ensure (sm : Exec.Mem) (cs : List Nat) :
    (cs.foldl Exec.Mem.ensure sm).peek = sm.peek := by
  induction cs generalizing sm with
  | nil => rfl
  | cons c cs ih => exact ih (sm.ensure c)

/-- `keccakReads` records the cells it reads unwritten after the ones before. -/
theorem keccakReads_reads : ∀ {rm : Mem T} {cs : List Nat} {x}, keccakReads rm cs = .ok x →
    ∃ l, x.2.unwrittenReads = rm.unwrittenReads ++ l
  | _, [], _, hx => by cases hx; exact ⟨#[], by simp⟩
  | rm, c :: cs, x, hx => by
    simp only [keccakReads, bind, Except.bind] at hx
    split_ifs at hx
    split at hx
    · cases hx
    · rename_i y hy
      cases hx
      obtain ⟨l, hl⟩ := keccakReads_reads hy
      obtain ⟨l', hl'⟩ := Mem.reads_read (m := rm) c
      exact ⟨l' ++ l, by simp only [hl, hl', Array.append_assoc]⟩

/-- `keccakReads` past an unwritten read stays past it. -/
theorem keccakReads_bad {rm : Mem T} (h : Mem.Bad rm) {cs : List Nat} {x}
    (hx : keccakReads rm cs = .ok x) : Mem.Bad x.2 := by
  obtain ⟨l, hl⟩ := keccakReads_reads hx
  unfold Mem.Bad at *
  rw [hl, Ne, Array.append_eq_empty_iff]
  exact fun h' ↦ h h'.1

/-- `keccakReads` fails only on a word whose top limb is not zero. -/
theorem keccakReads_error : ∀ {rm : Mem T} {cs : List Nat} {e : Fault},
    keccakReads rm cs = .error e → e = .keccakInput
  | _, [], _, h => by cases h
  | rm, c :: cs, e, h => by
    simp only [keccakReads, bind, Except.bind] at h
    split_ifs at h
    · cases h; rfl
    · split at h
      · cases h; exact keccakReads_error (by assumption)
      · cases h

/-- `keccakReads` against the statement's reads of the same cells: where those succeed, the model
fails if a word's top limb is not zero, else reads their two low limbs, related to the statement's
memory with the cells covered; where one fails, the model fails or is past an unwritten read. -/
theorem keccakReads_sim (H : MemFacts T) :
    ∀ (cs : List Nat) {rm : Mem T} {sm : Exec.Mem}, MemRel rm sm →
      match cs.mapM sm.read with
      | .ok ws =>
        if ∀ w ∈ ws, w.c2 = 0 then
          ∃ rm', keccakReads rm cs = .ok (ws.map fun w ↦ (w.c0, w.c1), rm') ∧
            MemRel rm' (cs.foldl Exec.Mem.ensure sm) ∧ rm'.g = rm.g
        else ∃ e, keccakReads rm cs = .error e
      | .error _ => (∃ e, keccakReads rm cs = .error e) ∨
          ∃ x, keccakReads rm cs = .ok x ∧ Mem.Bad x.2
  | [], rm, sm, h => by
    show if ∀ w ∈ ([] : List E), w.c2 = 0 then _ else _
    rw [ite_eq_left (by simp)]
    exact ⟨rm, rfl, h, rfl⟩
  | c :: cs, rm, sm, h => by
    obtain ⟨hg, hr⟩ := H.read (c := c) h
    rw [List.mapM_cons]
    simp only [keccakReads, bind, Except.bind]
    revert hr
    rcases sm.read c with e | v
    · -- the statement's read fails: the model is past an unwritten read
      intro hr
      dsimp only
      split_ifs
      · exact .inl ⟨_, rfl⟩
      · split
        · exact .inl ⟨_, rfl⟩
        · rename_i y hy
          have := keccakReads_bad hr hy
          exact .inr ⟨_, rfl, this⟩
    · rintro ⟨hv, hr⟩
      have ih := keccakReads_sim H cs hr
      rw [read_ensure] at ih
      revert ih
      rcases cs.mapM sm.read with e | ws
      · intro ih
        dsimp only at ih ⊢
        split_ifs
        · exact .inl ⟨_, rfl⟩
        · rcases ih with ⟨e', he⟩ | ⟨x, hx, hb⟩
          · exact .inl ⟨e', by rw [he]⟩
          · exact .inr ⟨(((rm.read c).1.c0, (rm.read c).1.c1) :: x.1, x.2), by rw [hx]; rfl, hb⟩
      · intro ih
        dsimp only [pure, Except.pure] at ih ⊢
        rw [hv]
        have cons_iff : (∀ w ∈ v :: ws, w.c2 = 0) ↔ v.c2 = 0 ∧ ∀ w ∈ ws, w.c2 = 0 :=
          List.forall_mem_cons
        by_cases h0 : v.c2 = 0
        · by_cases hws : ∀ w ∈ ws, w.c2 = 0
          · rw [ite_eq_left hws] at ih
            obtain ⟨rm', he, hrel, hg'⟩ := ih
            rw [ite_eq_left (cons_iff.2 ⟨h0, hws⟩), ite_eq_right (not_not.2 h0), he]
            exact ⟨rm', rfl, hrel, hg'.trans hg⟩
          · rw [ite_eq_right hws] at ih
            obtain ⟨e', he⟩ := ih
            rw [ite_eq_right fun h' ↦ hws (cons_iff.1 h').2,
              ite_eq_right (not_not.2 h0), he]
            exact ⟨e', rfl⟩
        · rw [ite_eq_right fun h' ↦ h0 (cons_iff.1 h').1, ite_eq_left h0]
          exact ⟨_, rfl⟩

/-! ## The input -/

/-- `keccakInputOf` on the two low limbs of words whose top limbs are zero is `keccakInput` on the
words. -/
theorem keccakInputOf_eq (flags : KeccakFlags) (words : List E) (h : ∀ w ∈ words, w.c2 = 0) :
    keccakInputOf flags (words.map fun w ↦ (w.c0, w.c1)) =
      keccakInput flags fun c ↦ words.getD c.val 0 := by
  unfold keccakInputOf
  congr 1
  funext c
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases hw : words[c.val]? with _ | w
  · rfl
  · obtain ⟨w0, w1, w2⟩ := w
    have : w2 = 0 := h _ (List.mem_of_getElem? hw)
    subst this
    rfl

/-- `keccakInput` fails on a cell whose top limb is not zero. -/
private theorem keccakInput_eq_none (flags : KeccakFlags) {cells : Fin 17 → E}
    (h : ∃ c, (cells c).limb 2 ≠ 0) : keccakInput flags cells = none := by
  unfold keccakInput
  rw [guard, ite_eq_right (by simpa using h)]
  rfl

/-- A successful `mapM` keeps the length. -/
private theorem mapM_length {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' → l'.length = l.length
  | [], l', h => by cases h; rfl
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    rcases hfa : f a with e | b <;> rw [hfa] at h
    · cases h
    · rcases hl : l.mapM f with e | bs <;> rw [hl] at h
      · cases h
      · cases h
        exact congrArg (· + 1) (mapM_length hl)

/-! ## The writes -/

/-- `placeValue` on cells `outs` holding `w`, zipped with `outs`: cell `outs[k]` gets the words
`2k` and `2k + 1` of the cells' low limbs' bytes with the output's value at byte `2c`, as in the
statement's placed write. -/
theorem zip_placeValue (outs : List Nat) (w : Nat → E) (output : KeccakState) (c : Fin 8) :
    outs.zip (placeValue (outs.map fun a ↦ ((w a).c0, (w a).c1)) output c) =
      let low (v : E) : List UInt8 := K.toBytes (v.limb 0) ++ K.toBytes (v.limb 1)
      let bytes := outs.flatMap fun a ↦ low (w a)
      let bytes := bytes.take (2 * c.val) ++ outputValue output ++
        bytes.drop (2 * c.val + keccakValueBytes)
      let word (i : Nat) : K := K.ofLane (LeanVM.Protocol.KeccakHash.littleEndianLane bytes i)
      outs.zipIdx.map fun (a, k) ↦ (a, word (2 * k), word (2 * k + 1)) := by
  simp only [placeValue, List.length_map, List.flatMap_map, List.zipIdx_eq_zip_range',
    ← List.range_eq_range', List.zip_map_right]
  rfl

/-- The statement's `put` lands its cell covered. -/
private theorem ensure_of_put {sm sm' : Exec.Mem} {c : Nat} {v : E} (h : sm.put c v = .ok sm') :
    sm'.ensure c = sm' := by
  have key : ∀ m : Exec.Mem, c < m.used → m.ensure c = m := fun m hm ↦ by
    obtain ⟨cells, vals, members, links, used⟩ := m
    simp only [Exec.Mem.ensure, Exec.Mem.mk.injEq, true_and]
    simp only at hm
    omega
  have hu : c < (sm.ensure c).used := by rw [Exec.Mem.ensure_used]; omega
  rw [Exec.Mem.put_eq] at h
  split at h
  · split_ifs at h; cases h; exact key _ hu
  · split at h
    · split_ifs at h; cases h; exact key _ hu
    · cases h; exact key _ hu
  · cases h; exact key _ (by rw [Exec.Mem.setCell_used]; exact hu)

/-- `putCounted`, its count dropped, is the statement's `put`. -/
theorem putCounted_mem_sim (H : MemFacts T) {rm : Mem T} {sm : Exec.Mem} (h : MemRel rm sm)
    (a : Nat) (v : E) :
    SimE' (fun rm' sm' ↦ MemRel rm' sm' ∧ rm'.g = rm.g)
      (do let (_, m) ← rm.putCounted a v; pure m) (sm.put a v) := by
  have hp := put_simE H (c := a) (v := v) h
  unfold SimE' SimE SimG at hp ⊢
  simp only [Mem.putCounted, bind, Except.bind]
  rcases hs : sm.put a v with e | sm'
  · rw [hs] at hp
    rcases hp with ⟨e, he, hm⟩ | ⟨_, _, _, hf⟩
    · exact .inl ⟨e, by rw [he], hm⟩
    · exact hf.elim
  · rw [hs] at hp
    obtain ⟨rm', he, hrel, hg⟩ := hp
    obtain ⟨hb, hbg⟩ := H.bump (c := a) hrel
    rw [ensure_of_put hs] at hb
    exact ⟨_, by rw [he]; rfl, hb, hbg.trans hg⟩

/-- Two folds whose steps simulate each other simulate each other. -/
theorem foldlM_sim {α : Type} {G : Mem T → α → Except Fault (Mem T)}
    {F : Exec.Mem → α → Except Exec.Fault Exec.Mem}
    (hs : ∀ {rm sm} x, MemRel rm sm →
      SimE' (fun rm' sm' ↦ MemRel rm' sm' ∧ rm'.g = rm.g) (G rm x) (F sm x)) :
    ∀ (l : List α) {rm : Mem T} {sm : Exec.Mem}, MemRel rm sm →
      SimE' (fun rm' sm' ↦ MemRel rm' sm' ∧ rm'.g = rm.g) (l.foldlM G rm)
        (l.foldlM F sm)
  | [], rm, sm, h => ⟨rm, rfl, h, rfl⟩
  | x :: l, rm, sm, h => by
    have hx := hs x h
    unfold SimE' SimE SimG at hx ⊢
    simp only [List.foldlM_cons, bind, Except.bind]
    rcases hF : F sm x with e | sm'
    · rw [hF] at hx
      rcases hx with ⟨e, he, hm⟩ | ⟨_, _, _, hf⟩
      · exact .inl ⟨e, by rw [he], hm⟩
      · exact hf.elim
    · rw [hF] at hx
      obtain ⟨rm', he, hrel, hg⟩ := hx
      have hl := foldlM_sim hs l hrel
      unfold SimE' SimE SimG at hl
      rw [he]
      dsimp only
      split at hl
      · obtain ⟨rm'', he', hrel', hg'⟩ := hl
        exact ⟨rm'', he', hrel', hg'.trans hg⟩
      · exact hl

/-- A fold of steps that commute with `ensure d` commutes with it. -/
private theorem foldlM_ensure {α : Type} {F : Exec.Mem → α → Except Exec.Fault Exec.Mem} (d : Nat)
    (hF : ∀ m x, F (m.ensure d) x = (F m x).map (·.ensure d)) :
    ∀ (l : List α) (m : Exec.Mem), l.foldlM F (m.ensure d) = (l.foldlM F m).map (·.ensure d)
  | [], _ => rfl
  | x :: l, m => by
    simp only [List.foldlM_cons, bind, Except.bind, hF]
    cases F m x <;> [rfl; exact foldlM_ensure d hF l _]

/-- A fold of steps that commute with `ensure` commutes with covering a list of cells. -/
private theorem foldlM_foldl_ensure {α : Type} {F : Exec.Mem → α → Except Exec.Fault Exec.Mem}
    (hF : ∀ d m x, F (m.ensure d) x = (F m x).map (·.ensure d)) (l : List α) :
    ∀ (cs : List Nat) (m : Exec.Mem),
      l.foldlM F (cs.foldl Exec.Mem.ensure m) = (l.foldlM F m).map (cs.foldl Exec.Mem.ensure ·)
  | [], m => by show l.foldlM F m = _; cases l.foldlM F m <;> rfl
  | d :: cs, m => by
    rw [List.foldl_cons, foldlM_foldl_ensure hF l cs, foldlM_ensure d (hF d)]
    cases l.foldlM F m <;> rfl

private theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

private theorem mapError_ok {ε ε' α : Type} (a : α) (f : ε → ε') :
    (Except.ok a : Except ε α).mapError f = .ok a := rfl

private theorem bind_pure_eq_map {ε α β : Type} (X : Except ε α) (f : α → β) :
    (do let a ← X; return f a) = X.map f := by
  cases X <;> rfl

private theorem cellAt_add (b o k : Nat) : Exec.cellAt (b + o) k = Exec.cellAt b (o + k) := by
  unfold Exec.cellAt; rw [Nat.add_assoc]

/-- A step of the statement's unplaced write commutes with `ensure`. -/
private theorem put_cellAt_ensure (fp out : Nat) (v : Nat → E) (d : Nat) (m : Exec.Mem) (k : Nat) :
    (do (m.ensure d).put (← Exec.cellAt fp (out + k)) (v k)) =
      (do m.put (← Exec.cellAt fp (out + k)) (v k)).map (fun m' : Exec.Mem ↦ m'.ensure d) := by
  cases Exec.cellAt fp (out + k)
  · rfl
  · exact Exec.Mem.put_ensure _ _ _ _

/-- `keccakWrite` at cell `fp + out` is the statement's write of a `KECCAK`'s output, followed by
its cover of the read cells `cells`, from a memory related to the statement's with `cells`
covered. -/
theorem keccakWrite_sim (H : MemFacts T) {rm : Mem T} {sm : Exec.Mem} {cells : List Nat}
    (h : MemRel rm (cells.foldl Exec.Mem.ensure sm)) (fp out : Nat) (flags : KeccakFlags)
    (output : KeccakState) :
    SimE' (fun rm' sm' ↦ MemRel rm' sm' ∧ rm'.g = rm.g)
      (keccakWrite rm (fp + out) flags output)
      (do
        let m ← match flags.place with
          | some c => do
            let outs ← (List.range (placedCells c)).mapM fun k ↦ Exec.cellAt fp (out + k)
            let low (v : E) : List UInt8 := K.toBytes (v.limb 0) ++ K.toBytes (v.limb 1)
            let bytes := outs.flatMap fun a ↦ low (sm.peek a)
            let bytes := bytes.take (2 * c.val) ++ outputValue output ++
              bytes.drop (2 * c.val + keccakValueBytes)
            let word (i : Nat) : K := K.ofLane (LeanVM.Protocol.KeccakHash.littleEndianLane bytes i)
            outs.zipIdx.foldlM
              (fun m (a, k) ↦ m.put a (E.ofLimbs (word (2 * k)) (word (2 * k + 1)) 0)) sm
          | none => (List.range flags.written).foldlM (fun m k ↦ do
              m.put (← Exec.cellAt fp (out + k)) (cellsOfState output flags.outOdd
                ⟨k % 13, Nat.mod_lt _ (by decide)⟩)) sm
        return cells.foldl Exec.Mem.ensure m) := by
  unfold keccakWrite
  rcases hp : flags.place with _ | c <;> dsimp only
  · rw [bind_pure_eq_map, ← foldlM_foldl_ensure (fun d m k ↦ put_cellAt_ensure fp out
      (fun k ↦ cellsOfState output flags.outOdd ⟨k % 13, Nat.mod_lt _ (by decide)⟩) d m k)]
    refine foldlM_sim (fun {rm' sm'} j hrel ↦ ?_) _ h
    rw [cellAt_eq, ← cellAt_add]
    show SimE' _ (do let (_, m) ← rm'.putCounted (← _) _; pure m) _
    cases hc : Exec.cellAt (fp + out) j
    · rw [Exec.cellAt_error hc]; exact .inl ⟨_, rfl, .inr rfl⟩
    · exact putCounted_mem_sim H hrel _ _
  · have hw : flags.written = placedCells c := by
      simp only [KeccakFlagBits.written, hp]
    have hpeek : rm.word = sm.peek :=
      funext fun a ↦ (H.word h).trans (congrFun (peek_foldl_ensure sm cells) a)
    rw [hw, mapM_mapError _ (cellAt_eq (fp + out)), hpeek]
    simp only [← cellAt_add]
    rcases hc : (List.range (placedCells c)).mapM (Exec.cellAt (fp + out)) with e | outs
    · rw [mapM_error (fun _ _ h ↦ Exec.cellAt_error h) hc]; exact .inl ⟨_, rfl, .inr rfl⟩
    · rw [mapError_ok, ok_bind, ok_bind, bind_pure_eq_map]
      show SimE' _ ((outs.zip (placeValue (outs.map _) output c)).foldlM _ rm) (Except.map _ _)
      rw [zip_placeValue, List.foldlM_map, ← foldlM_foldl_ensure]
      · refine foldlM_sim (fun {rm' sm'} p hrel ↦ ?_) _ h
        obtain ⟨a, k⟩ := p
        exact putCounted_mem_sim H hrel _ _
      · intro d m x
        exact Exec.Mem.put_ensure _ _ _ _

/-- `keccakWrite` records no unwritten read. -/
theorem keccakWrite_reads {rm rm' : Mem T} {base : Nat} {flags : KeccakFlags}
    {output : KeccakState} (hw : keccakWrite rm base flags output = .ok rm') :
    rm'.unwrittenReads = rm.unwrittenReads := by
  have step : ∀ {m m' : Mem T} {a : Nat} {v : E},
      (do let (_, m) ← m.putCounted a v; pure m) = Except.ok m' →
        m'.unwrittenReads = m.unwrittenReads := by
    intro m m' a v he
    simp only [Mem.putCounted, bind, Except.bind] at he
    rcases h1 : m.put a v with e | m1 <;> rw [h1] at he <;> dsimp only [pure, Except.pure] at he
    · cases he
    · cases he
      rw [Mem.reads_bump, Mem.reads_put h1]
  have fold : ∀ {α : Type} {G : Mem T → α → Except Fault (Mem T)},
      (∀ {m m' : Mem T} x, G m x = .ok m' → m'.unwrittenReads = m.unwrittenReads) →
      ∀ (l : List α) {m m' : Mem T}, l.foldlM G m = .ok m' →
        m'.unwrittenReads = m.unwrittenReads := by
    intro α G hG l
    induction l with
    | nil => intro m m' he; cases he; rfl
    | cons x l ih =>
      intro m m' he
      simp only [List.foldlM_cons, bind, Except.bind] at he
      split at he
      · cases he
      · rename_i m1 h1
        rw [ih he, hG x h1]
  unfold keccakWrite at hw
  split at hw
  · simp only [bind, Except.bind] at hw
    split at hw
    · cases hw
    · exact fold (fun _ he ↦ step he) _ hw
  · refine fold (fun j he ↦ ?_) _ hw
    simp only [bind, Except.bind] at he
    split at he
    · cases he
    · exact step he

/-- `keccakWrite` keeps a state past an unwritten read past it. -/
theorem keccakWrite_bad {rm rm' : Mem T} (h : Mem.Bad rm) {base : Nat} {flags : KeccakFlags}
    {output : KeccakState} (hw : keccakWrite rm base flags output = .ok rm') : Mem.Bad rm' := by
  unfold Mem.Bad; rw [keccakWrite_reads hw]; exact h

/-! ## The arm -/

/-- Bind past related results, the continuations possibly past an unwritten read. -/
theorem sim_bind_bad {α β γ δ : Type} {bad : γ → Prop} {R : α → β → Prop}
    {S : γ → δ → Prop} {re : Except Fault α} {se : Except Exec.Fault β} {f : α → Except Fault γ}
    {f' : β → Except Exec.Fault δ} (h : SimE' R re se) (hf : ∀ a b, R a b → SimE bad S (f a) (f' b)) :
    SimE bad S (re >>= f) (se >>= f') := by
  cases se with
  | error e =>
    obtain ⟨e, rfl, hm⟩ | ⟨_, _, _, ⟨⟩⟩ := h
    exact .inl ⟨e, rfl, hm⟩
  | ok b =>
    obtain ⟨a, rfl, hab⟩ := h
    exact hf a b hab

/-- The cell checks agree, at cell `b + o`. -/
private theorem cellAt_sim_eq (b o : Nat) :
    SimE' (fun c c' ↦ c = b + o ∧ c' = b + o) (cellAt b o) (Exec.cellAt b o) := by
  unfold cellAt runAt Exec.cellAt maxCells Exec.maxCells
  split_ifs
  · exact simG_pure ⟨rfl, rfl⟩
  · omega
  · omega
  · exact simE_throw rfl

/-- `keccakInput` on the words of a list of seventeen fails if one's top limb is not zero. -/
private theorem keccakInput_getD_none (flags : KeccakFlags) {ws : List E} (hlen : ws.length = 17)
    (hz : ¬∀ w ∈ ws, w.c2 = 0) : keccakInput flags (fun c ↦ ws.getD c.val 0) = none := by
  obtain ⟨w, hw', hw0⟩ : ∃ w ∈ ws, w.c2 ≠ 0 := by simpa using hz
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw'
  refine keccakInput_eq_none flags ⟨⟨i, hlen ▸ hi⟩, ?_⟩
  show (ws.getD i 0).limb 2 ≠ 0
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact hw0

/-- **The `KECCAK` arm.** Under `StRelG`, the model's `KECCAK` simulates the statement's decoded
one (`OpRel`): where the statement succeeds, the model does, related; where it fails, the model
fails or has read an unwritten cell. -/
theorem runOp_keccakE [GPowTable T] [LawfulGPowTable T] (H : MemFacts T) {names : Array String}
    {C : Exec.Ctx} {plan : Plan} {ks : Array KeccakState} {m : Mem T} {r : Run} {s : Exec.St}
    {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags}
    {op' : Exec.Op} (h : StRelG names C m r s) (hop : OpRel (.keccak mo tail b8 cap out x flags) op') :
    SimE (fun y ↦ Mem.Bad y.1) (fun y s' ↦ StRelG names C y.1 y.2.1 s')
      (runOp plan ks m r (.keccak mo tail b8 cap out x flags)) (Exec.runOp C s op') := by
  rcases hop with _ | _ | _ | _ | _ | ⟨_, _, _, _, _, _, _, ins, hins⟩
  have hfp : r.fp = s.fp := h.1.fp
  have hcells : (List.range 17).mapM (fun c ↦ do
      cellAt (← cellAt r.fp (cellParts (keccakOffsets mo tail b8 cap out x) c).1)
        (cellParts (keccakOffsets mo tail b8 cap out x) c).2) =
      (ins.toList.mapM (Exec.cellAt s.fp)).mapError fun _ ↦ Fault.outOfMemory := by
    rw [← mapM_mapError _ (cellAt_eq s.fp), hins, List.mapM_map, hfp]
    congr 1
    funext c
    exact cellAt_cellAt _ _ _
  simp only [runOp, Exec.runOp]
  refine sim_bind_bad (R := fun c c' ↦ c = c' ∧ c'.length = 17) ?_ ?_
  · rw [hcells]
    rcases hc : ins.toList.mapM (Exec.cellAt s.fp) with e | cs
    · rw [mapM_error (fun _ _ h ↦ Exec.cellAt_error h) hc]; exact .inl ⟨_, rfl, .inr rfl⟩
    · exact simG_pure ⟨rfl, (mapM_length hc).trans (by simp [hins])⟩
  rintro cells _ ⟨rfl, hlen⟩
  have hinp := keccakInputOf_eq flags
  have hnone : ∀ ws : List E, ws.length = 17 → ¬(∀ w ∈ ws, w.c2 = 0) →
      keccakInput flags (fun c ↦ ws.getD c.val 0) = none :=
    fun _ ↦ keccakInput_getD_none flags
  generalize keccakInputOf flags = inp at hinp ⊢
  generalize keccakInput flags = inp' at hinp hnone ⊢
  have hr := keccakReads_sim H cells h.1.mem
  revert hr
  rcases hw : cells.mapM s.mem.read with e | ws <;> dsimp only <;> intro hr
  · -- an unwritten read: the model fails or is past it
    obtain ⟨c, rfl⟩ : ∃ c, e = .unwrittenRead c :=
      ⟨_, mapM_error (P := fun e ↦ ∃ c, e = .unwrittenRead c)
        (fun _ _ h ↦ ⟨_, Exec.Mem.read_error h⟩) hw |>.choose_spec⟩
    refine simE_of_unwritten ?_
    rcases hr with ⟨e', he⟩ | ⟨⟨reads, rm'⟩, hy, hb⟩
    · rw [he]; exact .inl ⟨e', rfl⟩
    · rw [hy, ok_bind (reads, rm')]
      dsimp only
      rcases inp reads with _ | lanes
      · exact .inl ⟨_, rfl⟩
      dsimp only
      rcases cellAt r.fp out with e' | base
      · exact .inl ⟨_, rfl⟩
      rcases hk : keccakWrite rm' base flags (keccakF1600 lanes) with e' | m'
      · exact .inl ⟨_, by rw [ok_bind base, hk]; rfl⟩
      · exact .inr ⟨_, by rw [ok_bind base, hk]; rfl, keccakWrite_bad hb hk⟩
  rw [ok_bind ws]
  by_cases hz : ∀ w ∈ ws, w.c2 = 0
  · rw [ite_eq_left hz] at hr
    obtain ⟨rm', he, hrel, hg⟩ := hr
    rw [he, ok_bind (ws.map fun w ↦ (w.c0, w.c1), rm')]
    dsimp only
    rw [hinp ws hz]
    rcases inp' (fun c ↦ ws.getD c.val 0) with _ | input
    · exact .inl ⟨_, rfl, .inr rfl⟩
    dsimp only
    refine sim_bind_bad (R := fun c _ ↦ c = s.fp + out)
      (hfp ▸ (cellAt_sim_eq s.fp out).mono (fun _ h ↦ h) fun _ _ h ↦ h.1) ?_
    rintro base _ rfl
    refine simG_bind' (R := fun m' s' ↦ StRelG names C m' r s') ?_ fun m' s' h' ↦ simG_pure
      ⟨{ h'.1 with pc := congrArg (· + 1) h'.1.pc }, h'.2⟩
    unfold Exec.St.withMem
    dsimp only
    rw [← bind_pure (keccakWrite rm' (s.fp + out) flags (keccakF1600 input))]
    exact simG_bind' (keccakWrite_sim H hrel s.fp out flags _) fun m' sm' ⟨hm', hg'⟩ ↦
      simG_pure ⟨{ h.1 with mem := hm' }, by rw [hg', hg]; exact h.2⟩
  · -- a top limb not zero: both fail
    rw [ite_eq_right hz] at hr
    obtain ⟨e', he⟩ := hr
    rw [he, hnone ws ((mapM_length hw).trans hlen) hz]
    exact .inl ⟨e', rfl, by rw [keccakReads_error he]; exact .inr rfl⟩

/-- **The `KECCAK` arm**, failing together. -/
theorem runOp_keccak [GPowTable T] [LawfulGPowTable T] (H : MemFacts T) {names : Array String}
    {C : Exec.Ctx} {plan : Plan} {ks : Array KeccakState} {m : Mem T} {r : Run} {s : Exec.St}
    {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags}
    {op' : Exec.Op} (h : StRelG names C m r s) (hop : OpRel (.keccak mo tail b8 cap out x flags) op') :
    Sim (fun y ↦ Mem.Bad y.1) (fun y s' ↦ StRelG names C y.1 y.2.1 s')
      (runOp plan ks m r (.keccak mo tail b8 cap out x flags)) (Exec.runOp C s op') :=
  (runOp_keccakE H h hop).sim

private theorem bind_eq_ok {ε α β : Type} {X : Except ε α} {f : α → Except ε β} {b : β}
    (h : (X >>= f) = .ok b) : ∃ a, X = .ok a ∧ f a = .ok b := by
  cases X with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- A `KECCAK` keeps the step count and the next free cell, and records the cells it reads unwritten after the ones
before. -/
theorem runOp_keccak_reads [GPowTable T] {plan : Plan} {ks ks' : Array KeccakState} {m m' : Mem T}
    {r r' : Run} {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2}
    {flags : KeccakFlags}
    (h : runOp plan ks m r (.keccak mo tail b8 cap out x flags) = .ok (m', r', ks')) :
    r'.steps = r.steps ∧ r'.nextFree = r.nextFree ∧
      ∃ l, m'.unwrittenReads = m.unwrittenReads ++ l := by
  simp only [runOp] at h
  generalize keccakInputOf flags = inp at h
  obtain ⟨cells, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨reads, m1⟩, hr, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · obtain ⟨base, -, h⟩ := bind_eq_ok h
    obtain ⟨m2, hw, h⟩ := bind_eq_ok h
    cases h
    obtain ⟨l, hl⟩ := keccakReads_reads hr
    exact ⟨rfl, rfl, l, by rw [keccakWrite_reads hw, hl]⟩
  · cases h

end

end ProverAsm.Model.Execute
